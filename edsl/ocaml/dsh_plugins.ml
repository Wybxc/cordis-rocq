(* 用 dsh 宿主端口写的插件, 与 ../racket/dsh.rkt 是同一组, 两边生成的 AST 与 JS 应逐字相同.
   edsl/dsh/demo 与 edsl/dsh/whale 装的就是生成的 JS (out/racket/dsh.js). *)
open Sym
open Dsh

let whale_routes =
  List.map (fun p -> "/dsh-whale/" ^ p)
    [ "image.png"; "rua.gif"; "balance.json"; "last-turn.json"; "size.json"; "wait.json"; "about.json";
      "update-check.json"; "usage-records.json"; "balance-adjustments.json"; "usage-settings.json";
      "api-models.json"; "roles.json"; "role-pin.json"; "role-delete.json"; "role-image.png"; "audio.json";
      "audio-fragment"; "audio-fragment.wav"; "sound/press.mp3"; "sound/release.mp3"; "bubble.json";
      "bubble-imgs.json"; "bubble-img-upload.json"; "bubble-img.png"; "widget.js" ]

let whale_events = [ "subagent/start"; "subagent/end"; "session/event"; "session/disposed" ]

module Make (S : Sym.S) = struct
  open S
  module D = Dsh.Make (S)

  (* 演示插件: 两条路由 (bare 登记) 和一个工具 (owned 登记) *)
  let demo =
    let p = "dsh/demo/payload.cjs" in
    plugin ~name:"edsl-dsh-demo" ~inject:[] ~ports:[ Port.decl webServer; Port.decl tools ] ~optional:[] ~provide:[]
      (put_port webServer (D.route ~path:(str "/edsl-demo/a") ~handler:(js p [ str "route"; str "a" ]) ())
         (put_port webServer (D.route ~path:(str "/edsl-demo/b") ~handler:(js p [ str "route"; str "b" ]) ())
            (put_port tools
               (D.tool ~name:(str "edsl_demo_echo") ~description:(str "EDSL demo tool")
                  ~parameters:(record [ ("type", str "object"); ("properties", record []) ])
                  ~output:(record [ ("schema", record [ ("type", str "string") ]); ("render", js p [ str "render" ]) ])
                  ~execute:(js p [ str "execute"; str "tool" ]) ())
               done_))
        : ([ `WebServer | `Tools ], _, _) prog)

  (* 交集生命期: 每个 agent 都看不到演示插件的工具, agent 结束或本插件卸载即撤销 *)
  let gate =
    plugin ~name:"edsl-dsh-gate" ~host:Dsh.host ~inject:[] ~optional:[] ~provide:[]
      (on_scoped "agent/created" agent (fun ev -> field ev "agent")
         (fun _ here -> put_scoped here restrict (D.deny (list [ str "edsl_demo_echo" ])) done_)
         done_
        : (_, _, _) prog)

  (* dsh-whale-widget 0.4.2 的改写. 内层: 原插件 root.inject 回调的部分 *)
  let w = "dsh/whale/payload.cjs"

  let whale_core =
    plugin ~name:"edsl-whale-core" ~inject:[]
      ~ports:[ Port.decl webServer; Port.decl credentials; Port.decl connection; Port.decl events ]
      ~optional:[] ~optional_ports:[ Port.decl deepseekAccount; Port.decl sessionTitle ] ~provide:[]
      (read_port credentials (fun c ->
           read_port connection (fun n ->
               read_port_opt deepseekAccount (fun a ->
                   read_port_opt sessionTitle (fun t ->
                       resource "dsh/whale/core.cjs"
                         [ record [ ("credentials", c); ("connection", n); ("deepseekAccount", a); ("sessionTitle", t) ];
                           list (List.map str whale_routes); list (List.map str whale_events) ]
                         (fun h ->
                           List.fold_right
                             (fun ev k ->
                               put_port events (D.listener ~event:(str ev) ~handler:(js w [ str "listener"; h; str ev ])) k)
                             whale_events
                             (List.fold_right
                                (fun r k ->
                                  put_port webServer (D.route ~path:(str r) ~handler:(js w [ str "route"; h; str r ]) ()) k)
                                whale_routes
                                (put_port webServer (D.tap_index (js w [ str "tap"; h ])) done_)))))))
        : ([ `WebServer | `Credentials | `Connection | `Events ], [ `DeepseekAccount | `SessionTitle ], _) prog)

  (* 外层: dns 解析序, 原插件 root 上的 index-inject 行, 再 spawn 内层 *)
  let whale =
    plugin ~name:"edsl-whale" ~inject:[] ~ports:[ Port.decl events ] ~optional:[] ~provide:[]
      (resource "dsh/whale/dns.cjs" [ str "ipv4first" ] (fun _ ->
           resource "dsh/whale/root.cjs" [ list [ str "webserver/index-inject" ] ] (fun root ->
               put_port events
                 (D.listener ~event:(str "webserver/index-inject")
                    ~handler:(js w [ str "listener"; root; str "webserver/index-inject" ]))
                 (spawn whale_core done_)))
        : ([ `Events ], _, _) prog)

  let plugins = [ demo; gate; whale_core; whale ]
end
