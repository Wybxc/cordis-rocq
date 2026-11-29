(* 用 dsh 宿主端口写的插件, 与 ../racket/dsh.rkt 是同一组, 两边生成的 AST 与 JS 应逐字相同.
   edsl/dsh/demo 与 edsl/dsh/whale 装的就是生成的 JS (out/racket/dsh.js). *)
open Sym
open Dsh

(* 外层 edsl-wmcp 提供给两个子 fiber 的键: 原插件 apply 的资源句柄 *)
let wmcp : [> `Wmcp ] Key.t = Key.v "wmcp"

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

  (* dsh-windows-mcp 0.2.11 的改写 (同 ../racket/dsh.rkt). 子 fiber: 原插件三次 ctx.inject(['tools']) 的部分 *)
  let wp = "dsh/wmcp/payload.cjs"

  let wmcp_tools =
    plugin ~name:"edsl-wmcp-tools" ~inject:[ wmcp ] ~ports:[ Port.decl tools ] ~optional:[] ~provide:[]
      (read wmcp (fun r ->
           read_port tools_view (fun t ->
               resource "dsh/wmcp/part.cjs"
                 [ field r "engine"; record [ ("tools", t) ]; str "tools"; list [ str "windows_mcp_doctor"; str "windows_desktop" ]; list [] ]
                 (fun h ->
                   put_port tools
                     (D.tool ~name:(str "windows_mcp_doctor")
                        ~description:(str "Diagnose the Windows-MCP bridge bundled by dsh-windows-mcp: uv/uvx availability, the ~/.windows-mcp install, the effective bridge row, which mcp__windows__* tools are registered, and a live desktop probe (UI Automation windows and display scaling). Use this when the Windows desktop tools are missing, failing, or report success while doing nothing.")
                        ~parameters:(record
                          [ ("type", str "object");
                            ("properties", record []);
                            ("additionalProperties", bool false) ])
                        ~output:(record [ ("schema", record
                            [ ("type", str "object");
                              ("properties", record
                                [ ("report", record
                                    [ ("type", str "string") ]) ]);
                              ("required", list [ str "report" ]);
                              ("additionalProperties", bool false) ]); ("render", js wp [ str "render"; h; str "windows_mcp_doctor" ]) ])
                        ~execute:(js wp [ str "execute"; h; str "windows_mcp_doctor" ]) ())
                   (put_port tools
                     (D.tool ~name:(str "windows_desktop")
                        ~description:(str "Reveal the Windows desktop capabilities (screenshots, clicking, typing, windows, clipboard, processes) for this session. Call it with no arguments to reveal all of them; the definitions come back in the result and the tools become callable on the next step.")
                        ~parameters:(record
                          [ ("type", str "object");
                            ("additionalProperties", bool false);
                            ("properties", record
                              [ ("names", record
                                  [ ("type", str "array");
                                    ("items", record
                                      [ ("type", str "string") ]);
                                    ("description", str "Capability names to reveal, e.g. \"mcp__windows__Screenshot\". Omit to reveal every capability.") ]);
                                ("query", record
                                  [ ("type", str "string");
                                    ("description", str "Optional keyword filter (screenshot, click, type, window, clipboard, process) when the exact name is unknown.") ]) ]) ])
                        ~output:(record [ ("schema", record
                            [ ("type", str "object");
                              ("additionalProperties", bool false);
                              ("properties", record
                                [ ("revealed", record
                                    [ ("type", str "array");
                                      ("items", record
                                        [ ("type", str "string") ]) ]);
                                  ("tools", record
                                    [ ("type", str "array");
                                      ("items", record
                                        [ ("type", str "object") ]) ]);
                                  ("note", record
                                    [ ("type", str "string") ]) ]);
                              ("required", list [ str "revealed"; str "tools"; str "note" ]) ]); ("render", js wp [ str "render"; h; str "windows_desktop" ]) ])
                        ~execute:(js wp [ str "execute"; h; str "windows_desktop" ]) ())
                   (put_port tools (D.guard (js wp [ str "guard"; h ])) done_)))))
        : ([ `Wmcp | `Tools ], _, _) prog)

  (* 子 fiber: 原插件 ctx.inject(['webServer']) 的部分, 6 条路由 *)
  let wmcp_routes = [ "/dsh-windows-mcp/state"; "/dsh-windows-mcp/prepare"; "/dsh-windows-mcp/prepare/cancel"; "/dsh-windows-mcp/bridge"; "/dsh-windows-mcp/update"; "/dsh-windows-mcp/settings" ]

  let wmcp_web =
    plugin ~name:"edsl-wmcp-web" ~inject:[ wmcp ] ~ports:[ Port.decl webServer ] ~optional:[]
      ~optional_ports:[ Port.decl tools_view; Port.decl connection ] ~provide:[]
      (read wmcp (fun r ->
           read_port webServer_view (fun w ->
               read_port_opt tools_view (fun t ->
                   read_port_opt connection (fun c ->
                       resource "dsh/wmcp/part.cjs"
                         [ field r "engine"; record [ ("webServer", w); ("tools", t); ("connection", c) ]; str "webServer";
                           list []; list (List.map str wmcp_routes) ]
                         (fun h ->
                           List.fold_right
                             (fun p k -> put_port webServer (D.route ~path:(str p) ~handler:(js wp [ str "route"; h; str p ]) ()) k)
                             wmcp_routes done_)))))
        : ([ `Wmcp | `WebServer ], [ `Tools | `Connection ], _) prog)

  (* 外层: 原插件的 apply, 把句柄提供给子 fiber; root 上的两个监听器; 每个 agent 一个门 *)
  let wmcp_plugin =
    plugin ~name:"edsl-wmcp" ~inject:[] ~ports:[ Port.decl events ] ~optional:[]
      ~optional_ports:[ Port.decl sessions; Port.decl agents ] ~provide:[ wmcp ]
      (read_port_opt sessions (fun s ->
           read_port_opt agents (fun a ->
               resource "dsh/wmcp/root.cjs"
                 [ record [ ("sessions", s); ("agents", a) ]; list [ str "agent/created"; str "agent/disposed"; str "agent/pre-step"; str "tools/change" ] ]
                 (fun e ->
                   provide wmcp (record [ ("engine", e) ])
                     (put_port events (D.listener ~event:(str "agent/pre-step") ~handler:(js wp [ str "listener"; e; str "agent/pre-step" ]))
                        (put_port events (D.listener ~event:(str "tools/change") ~handler:(js wp [ str "listener"; e; str "tools/change" ]))
                           (on_scoped "agent/created" agent (fun ev -> field ev "agent")
                              (fun ev _ -> resource "dsh/wmcp/agent.cjs" [ e; field ev "agent" ] (fun _ -> done_))
                              (spawn wmcp_tools (spawn wmcp_web done_))))))))
        : ([ `Wmcp | `Events ], [ `Sessions | `Agents ], [ `Wmcp ]) prog)

  let plugins = [ demo; gate; whale_core; whale; wmcp_tools; wmcp_web; wmcp_plugin ]
end
