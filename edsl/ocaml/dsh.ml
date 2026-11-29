(* dsh.ml —— dsh 宿主的端口, 与 ../hosts/dsh.json 及 ../runtime/dsh.js 是同一张表.

   每个端口带能力: 只读端口是 read_cap, 可 put 的端口是 'sh put_cap, 'sh 是这个端口的形状类型.
   put_port 只收 'sh arg, 而 'sh arg 只能由下面 Make 里的构造子造出, 构造子的参数就是 dsh.json 里
   这种形状的字段 (必需的是带标签参数, 可选的是可选参数). 所以字段缺了、多了、拼错了都是类型错误,
   把路由交给 tools 端口也是类型错误.

   json 改了这里要跟着改; 两边不一致时, 运行时 (cordis.js 的 checkShape) 在 put 时抛错. *)
open Sym

type web = Web
type tool = Tool
type listener = Listener
type agent = Agent
type restriction = Restriction

let host = "dsh"
let webServer : ([> `WebServer ], web put_cap) Port.t = Port.v ~host "webServer"
let tools : ([> `Tools ], tool put_cap) Port.t = Port.v ~host "tools"
let events : ([> `Events ], listener put_cap) Port.t = Port.v ~host "events"
let credentials : ([> `Credentials ], read_cap) Port.t = Port.v ~host "credentials"
let connection : ([> `Connection ], read_cap) Port.t = Port.v ~host "connection"
let deepseekAccount : ([> `DeepseekAccount ], read_cap) Port.t = Port.v ~host "deepseekAccount"
let sessionTitle : ([> `SessionTitle ], read_cap) Port.t = Port.v ~host "sessionTitle"
let sessions : ([> `Sessions ], read_cap) Port.t = Port.v ~host "sessions"
let agents : ([> `Agents ], read_cap) Port.t = Port.v ~host "agents"

(* tools 与 webServer 也能 read (得到服务本身, 载荷查询用). 同一个端口, 只读的那一面另起一个值:
   名字与标签相同, 能力是 read_cap. *)
let tools_view : ([> `Tools ], read_cap) Port.t = Port.v ~host "tools"
let webServer_view : ([> `WebServer ], read_cap) Port.t = Port.v ~host "webServer"

(* 作用域 agent: 实例是 agent/created 载荷里的 agent; restrict 落到它的 tools.restrict *)
let agent : agent Scope.t = Scope.v ~host ~ports:[ "restrict" ] "agent"
let restrict : (agent, restriction put_cap) Scope.port = Scope.port agent "restrict"

module Make (S : Sym.S) = struct
  open S

  let opt k = function Some v -> [ (k, v) ] | None -> []

  (* webServer: 路由 { kind?, path, handler }, 升级 { upgrade, handler }, 首页变换 { tapIndex } *)
  let route ?kind ~path ~handler () : web arg = shaped (opt "kind" kind @ [ ("path", path); ("handler", handler) ])
  let upgrade ~path ~handler : web arg = shaped [ ("upgrade", path); ("handler", handler) ]
  let tap_index f : web arg = shaped [ ("tapIndex", f) ]

  (* tools: { name, description, parameters, output, execute, when? } *)
  let tool ~name ~description ~parameters ~output ~execute ?when_ () : tool arg =
    shaped
      ([ ("name", name); ("description", description); ("parameters", parameters); ("output", output);
         ("execute", execute) ]
      @ opt "when" when_)

  (* tools: { guard } *)
  let guard f : tool arg = shaped [ ("guard", f) ]

  (* agent.restrict: { deny, allow? } 或 { allow } *)
  let deny ?allow deny : restriction arg = shaped ([ ("deny", deny) ] @ opt "allow" allow)
  let allow allow : restriction arg = shaped [ ("allow", allow) ]

  (* events: { event, handler } *)
  let listener ~event ~handler : listener arg = shaped [ ("event", event); ("handler", handler) ]
end
