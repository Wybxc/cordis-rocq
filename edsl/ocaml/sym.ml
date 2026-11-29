(* sym.ml —— 插件 EDSL 的签名 (tagless final).

   与 Racket 版的不同在于纪律由类型保证:
   - 键带一个多态变体的幻影类型. 程序的类型 ('a, 'o, 'p) prog 记下可访问的键 'a (d ∪ p),
     可选依赖 'o, 可提供的键 'p. 插件把它们标注成闭的变体, 用到别的键就是类型错误.
   - 反应的程序的 'p 是 no_provide, 任何键都与它不合一, 所以反应中不能 provide.
   - 程序对 value 是参数化的: 插件写在 functor (S : S) 里, 拿不到 value 的表示, 检查不了操作结果
     (参数性).
   - 宿主端口 (../hosts/<宿主>.json) 是另一种键 ('k, 'cap) Port.t, 由宿主模块 (如 dsh.ml) 定义. 它不是
     Key.t, 所以不能 provide, 也不能用 read/put; 只能用 read_port (cap 为 read_cap 时) 与 put_port
     (cap 为 'sh put_cap 时, 值是宿主模块的构造子造出的 'sh arg, 字段符合端口的形状). 插件用 ?ports 与
     ?optional_ports 声明它用到的端口, 端口的 'k 与普通键共用 'a / 'o, 所以用到未声明的端口同样是类型错误.
   - 宿主的作用域 's Scope.t (交集生命期, docs/EDSL.md 10.9): on_scoped 的反应子 fiber 依赖作用域的实例, 处理器
     收到一个见证 's here; 作用域端口 ('s, 'cap) Scope.port 只能经 put_scoped 用, 而 put_scoped 要这个见证, 所以
     作用域端口在反应之外用不了 (见证逃出闭包的情形同 bad/escape.ml). *)

module Key : sig
  type +'k t
  val v : string -> 'k t
  val name : 'k t -> string
end = struct
  type 'k t = string
  let v s = s
  let name s = s
end

(* 端口的能力: 只读, 或按形状 'sh put *)
type read_cap = Read_cap
type 'sh put_cap = Put_cap of 'sh

module Port : sig
  type (+'k, 'cap) t
  type +'k decl
  val v : host:string -> string -> ('k, 'cap) t   (* 只供宿主模块用 *)
  val name : (_, _) t -> string
  val decl : ('k, _) t -> 'k decl
  val decl_name : _ decl -> string
  val decl_host : _ decl -> string
end = struct
  type ('k, 'cap) t = { host : string; name : string }
  type 'k decl = { dhost : string; dname : string }
  let v ~host name = { host; name }
  let name p = p.name
  let decl p = { dhost = p.host; dname = p.name }
  let decl_name d = d.dname
  let decl_host d = d.dhost
end

module Scope : sig
  type 's t
  type ('s, 'cap) port
  val v : host:string -> ports:string list -> string -> 's t   (* 只供宿主模块用 *)
  val name : _ t -> string
  val host : _ t -> string
  val ports : _ t -> string list
  val port : 's t -> string -> ('s, 'cap) port
  val port_name : (_, _) port -> string
end = struct
  type 's t = { host : string; name : string; ports : string list }
  type ('s, 'cap) port = string
  let v ~host ~ports name = { host; name; ports = List.sort compare ports }
  let name s = s.name
  let host s = s.host
  let ports s = s.ports
  let port s p = if List.mem p s.ports then p else invalid_arg ("no port " ^ p ^ " in scope " ^ s.name)
  let port_name p = p
end

(* 插件的宿主: 由它声明的端口决定, 端口必须属于同一个宿主 *)
let host_of hosts =
  match List.sort_uniq compare hosts with
  | [] -> None
  | [ h ] -> Some h
  | hs -> invalid_arg ("ports of several hosts: " ^ String.concat " " hs)

type no_provide = [ `No_provide_in_reaction ]

module type S = sig
  type ('a, 'o, 'p) prog
  type value
  type plugin

  val done_ : ('a, 'o, 'p) prog
  val fail : string -> ('a, 'o, 'p) prog
  val read : 'a Key.t -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  val read_opt : 'o Key.t -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  val put : 'a Key.t -> value -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  val provide : 'p Key.t -> value -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  val spawn : plugin -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  val on : string -> (value -> ('a, 'o, no_provide) prog) -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  (* 续延收到资源句柄 (rt.js 的 handle), 只能交给载荷 *)
  val resource : string -> value list -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  val if_ : value -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  val seq : ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog

  val str : string -> value
  val int : int -> value
  val bool : bool -> value
  val field : value -> string -> value
  val record : (string * value) list -> value
  val list : value list -> value
  val present : value -> value
  val js : string -> value list -> value
  val eq : value -> value -> value
  val not_ : value -> value

  (* 宿主端口 *)
  type 'sh arg
  val shaped : (string * value) list -> 'sh arg   (* 只供宿主模块的构造子用 *)
  val put_port : ('a, 'sh put_cap) Port.t -> 'sh arg -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  val read_port : ('a, read_cap) Port.t -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  val read_port_opt : ('o, read_cap) Port.t -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog

  (* 宿主的作用域: on_scoped ev s of_ handler rest; of_ 由事件载荷算出作用域实例 *)
  type 's here
  val on_scoped :
    string -> 's Scope.t -> (value -> value) -> (value -> 's here -> ('a, 'o, no_provide) prog) ->
    ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  val put_scoped : 's here -> ('s, 'sh put_cap) Scope.port -> 'sh arg -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog

  (* inject 列表是 inject 的键接着 ports, optional 列表是 optional 的键接着 optional_ports *)
  (* ?host: 只用作用域、不用端口的插件要写明宿主; 写了就要与端口的宿主一致 *)
  val plugin :
    name:string -> ?host:string -> inject:'a Key.t list -> ?ports:'a Port.decl list -> optional:'o Key.t list ->
    ?optional_ports:'o Port.decl list -> provide:'p Key.t list -> ('a, 'o, 'p) prog -> plugin
end

(* 与 Racket 版的 when 展开方式相同, 以便两边的 AST 逐字一致 *)
module Sugar (S : S) = struct
  open S
  let when_ c p = if_ c p done_
  let ( >> ) a b = seq a b
end

(* 生成名字的状态, 按渲染顺序 (从左到右, 深度优先) 分配 *)
type gen = { mutable vars : int; mutable labels : int }
let new_gen () = { vars = 0; labels = 0 }
let fresh_var g = g.vars <- g.vars + 1; Printf.sprintf "x%d" g.vars
let fresh_label g = g.labels <- g.labels + 1; Printf.sprintf "L%d" g.labels

let json_str s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter (function '"' -> Buffer.add_string b "\\\"" | '\\' -> Buffer.add_string b "\\\\"
                      | c -> Buffer.add_char b c) s;
  Buffer.add_char b '"';
  Buffer.contents b
