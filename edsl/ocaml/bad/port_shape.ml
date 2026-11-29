(* 把路由交给 tools 端口: 类型错误 (tools 的形状是 tool, 路由是 web) *)
open Sym
open Dsh
module M (S : Sym.S) = struct
  open S
  module D = Dsh.Make (S)
  let mixed =
    plugin ~name:"mixed" ~inject:[] ~ports:[ Port.decl tools ] ~optional:[] ~provide:[]
      (put_port tools (D.route ~path:(str "/x") ~handler:(js "p.js" []) ()) done_ : ([ `Tools ], _, _) prog)
end
