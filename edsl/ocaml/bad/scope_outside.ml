(* 在带作用域的反应之外用作用域端口: 类型错误 (Scope.port 不是 Port.t, put_scoped 又要反应给的见证) *)
open Sym
open Dsh
module M (S : Sym.S) = struct
  open S
  module D = Dsh.Make (S)
  let loose =
    plugin ~name:"loose" ~host:Dsh.host ~inject:[] ~optional:[] ~provide:[]
      (put_port restrict (D.deny (list [ str "x" ])) done_ : (_, _, _) prog)
end
