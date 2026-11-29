(* 读一个不能 read 的端口 (webServer 的能力是 web put_cap, 不是 read_cap): 类型错误 *)
open Sym
open Dsh
module M (S : Sym.S) = struct
  open S
  let peek =
    plugin ~name:"peek" ~inject:[] ~ports:[ Port.decl webServer ] ~optional:[] ~provide:[]
      (read_port webServer (fun _ -> done_) : ([ `WebServer ], _, _) prog)
end
