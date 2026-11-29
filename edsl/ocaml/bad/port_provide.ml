(* 提供一个宿主端口: 类型错误 (端口不是 Key.t, provide 只收 Key.t) *)
open Dsh
module M (S : Sym.S) = struct
  open S
  let fake_tools =
    plugin ~name:"fake-tools" ~inject:[] ~optional:[] ~provide:[]
      (provide tools (record []) done_ : (_, _, [ `Tools ]) prog)
end
