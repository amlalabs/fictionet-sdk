import FictionetLayerTcp.Groups.send_of_owed

/-! # `send_of_owed`, the one place proofs read it

Builds the `ToIp` request for an owed reset. Marked `#[cold]` (without
`#[inline(never)]`) so LLVM places the reset arm out of line without
introducing a call boundary or `sret` spill in `Layer::prepare`.

`send_of_owed_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.send_of_owed`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `send_of_owed` as the translation writes it. -/
theorem send_of_owed_eq
    (item : Owed) (len : Std.Usize) :
    fictionet_layer_tcp.send_of_owed item len =
      ((do
      send_of_with item.ends.network len item.tos item.hop_limit
      ) : Result (fictionet_interface_datagrams.IpSend Std.U32 fictionet_interface_datagrams.Leading)) := rfl

end TcpEffect
