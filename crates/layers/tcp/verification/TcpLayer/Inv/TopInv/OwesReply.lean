import TcpLayer.Inv.TopInv.OfFrame

/-! # What a host that leaves an arrival alone owes -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type}

/-- A control reply is queued (`0 < owed_len`), and the host owes it to the layer below at `now`, or
holds it back until `unblocked`. -/
def OwesReply (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64) : Prop :=
  0 < s.owed_len.val ∧ (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now)

end TcpLayerTopInv
