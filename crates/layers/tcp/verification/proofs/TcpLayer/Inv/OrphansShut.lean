import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Effect.Conn.SendShut

/-! # The send side of a released row is over

RELEASE closes the send side of a connection before it answers, and only an OPEN, which takes a row
nobody released, opens it again. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type}

/-- Every released row of the host is CLOSED or has its FIN queued or sent. -/
def OrphansShut (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem s i row → row.orphaned = true → TcpEffect.SendShut row

end TcpLayerTopInv
