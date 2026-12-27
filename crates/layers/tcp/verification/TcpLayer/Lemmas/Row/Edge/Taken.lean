import FictionetLayerTcp.Groups.conn_Fin
import TcpLayer.Effect.Arrive.AckOfSyn
import TcpLayer.Effect.Seq.Raise

/-! # What an ACK leaves in `send.taken` and `send.edge`

An ACK at `ack` that offers `offered` octets raises the highest edge to `ack + offered`, also when
its segment is older than the last window update. A newer segment sets SND.WND (RFC 9293 section
3.10.7.4), an older one leaves it. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerEdge

/-- The highest edge after an offer of `offered` octets at `ack`. -/
def Raised (before after : conn.Sending) (ack : U64) (offered : Nat) : Prop :=
  after.edge.val = max before.edge.val (min U64.max (ack.val + offered))

/-- A newer segment: SND.WND is what it offers. -/
def Took (before after : conn.Sending) (ack : U64) (offered : Nat) : Prop :=
  after.taken.val = offered ∧ Raised before after ack offered

/-- An older one: SND.WND stays. -/
def Left (before after : conn.Sending) (ack : U64) (offered : Nat) : Prop :=
  after.taken = before.taken ∧ Raised before after ack offered

/-- No offer: both stay. -/
def Same (before after : conn.Sending) : Prop :=
  after.taken = before.taken ∧ after.edge = before.edge

/-- The ACK of our SYN raises the edge itself, and the window update after it raises it again to
the same place. -/
theorem Took.of_ack_of_syn {before after : conn.Sending} {ack window wl1 : U64} {offered : Nat}
    (value : window.val = offered)
    (took : Took (TcpEffect.ackOfSynSend before window wl1 ack) after ack offered) :
    Took before after ack offered := by
  refine ⟨took.1, took.2.trans ?_⟩
  change max (ite _ _ _ : U64).val _ = _
  rw [TcpEffect.raise_val, value, max_assoc, max_self]

end TcpLayerEdge
