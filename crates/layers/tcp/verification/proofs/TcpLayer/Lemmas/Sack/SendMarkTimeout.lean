import TcpLayer.Lemmas.Sack.SendCursor
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape

/-! # HighRxt after a retransmission timeout (`SendMark.of_timeout`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersTickRtoShape (RtoBackoffEffects)

set_option autoImplicit false

namespace TcpLayerSackInv

/-- A timeout takes SND.NXT and HighRxt to SND.UNA. -/
theorem SendMark.of_timeout {B E : Type} {row before after : conn.Conn B E} {now : U64}
    (effects : RtoBackoffEffects row before after now) (una : after.send.una = row.send.una)
    (iss : after.send.iss = row.send.iss) (max : after.send.max = row.send.max) (state : after.state = row.state)
    (outstanding : row.send.una.val < row.send.max.val) (syn : Unanswered row → row.send.una = row.send.iss) :
    SendMark after :=
  .of_una (by rw [una]; exact effects.host.rxt_una)
    (by rw [una, effects.next_send]; split <;> simp_all) (by rwa [una, max])
    fun unanswered => by rw [una, iss]; exact syn (.of_state state unanswered)

end TcpLayerSackInv
