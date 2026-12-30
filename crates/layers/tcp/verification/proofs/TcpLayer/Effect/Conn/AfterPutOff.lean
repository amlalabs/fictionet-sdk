module

public import FictionetLayerTcp
public import TcpLayer.Effect.Seq.Min64
import all FictionetLayerTcp.Groups.conn_Timers_after_put_off

/-! # `Timers::after_put_off`, the one place proofs read it

`after_put_off` answers the earliest deadline of a row that the layer below put off at `now`: its wake, or the
earliest of the other timers once the persist timer is over (`dueAfter`). `after_put_off_eq` is the only proof that
unfolds it; `dueAfter_le` bounds it by those other timers. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

@[expose] public section

namespace TcpEffect

/-- The earliest deadline of a row put off at `now`: a persist timer that is over is left out. -/
def dueAfter (t : conn.Timers) (now : U64) : U64 :=
  if t.persist > now then t.wake else lesser (lesser t.retransmit (lesser t.time_wait t.ack)) t.idle

/-- The effect lemma of `Timers::after_put_off`. -/
theorem after_put_off_eq (t : conn.Timers) (now : U64) : conn.Timers.after_put_off t now = ok (dueAfter t now) := by
  unfold conn.Timers.after_put_off dueAfter
  split <;> simp only [min64_eq, bind_ok]

/-- The deadline is no later than any timer but the persist timer, once `wake` is the earliest of them all. -/
theorem dueAfter_le {t : conn.Timers} (now : U64) (settled : t.wake.val =
    min t.retransmit.val (min t.ack.val (min t.time_wait.val (min t.persist.val t.idle.val)))) :
    (dueAfter t now).val ≤ min t.retransmit.val (min t.ack.val (min t.time_wait.val t.idle.val)) := by
  unfold dueAfter
  split
  · omega
  · simp only [lesser_val]
    omega

end TcpEffect
