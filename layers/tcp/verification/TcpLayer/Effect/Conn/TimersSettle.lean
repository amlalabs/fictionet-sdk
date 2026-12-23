module

public import FictionetLayerTcp
public import TcpLayer.Effect.Seq.Min64
import all FictionetLayerTcp.Groups.conn_Timers_settle

/-! # `Timers::settle`, the one place proofs read it

`settle` sets the row's wake time to the earliest of its five timers
(`wakeOf`) and changes nothing else. `settle_eq` is the only proof that
unfolds `conn.Timers.settle`; `wakeOf_val` is the wake time as a number,
`settle_wake` reads it off a run and `settle_exists` gives the run with it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

@[expose] public section

namespace TcpEffect

/-- The earliest of the retransmission, persist, TIME-WAIT, delayed-ACK and idle timers. -/
def wakeOf (t : conn.Timers) : U64 :=
  lesser (lesser (lesser t.retransmit t.persist) (lesser t.time_wait t.ack)) t.idle

/-- The effect lemma of `Timers::settle`: only `wake` changes, to `wakeOf`. -/
theorem settle_eq (t : conn.Timers) : conn.Timers.settle t = ok { t with wake := wakeOf t } := by
  unfold conn.Timers.settle wakeOf
  simp only [min64_eq, bind_ok]

theorem wakeOf_val (t : conn.Timers) :
    (wakeOf t).val = min t.retransmit.val
      (min t.ack.val (min t.time_wait.val (min t.persist.val t.idle.val))) := by
  unfold wakeOf
  simp only [lesser_val]
  omega

/-- A run of `settle` changes only `wake`, to the earliest timer. -/
theorem settle_wake (t t' : conn.Timers) (run : conn.Timers.settle t = ok t') :
    t' = { t with wake := t'.wake } ∧
      t'.wake.val = min t.retransmit.val
        (min t.ack.val (min t.time_wait.val (min t.persist.val t.idle.val))) := by
  rw [settle_eq] at run
  rw [← Library.ok_inj run]
  exact ⟨rfl, wakeOf_val t⟩

/-- `settle` always answers: the timers with `wake` the earliest timer. -/
theorem settle_exists (t : conn.Timers) :
    ∃ w : U64, conn.Timers.settle t = ok { t with wake := w } ∧
      w.val = min t.retransmit.val
        (min t.ack.val (min t.time_wait.val (min t.persist.val t.idle.val))) :=
  ⟨wakeOf t, settle_eq t, wakeOf_val t⟩

end TcpEffect
