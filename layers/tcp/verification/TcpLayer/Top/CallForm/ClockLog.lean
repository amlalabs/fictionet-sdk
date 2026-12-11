import FictionetLayerTcp
import Library
import RfcRefines
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Lemmas.Queue.TakeOwedRows

/-! # The host clock against the log, for the closed-rows call form (#442)

`Tcp::deferred_chosen` drops the head owed reply when the clock it steps to
is at the ceiling `FAR - 1`, and the call form logs the drop as
`droppedReply` at the call's clock, which the spec allows only at
`2^64 - 2`. The call form ties the host clock to its log: the clock is at
most the log's latest time or the initial clock, and the latest time stays
below `FAR`. Every call that steps the clock logs an event at the call's
clock (`clock_step`); at the ceiling the call's clock is `2^64 - 2`
(`clock_ceiling`), when the initial clock is below the ceiling.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines

set_option autoImplicit false

namespace TcpLayerTopClock

theorem far_sub_one_eq : seq.FAR - 1#u64 = ok 18446744073709551614#u64 := by
  rw [Library.sub_iff, seq.FAR_val]
  rfl

variable {E B U W D : Type} (r : Rfc E B U W D)

theorem latest_snoc (l : List E) (e : E) :
    r.latest (l ++ [e]) = max (r.latest l) ((r.time e).getD 0) := by
  induction l with
  | nil => simp only [List.nil_append, Rfc.latest]; omega
  | cons x xs ih => simp only [List.cons_append, Rfc.latest, ih]; omega

theorem latest_nil_lt_far : r.latest [] < seq.FAR.val := by
  rw [show r.latest [] = 0 from rfl, seq.FAR_val]
  decide

/-- A call that steps the clock to at most `max (callTime now) clk` and logs
an event at its clock keeps the clock within the log. -/
theorem clock_step {l : List E} {e : E} {c0 clk clk' : Nat} {now : U64}
    (h : clk ≤ max (r.latest l) c0 ∧ r.latest l < seq.FAR.val)
    (hclk' : clk' ≤ max (callTime now) clk)
    (he : r.time e = some (r.clock l now)) :
    clk' ≤ max (r.latest (l ++ [e])) c0 ∧ r.latest (l ++ [e]) < seq.FAR.val := by
  rw [latest_snoc, he]
  have hc := TcpLayerStepClock.callTime_lt_far now
  simp only [Option.getD_some, Rfc.clock]
  omega

/-- At the ceiling, the call's clock is `2^64 - 2`, when the initial clock
is below it. -/
theorem clock_ceiling {l : List E} {c0 clk : Nat} {now : U64}
    (h : clk ≤ max (r.latest l) c0 ∧ r.latest l < seq.FAR.val)
    (h0 : c0 < seq.FAR.val - 1)
    (hceil : seq.FAR.val - 1 ≤ max (callTime now) clk) :
    r.clock l now = 18446744073709551614 := by
  have hc := TcpLayerStepClock.callTime_lt_far now
  have hf := seq.FAR_val
  simp only [Rfc.clock]
  omega

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Owing no reply leaves the host as it is. -/
theorem owe_none_clock (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (tos : U8) (hl : Option U8)
    (tp : Bool) (tv te : U32) {s' : Tcp M Bf Rn Rw Ow}
    (h : Tcp.owe_with_ts mem s ends .None tos hl tp tv te = ok s') : s'.clock = s.clock := by
  rw [TcpEffect.Tcp.owe_with_ts_eq] at h
  simp only [TcpEffect.Tcp.replyAdvises, Bool.false_eq_true, ↓reduceIte] at h
  obtain rfl := Library.ok_inj h
  rfl

/-- Taking an owed reply keeps the clock. -/
theorem take_owed_clock (s : Tcp M Bf Rn Rw Ow) {o : Owed} {s2 : Tcp M Bf Rn Rw Ow}
    (h : Tcp.take_owed mem s = ok (o, s2)) : s2.clock = s.clock := by
  obtain ⟨a, d, m, t, rfl⟩ := TcpLayerTopTimersBurst.take_owed_shape mem s h
  rfl

end TcpLayerTopClock
