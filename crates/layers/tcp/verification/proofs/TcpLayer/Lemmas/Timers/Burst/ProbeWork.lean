import TcpLayer.Effect.Output.ProbeAt
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Inv.TopInv.OfFrame

/-! # What a window probe can still make a tick do

A tick whose persist timer has run out on a row that probes owes a probe once its time has come
(`Conn::probe_timeout`), and else sets the timer to that time. `probeWork` counts what is left of that at one clock.
Until the first probe has gone, a pull may still set the persist timer sooner, to the time of the probe
(`Conn::resume_wait`), so the count reads both times (`probeReached`). The delayed ACK that goes with the probe counts
too (`ackRuns`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersBurst

variable {B E : Type} {clk : U64} {row before after : conn.Conn B E}

/-- One when the timer `t` has run out at `clk`. -/
def timerReached (t clk : U64) : Nat :=
  if t.val < seq.FAR.val ∧ t.val ≤ clk.val then 1 else 0

theorem timerReached_le (t clk : U64) : timerReached t clk ≤ 1 := by
  unfold timerReached; split <;> decide

theorem timerReached_far (clk : U64) : timerReached seq.FAR clk = 0 := by
  simp [timerReached]

/-- A later timer is reached no sooner. -/
theorem timerReached_later {sooner later : U64} (order : sooner.val ≤ later.val) (clk : U64) :
    timerReached later clk ≤ timerReached sooner clk := by
  unfold timerReached
  split_ifs <;> omega

/-- One when the persist timer of `row`, or the time of its next probe, has come at `clk`. -/
def probeReached (clk : U64) (row : conn.Conn B E) : Nat :=
  max (timerReached (TcpEffect.probeAt row) clk) (timerReached row.incarnation.timers.persist clk)

theorem probeReached_le (clk : U64) (row : conn.Conn B E) : probeReached clk row ≤ 1 :=
  max_le (timerReached_le _ _) (timerReached_le _ _)

/-- Once a probe has gone only the persist timer counts. -/
theorem probeReached_of_probed (probed : row.incarnation.retrans.probe_ms ≠ 0#u64) :
    probeReached clk row = timerReached row.incarnation.timers.persist clk := by
  rw [probeReached, TcpEffect.probeAt_of_probed probed, max_self]

/-- One while a delayed ACK waits. -/
def ackRuns (row : conn.Conn B E) : Nat :=
  if row.incarnation.timers.ack = seq.FAR then 0 else 1

theorem ackRuns_le {after : conn.Conn B E}
    (ack : after.incarnation.timers.ack = seq.FAR ∨ after.incarnation.timers.ack = row.incarnation.timers.ack) :
    ackRuns after ≤ ackRuns row := by
  unfold ackRuns
  rcases ack with far | same
  · rw [ite_eq_left far]; exact Nat.zero_le _
  · rw [same]

open Classical in
/-- What the probes of a closed window can still make ticks do at `clk`. -/
noncomputable def probeWork (clk : U64) (row : conn.Conn B E) : Nat :=
  if HasFourTuple row.incarnation.state ∧ TcpEffect.probing row = true then
    (if row.incarnation.retrans.probe_ms = 0#u64 then
      match row.incarnation.retrans.probe_owed with | .No => probeReached clk row | _ => 0
    else timerReached row.incarnation.timers.persist clk) + ackRuns row
  else 0

theorem probeWork_le_two (clk : U64) (row : conn.Conn B E) : probeWork clk row ≤ 2 := by
  have reached := probeReached_le clk row
  have timer := timerReached_le row.incarnation.timers.persist clk
  unfold probeWork ackRuns
  cases row.incarnation.retrans.probe_owed <;> dsimp only <;> split_ifs <;> omega

/-- A row that does not probe owes no probe work. -/
theorem probeWork_of_not_probing (quiet : TcpEffect.probing row = false) : probeWork clk row = 0 :=
  ite_eq_right fun on => absurd on.2 (by simp only [quiet, Bool.false_eq_true, not_false_eq_true])

/-- A closed or listening row owes no probe work. -/
theorem probeWork_of_no_tuple (state : ¬ HasFourTuple row.incarnation.state) : probeWork clk row = 0 :=
  ite_eq_right fun on => state on.1

/-- While the row probes its delayed ACK counts. -/
theorem ackRuns_le_probeWork (state : HasFourTuple row.incarnation.state) (probing : TcpEffect.probing row = true) :
    ackRuns row ≤ probeWork clk row := by
  unfold probeWork
  rw [ite_eq_left ⟨state, probing⟩]
  exact Nat.le_add_left _ _

/-- A row whose probe is due, and not owed yet, has more to do than its delayed ACK. -/
theorem ackRuns_lt_probeWork (state : HasFourTuple row.incarnation.state) (probing : TcpEffect.probing row = true)
    (unowed : row.incarnation.retrans.probe_owed = .No)
    (due : (TcpEffect.probeAt row).val ≤ clk.val ∧ (TcpEffect.probeAt row).val < seq.FAR.val) :
    ackRuns row < probeWork clk row := by
  have reached : timerReached (TcpEffect.probeAt row) clk = 1 := ite_eq_left due.symm
  unfold probeWork
  rw [ite_eq_left ⟨state, probing⟩]
  refine Nat.lt_add_of_pos_left ?_
  split
  · rw [unowed]
    exact Nat.lt_of_lt_of_le (reached ▸ Nat.one_pos) (le_max_left _ _)
  · rename_i probed
    rw [← TcpEffect.probeAt_of_probed probed, reached]
    exact Nat.one_pos

/-- Sending on from SND.NXT starts no probing: what waits after it waited before. -/
theorem probing_of_next_le (window : after.incarnation.send.window = before.incarnation.send.window)
    (max : after.incarnation.send.max = before.incarnation.send.max)
    (una : after.incarnation.send.una = before.incarnation.send.una)
    (iss : after.incarnation.send.iss = before.incarnation.send.iss)
    (next : before.incarnation.send.next.val ≤ after.incarnation.send.next.val)
    (fin : after.incarnation.send.fin = before.incarnation.send.fin ∨ before.incarnation.send.fin = .Queued)
    (buffer : after.send_buffer = before.send_buffer) (on : TcpEffect.probing after = true) :
    TcpEffect.probing before = true := by
  obtain ⟨shut, idle, past, waits⟩ := TcpEffect.probing_iff.mp on
  refine TcpEffect.probing_iff.mpr ⟨window ▸ shut, max ▸ una ▸ idle, iss ▸ una ▸ past, ?_⟩
  simp only [TcpEffect.waitsWith, Bool.or_eq_true, decide_eq_true_eq] at waits ⊢
  refine waits.imp (fun text => ?_) fun queued => ?_
  · simp only [TcpEffect.unsentOf, gt_iff_lt, UScalar.lt_equiv, Library.u64_saturating_sub_val, buffer, una]
      at text ⊢
    omega
  · rcases fin with same | waiting
    · unfold TcpEffect.finUnsent at queued ⊢
      rw [same] at queued
      split at queued <;> simp_all only [Bool.false_eq_true, decide_eq_true_eq, UScalar.le_equiv]
      exact next.trans queued
    · simp only [TcpEffect.finUnsent, waiting]

/-- A step that starts no probing, keeps the wait between probes, whether one is owed, and the time of the first probe, keeps or
stops the delayed ACK, and lets the persist timer count no more than before, leaves no more probe work. -/
theorem probeWork_le (state : HasFourTuple after.incarnation.state → HasFourTuple before.incarnation.state)
    (probing : TcpEffect.probing after = true → TcpEffect.probing before = true)
    (ms : after.incarnation.retrans.probe_ms = before.incarnation.retrans.probe_ms)
    (owed : after.incarnation.retrans.probe_owed = .No ↔ before.incarnation.retrans.probe_owed = .No)
    (ack : after.incarnation.timers.ack = seq.FAR ∨ after.incarnation.timers.ack = before.incarnation.timers.ack)
    (first : (core.num.U64.saturating_add before.incarnation.retrans.una_since (TcpEffect.rtoMs before)).val ≤
      (core.num.U64.saturating_add after.incarnation.retrans.una_since (TcpEffect.rtoMs after)).val)
    (persist : TcpEffect.probing before = true →
      timerReached after.incarnation.timers.persist clk ≤ probeReached clk before) :
    probeWork clk after ≤ probeWork clk before := by
  by_cases on : HasFourTuple after.incarnation.state ∧ TcpEffect.probing after = true
  · have was : HasFourTuple before.incarnation.state ∧ TcpEffect.probing before = true := ⟨state on.1, probing on.2⟩
    unfold probeWork
    rw [ite_eq_left on, ite_eq_left was, ms]
    refine Nat.add_le_add ?_ (ackRuns_le ack)
    split
    · next unprobed =>
      cases none_ : before.incarnation.retrans.probe_owed with
      | No =>
        rw [owed.mpr none_]
        refine max_le (le_trans (timerReached_later ?_ clk) (le_max_left _ _)) (persist was.2)
        rwa [TcpEffect.probeAt_of_unprobed (ms.trans unprobed), TcpEffect.probeAt_of_unprobed unprobed]
      | Owed | Next =>
        cases some_ : after.incarnation.retrans.probe_owed with
        | No => cases none_.symm.trans (owed.mp some_)
        | Owed | Next => exact le_rfl
    · next probed => exact (persist was.2).trans_eq (probeReached_of_probed probed)
  · exact (ite_eq_right on).trans_le (Nat.zero_le _)

/-- Owed, and with no wait for a next probe, the probe itself leaves no more probe work. -/
theorem probeWork_le_of_owed (state : HasFourTuple after.incarnation.state → HasFourTuple before.incarnation.state)
    (probing : TcpEffect.probing after = true → TcpEffect.probing before = true)
    (unprobed : after.incarnation.retrans.probe_ms = 0#u64) (owed : after.incarnation.retrans.probe_owed ≠ .No)
    (ack : after.incarnation.timers.ack = seq.FAR ∨ after.incarnation.timers.ack = before.incarnation.timers.ack) :
    probeWork clk after ≤ probeWork clk before := by
  by_cases on : HasFourTuple after.incarnation.state ∧ TcpEffect.probing after = true
  · refine le_trans (le_of_eq ?_) ((ackRuns_le ack).trans (ackRuns_le_probeWork (state on.1) (probing on.2)))
    rw [probeWork, ite_eq_left on, ite_eq_left unprobed]
    cases none_ : after.incarnation.retrans.probe_owed with
    | No => exact absurd none_ owed
    | Owed | Next => exact Nat.zero_add _
  · exact (ite_eq_right on).trans_le (Nat.zero_le _)

end TcpLayerTopTimersBurst
