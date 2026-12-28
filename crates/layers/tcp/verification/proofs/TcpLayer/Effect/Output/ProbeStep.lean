import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Arrive.ListenAgain
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Output.ProbeTimeout
import TcpLayer.Effect.Seq.Constants

/-! # The probe step of a tick

After its main step a tick whose persist timer has run out on a probing row sets that timer to the time of the probe,
or, when that has come, runs the probes' timeout; then it settles the timers (`ProbingTail`). `tail_outcome`: a row
left neither closed nor listening is the main step's, or it waits for its first probe, or it owes a probe, its persist
timer set past `now` (`probeAgainAt_later`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerRetransmitTimeout (TimeoutCountedRun)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The row with its wake time settled. -/
def settledRow (row : conn.Conn B E) : conn.Conn B E :=
  { row with incarnation.timers.wake := wakeOf row.incarnation.timers }

variable (iR iM eR eM) in
/-- What the tail of a tick at `now` leaves of the probing row `row` whose persist timer has run out. -/
inductive ProbingTail (row : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  /-- The first probe is not due yet: the persist timer runs on to its time. -/
  | early (unprobed : row.incarnation.retrans.probe_ms = 0#u64) (early : probeDue row now = false) :
      ProbingTail row now (settledRow (probeTimed row))
  /-- The timeout reached R2. -/
  | ended {out : conn.Conn B E} (probe : probeDue row now = true)
      (timeout : output.Conn.probe_timeout iR iM eR eM row now = ok (true, out)) :
      ProbingTail row now out
  /-- A probe is owed. -/
  | owed {out : conn.Conn B E} (probe : probeDue row now = true)
      (timeout : output.Conn.probe_timeout iR iM eR eM row now = ok (false, out)) :
      ProbingTail row now (settledRow out)

/-- A timeout that ends a row leaves it closed or listening. -/
theorem state_of_ended {row out : conn.Conn B E} {now : U64} (run : TimeoutCountedRun iR iM eR eM row now true out) :
    out.incarnation.state = .Closed ∨ out.incarnation.state = .Listen := by
  cases run with
  | listen _ _ _ _ listen =>
    obtain ⟨again⟩ := (TcpLayerPassiveBackToListen.passive_back_to_listen_effect _ _ _ _ _ _).mp listen
    rw [listen_again_eq] at again
    rw [← Library.ok_inj again]
    refine Or.inr ?_
    unfold TcpLayerPassiveBackToListen.abandon
    split <;> rfl
  | close _ _ _ _ _ _ _ closeRow =>
    rw [close_row_eq] at closeRow
    rw [← Library.ok_inj closeRow]
    exact Or.inl rfl

/-- The outcomes of a tick's tail that leaves its row neither closed nor listening: the main step's row (`kept`),
the row that waits for its first probe, or the row that owes one. -/
theorem tail_outcome {main kept after : conn.Conn B E} {now : U64} {due : Prop}
    (plain : (due → probing main = false) → after = kept)
    (probes : due → probing main = true → ProbingTail iR iM eR eM main now after)
    (live : after.incarnation.state ≠ .Closed ∧ after.incarnation.state ≠ .Listen) :
    (after = kept ∧ (due → probing main = false)) ∨
      (probing main = true ∧ probeDue main now = false ∧ after = settledRow (probeTimed main)) ∨
      after = settledRow (probeOwed (timedOut main) now) := by
  by_cases quiet : due → probing main = false
  · exact Or.inl ⟨plain quiet, quiet⟩
  · obtain ⟨reached, on⟩ := Classical.not_imp.mp quiet
    have on := Bool.eq_true_of_not_eq_false on
    cases probes reached on with
    | early _ early => exact .inr (.inl ⟨on, early, rfl⟩)
    | ended _ timeout =>
      rcases probe_timeout_cases on timeout with ⟨-, -, counted⟩ | ⟨goesOn, -⟩
      · exact ((state_of_ended counted).elim live.1 live.2).elim
      · cases goesOn
    | owed _ timeout =>
      rcases probe_timeout_cases on timeout with ⟨ended, -⟩ | ⟨-, -, rfl⟩
      · cases ended
      · exact .inr (.inr rfl)

/-- The persist timer of a row that waits for its first probe is set past the clock. -/
theorem probeTimed_later {row : conn.Conn B E} {now : U64} (probes : probing row = true)
    (early : probeDue row now = false) :
    ¬ ((probeAt row).val ≤ now.val ∧ (probeAt row).val < seq.FAR.val) :=
  fun due => Bool.false_ne_true (early.symm.trans (probeDue_iff.mpr ⟨probes, due⟩))

/-- The persist timer of a row that owes a probe is set past the clock. -/
theorem probeAgainAt_later (row : conn.Conn B E) (now : U64) (positive : 0 < row.incarnation.rtt.rto.val) :
    ¬ ((probeAgainAt row now).val ≤ now.val ∧ (probeAgainAt row now).val < seq.FAR.val) := by
  have rto := rtoMs_val row
  have far := seq.FAR_val_max
  have positiveFar : 0 < seq.FAR.val := by rw [seq.FAR_val]; decide
  have sum := Library.u64_saturating_add_val now (rtoMs row)
  unfold probeAgainAt
  omega

end TcpEffect
