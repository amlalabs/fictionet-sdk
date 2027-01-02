import TcpLayer.Effect.Alive.EndProbes
import TcpLayer.Effect.Output.ArmPersist
import TcpLayer.Effect.Output.PersistMs
import TcpLayer.Effect.Output.SentProbe
import TcpLayer.Effect.Output.Waits

/-! # The persist timer at the end of `Conn::sent`

`sentPersist` is the row after that step, and whether a timer moved. `sent_persist_step` is the tactic
with which `Sent.lean` proves the translated step equal to it, in both directions of `sent_effect`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}

/-- An acknowledgment went: a probe that is owed goes next. -/
abbrev probeNext (row : conn.Conn B E) : conn.Conn B E :=
  { row with
    incarnation.retrans.probe_owed := match row.incarnation.retrans.probe_owed with
      | .Owed => .Next
      | owed => owed }

theorem probeNext_no {row : conn.Conn B E} :
    (probeNext row).incarnation.retrans.probe_owed = .No ↔ row.incarnation.retrans.probe_owed = .No := by
  cases owed : row.incarnation.retrans.probe_owed <;> simp [owed]

/-- The persist timer after a segment went, and whether a timer moved. When nothing waits, or something
is outstanding, the timer stops and the window's probes end. A segment before SND.UNA into a closed
window was its probe (`sentProbeRow`). Else the timer runs, and a probe that is owed goes next (`probeNext`). -/
def sentPersist (row : conn.Conn B E) (plan : output.Plan) (unsent now : U64) (changed : Bool) :
    conn.Conn B E × Bool :=
  if !waitsWith row unsent || (row.incarnation.send.max != row.incarnation.send.una) then
    (probesEnded (withPersist row seq.FAR), (row.incarnation.timers.persist != seq.FAR) || changed)
  else if (row.incarnation.send.window = 0#u64) && (plan.seq < row.incarnation.send.una) then
    (sentProbeRow row now, true)
  else if row.incarnation.timers.persist = seq.FAR then
    (withPersist (probeNext row) (core.num.U64.saturating_add now (persistMsOf row (rtoMs row))), true)
  else (probeNext row, changed)

/-- The step ends the window's probes, records a probe, or lets a probe that is owed go next and sets the persist
timer: it keeps a running one and starts a stopped one. -/
theorem sentPersist_cases (row : conn.Conn B E) (plan : output.Plan) (unsent now : U64) (changed : Bool) :
    ((sentPersist row plan unsent now changed).1 = probesEnded (withPersist row seq.FAR) ∧
        (waitsWith row unsent = false ∨ row.incarnation.send.max ≠ row.incarnation.send.una)) ∨
      ((sentPersist row plan unsent now changed).1 = sentProbeRow row now ∧ waitsWith row unsent = true ∧
        row.incarnation.send.max = row.incarnation.send.una ∧ row.incarnation.send.window = 0#u64 ∧
        plan.seq < row.incarnation.send.una) ∨
      ∃ time, (sentPersist row plan unsent now changed).1 = withPersist (probeNext row) time ∧
        (time = row.incarnation.timers.persist ∨
          time = core.num.U64.saturating_add now (persistMsOf row (rtoMs row))) ∧
        ¬ (waitsWith row unsent = true ∧ row.incarnation.send.max = row.incarnation.send.una ∧
          row.incarnation.send.window = 0#u64 ∧ plan.seq < row.incarnation.send.una) := by
  unfold sentPersist
  split
  · rename_i over
    exact .inl ⟨rfl, by simpa using over⟩
  · rename_i waits
    split
    · rename_i asked
      simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or, Bool.not_eq_false, ne_eq,
        Decidable.not_not] at waits
      simp only [Bool.and_eq_true, decide_eq_true_eq] at asked
      exact .inr (.inl ⟨rfl, waits.1, waits.2, asked⟩)
    · rename_i asked
      have other (shut : row.incarnation.send.window = 0#u64) (before : plan.seq < row.incarnation.send.una) : False :=
        asked (by simp only [shut, before, decide_true, Bool.and_self])
      split
      · exact .inr (.inr ⟨_, rfl, .inr rfl, fun on => other on.2.2.1 on.2.2.2⟩)
      · exact .inr (.inr ⟨_, rfl, .inl rfl, fun on => other on.2.2.1 on.2.2.2⟩)

/-- The persist deadline after the step: off when nothing waits or something is outstanding; else the running
one, or one the persist wait after `now`, or after a probe one the next probe's wait after `now`. -/
theorem sentPersist_timer (row : conn.Conn B E) (plan : output.Plan) (unsent now : U64) (changed : Bool) :
    (waitsWith row unsent = false ∨ row.incarnation.send.max ≠ row.incarnation.send.una →
      (sentPersist row plan unsent now changed).1.incarnation.timers.persist = seq.FAR) ∧
    (waitsWith row unsent = true → row.incarnation.send.max = row.incarnation.send.una →
      ((sentPersist row plan unsent now changed).1.incarnation.timers.persist = row.incarnation.timers.persist ∧
        row.incarnation.timers.persist ≠ seq.FAR) ∨
      (sentPersist row plan unsent now changed).1.incarnation.timers.persist =
        core.num.U64.saturating_add now (persistMsOf row (rtoMs row)) ∨
      (sentPersist row plan unsent now changed).1.incarnation.timers.persist =
        core.num.U64.saturating_add now (sentProbeMs row)) := by
  unfold sentPersist
  constructor
  · intro over
    rw [ite_eq_left (by simpa using over)]
    rfl
  · intro waits flat
    rw [ite_eq_right (by simp [waits, flat])]
    split
    · exact .inr (.inr rfl)
    · split
      · exact .inr (.inl rfl)
      · rename_i running
        exact .inl ⟨rfl, running⟩

/-- When the step says that no timer moved, it left the timers as they were. -/
theorem sentPersist_unmoved {row : conn.Conn B E} {plan : output.Plan} {unsent now : U64} {changed : Bool}
    (still : (sentPersist row plan unsent now changed).2 = false) :
    (sentPersist row plan unsent now changed).1.incarnation.timers = row.incarnation.timers ∧ changed = false := by
  unfold sentPersist at still ⊢
  split_ifs at still ⊢
  · obtain ⟨off, still⟩ := Bool.or_eq_false_iff.mp still
    simp only [probesEnded, ← bne_eq_false_iff_eq.mp off, still, and_self]
  · exact ⟨rfl, still⟩

/-- With something in flight the step stops the timer and ends the probes. -/
theorem sentPersist_of_flight {row : conn.Conn B E} (flight : row.incarnation.send.max ≠ row.incarnation.send.una)
    (plan : output.Plan) (unsent now : U64) (changed : Bool) :
    sentPersist row plan unsent now changed =
      (probesEnded (withPersist row seq.FAR), (row.incarnation.timers.persist != seq.FAR) || changed) := by
  unfold sentPersist
  rw [ite_eq_left (by simp [flight])]

/-- With no text left and the FIN gone or not asked for, the step stops the timer and ends the probes. -/
theorem sentPersist_of_done {row : conn.Conn B E} (done : finUnsent row = false) (plan : output.Plan)
    (now : U64) (changed : Bool) :
    sentPersist row plan 0#u64 now changed =
      (probesEnded (withPersist row seq.FAR), (row.incarnation.timers.persist != seq.FAR) || changed) := by
  unfold sentPersist
  rw [ite_eq_left (by simp [waitsWith_eq_false.mpr ⟨rfl, done⟩])]

/-- The translated test that nothing waits, as a `Bool`. -/
theorem not_waits_or_eq (waits other : Bool) : ((¬ waits) || other) = (!waits || other) := by
  cases waits <;> rfl

theorem probesEnded_persist (row : conn.Conn B E) :
    (probesEnded row).incarnation.timers.persist = row.incarnation.timers.persist := rfl

/-- Proves the translated persist step of `sent` equal to `sentPersist`. -/
macro "sent_persist_step" row:term:max plan:term:max unsent:term:max : tactic =>
  `(tactic| (
    unfold sentPersist
    rw [not_waits_or_eq]
    cases (!waitsWith $row $unsent || (($row).incarnation.send.max != ($row).incarnation.send.una)) <;>
      by_cases off : ($row).incarnation.timers.persist = seq.FAR <;>
      cases (decide (($row).incarnation.send.window = 0#u64) &&
        decide (($plan).seq < ($row).incarnation.send.una)) <;>
      cases asked : ($row).incarnation.retrans.probe_owed <;>
      simp only [off, asked, probeNext, bne_self_eq_false, bne_iff_ne, ne_eq, not_false_eq_true, Bool.false_eq_true,
        not_true_eq_false, Bool.true_or, Bool.false_or, ↓reduceIte, bind_ok, uncurry_apply_pair,
        end_probes_eq, probesEnded_persist, sent_probe_eq, persist_ms_eq, lift] <;>
      first | rfl | (rw [← off]; rfl) | (rw [bne_iff_ne.mpr off]; rfl)))

end TcpEffect
