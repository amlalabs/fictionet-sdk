import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Output.FirstUntimed
import TcpLayer.Effect.Output.Probing
import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Inv.TopInv.RowDefs.R2Blocked
import TcpLayer.Lemmas.Timers.Settled.PlanQuietly

/-! # A connection that starts no timer when its segment is put off

At one time `at_` a connection is settled when a segment of it that is put off then starts no retransmission timer
(RFC 6298 section 5.1). Either it has nothing to send before a timer runs out (`Rests`), or the timer of what goes first
runs already (`Timed`), or what goes is a bare acknowledgment, and its text waits (`BareGoes`). A step that changes only
the timers and the marks keeps that (`TimerStep.keeps`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect
open TcpLayerTopStreamResendGate (R2Blocked)

set_option autoImplicit false

namespace TcpLayerSettled

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
  (at_ : U64)

/-- A probe that is not owed yet, after another one, waits past `at_`. -/
def ProbeAhead (row : conn.Conn B E) : Prop :=
  liveState row.incarnation.state = true → probing row = true → row.incarnation.retrans.first_handoff = .None →
    row.incarnation.retrans.probe_ms ≠ 0#u64 → row.incarnation.retrans.probe_owed = .No →
    at_.val < row.incarnation.timers.persist.val

/-- No segment of the connection waits for the layer below to take it. -/
abbrev Unmarked (row : conn.Conn B E) : Prop := row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0

/-- The connection owes nothing, and no timer runs out by `at_`. -/
structure Rests (row : conn.Conn B E) : Prop where
  owes : row.owes = false
  unmarked : Unmarked row
  wake : at_.val < row.incarnation.timers.wake.val

/-- Nothing waits to go for the first time without a timer or a count. -/
structure Timed (row : conn.Conn B E) : Prop where
  started : firstWaits row = false
  unseated : synUnsent row = true → row.incarnation.send.una = row.incarnation.send.iss
  probe : ProbeAhead at_ row

/-- Text or the FIN waits with nothing in flight, but the planner sends a bare segment. -/
structure BareGoes (row : conn.Conn B E) : Prop where
  opened : Opened row.incarnation.state
  clock : row.now = at_
  acked : row.incarnation.send.iss.val < row.incarnation.send.una.val
  empty : row.incarnation.send.max = row.incarnation.send.una
  flat : row.incarnation.send.next = row.incarnation.send.una
  waits : waitsWith row (unsentOf row) = true
  handoff : row.incarnation.retrans.first_handoff = .Deferred → row.incarnation.send.window = 0#u64
  answers : row.incarnation.ack_owed = true ∨ row.incarnation.send.window ≠ 0#u64
  /-- A probe that would go before the acknowledgment is held back by R2. -/
  probe_blocked : row.incarnation.retrans.probe_owed = .Next → row.incarnation.send.window = 0#u64 → R2Blocked row at_
  plans : ∃ plan, output.Conn.plan iR iM eR eM row = ok (.Segment plan) ∧ Bare plan

/-- No segment of the connection that goes at `at_` starts a timer, whatever ran out by then. -/
structure Stands (row : conn.Conn B E) : Prop where
  retransmit : at_.val < row.incarnation.timers.retransmit.val
  rto : liveState row.incarnation.state = true → 0 < row.incarnation.rtt.rto.val
  kind : Timed at_ row ∨ BareGoes iR iM eR eM at_ row

/-- **A segment of the connection that is put off at `at_` starts no timer, now or after another step at `at_`.** -/
def Settled (row : conn.Conn B E) : Prop :=
  (Rests at_ row ∧ at_.val < row.incarnation.timers.retransmit.val) ∨ Stands iR iM eR eM at_ row

theorem Settled.retransmit {iR iM eR eM at_} {row : conn.Conn B E} (settled : Settled iR iM eR eM at_ row) :
    at_.val < row.incarnation.timers.retransmit.val :=
  settled.elim And.right Stands.retransmit

/-- From `old` to `row` only timers and marks change, but the retransmission timer. The persist timer has run out by
`at_` in both, or in neither, where a bare segment goes in an open window. -/
structure TimerStep (old row : conn.Conn B E) : Prop where
  same : row = withTimersOf old row := by rfl
  retransmit : row.incarnation.timers.retransmit = old.incarnation.timers.retransmit := by rfl
  handoff : row.incarnation.retrans.first_handoff = old.incarnation.retrans.first_handoff := by rfl
  marks : row.incarnation.cold_mask &&& planNewColdMask = old.incarnation.cold_mask &&& planNewColdMask := by rfl
  ack : old.incarnation.ack_owed = true → row.incarnation.ack_owed = true := by exact id
  next : row.incarnation.retrans.probe_owed = .Next → old.incarnation.retrans.probe_owed = .Next := by exact id
  blocked : R2Blocked old at_ → R2Blocked row at_ := by exact id
  keepAlive : old.incarnation.keep_alive_owed = .Owed → row.incarnation.keep_alive_owed = .Owed := by exact id
  probe : ProbeAhead at_ old → (firstUntimed row = true → firstUntimed old = true) ∧ ProbeAhead at_ row := by
    exact fun ahead => ⟨id, ahead⟩
  persist : BareGoes iR iM eR eM at_ old →
    seq.reached row.incarnation.timers.persist at_ = seq.reached old.incarnation.timers.persist at_ ∨
      old.incarnation.send.window = 0#u64 := by exact fun _ => .inl rfl

variable {iR iM eR eM at_} {old row : conn.Conn B E}

private theorem TimerStep.sameText (step : TimerStep iR iM eR eM at_ old row) (bare : BareGoes iR iM eR eM at_ old) :
    SameText old row where
  flat := bare.flat
  started := by rw [bare.flat]; exact Nat.zero_lt_of_lt bare.acked
  synchronized := by rcases bare.opened with is | is | is | is | is | is <;> simp [BeforeSync, is]
  marks := step.marks
  persist := by rw [bare.clock]; exact step.persist bare
  answers := by
    cases still : row.incarnation.ack_owed with
    | true => exact .inl rfl
    | false =>
      have quiet : old.incarnation.ack_owed = false := Bool.eq_false_iff.mpr fun owed => by simp [step.ack owed] at still
      exact .inr ⟨quiet, rfl, probing_of_window (bare.answers.resolve_left (by simp [quiet])), step.keepAlive⟩

theorem TimerStep.keeps (step : TimerStep iR iM eR eM at_ old row) (stands : Stands iR iM eR eM at_ old) :
    Stands iR iM eR eM at_ row := by
  refine ⟨step.retransmit ▸ stands.retransmit, by rw [step.same]; exact stands.rto, ?_⟩
  rcases stands.kind with timed | bare
  · obtain ⟨untimed, ahead⟩ := step.probe timed.probe
    refine .inl ⟨Bool.eq_false_iff.mpr fun first => ?_, by rw [step.same]; exact timed.unseated, ahead⟩
    have ⟨now, waits⟩ := Bool.and_eq_true_iff.mp first
    refine Bool.eq_false_iff.mp timed.started (Bool.and_eq_true_iff.mpr ⟨untimed now, ?_⟩)
    rw [step.same] at waits
    exact waits
  · obtain ⟨plan, run, isBare⟩ := bare.plans
    obtain ⟨next, run, quietly⟩ := plan_quietly (step.sameText bare) bare.waits bare.opened
      (by rw [bare.flat]; exact fun same => bare.acked.ne' (congrArg UScalar.val same)) run
    have goes : ∃ plan, next = .Segment plan ∧ Bare plan := by
      cases quietly with
      | same => exact ⟨plan, rfl, isBare⟩
      | bare _ is => exact ⟨_, rfl, is⟩
      | none was => exact absurd rfl (was plan)
    obtain ⟨plan, rfl, isBare⟩ := goes
    have answers := bare.answers.imp_left step.ack
    have handoff := bare.handoff
    have probe_blocked (next : row.incarnation.retrans.probe_owed = .Next) (shut : old.incarnation.send.window = 0#u64) :=
      step.blocked (bare.probe_blocked (step.next next) shut)
    rw [← step.handoff] at handoff
    refine .inr ?_
    rw [step.same] at answers handoff probe_blocked ⊢
    exact { bare with handoff, answers, probe_blocked, plans := ⟨plan, run, isBare⟩ }

/-- A connection that is not open has no segment that starts a timer. -/
theorem Stands.of_dead (dead : liveState row.incarnation.state = false)
    (retransmit : at_.val < row.incarnation.timers.retransmit.val) : Stands iR iM eR eM at_ row where
  retransmit
  rto := fun live => by simp [dead] at live
  kind := .inl {
    started := by simp [firstWaits, firstUntimed, dead]
    unseated := fun unsent => by
      rcases ((synUnsent_true _).mp unsent).2.1 with is | is <;> rw [is] at dead <;> cases dead
    probe := fun live => by simp [dead] at live }

/-- A connection that has ended has all its timers stopped. -/
theorem Stands.of_ended (dead : liveState row.incarnation.state = false) (below : at_.val < seq.FAR.val)
    (stopped : row.incarnation.timers = conn.Timers.NONE) : Stands iR iM eR eM at_ row :=
  .of_dead dead (by rw [stopped]; simpa [conn.Timers.NONE_eq] using below)

end TcpLayerSettled
