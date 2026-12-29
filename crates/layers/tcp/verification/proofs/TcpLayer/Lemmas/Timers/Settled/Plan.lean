import TcpLayer.Effect.Output.ArmPersist
import TcpLayer.Effect.Output.Constants
import TcpLayer.Effect.Output.Hold
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpLayer.Effect.Output.ResumeWait
import TcpLayer.Effect.Tcp.PlanRowRun
import TcpLayer.Effect.Tcp.SeatSynIss
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Lemmas.Timers.Settled.Tick

/-! # A settled connection stays settled when a segment is planned

The planner sets the persist timer to a time after `at_`, or stops it, or in a closed window sets it to when the first
probe is due. A SYN gets its sequence number and still has no timer to start. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerSettled

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row out : conn.Conn B E} {at_ : U64}

/-- A later time than `at_`, if the clock has one. -/
theorem later (below : at_.val < seq.FAR.val) {wait : U64} (some_ : 0 < wait.val) :
    at_.val < (core.num.U64.saturating_add at_ wait).val := by
  rw [Library.u64_saturating_add_val]
  rw [seq.FAR_val] at below
  scalar_tac

theorem persistMs_pos (rto : 0 < row.incarnation.rtt.rto.val) : 0 < (persistMsOf row (rtoMs row)).val := by
  unfold persistMsOf
  split
  · rw [output.SWS_OVERRIDE_MS_eq]; decide
  · simpa [rtoMs_val, seq.FAR_val] using rto

theorem live_of_opened (opened : Opened row.incarnation.state) : liveState row.incarnation.state = true := by
  rcases opened with is | is | is | is | is | is <;> rw [is] <;> rfl

/-- The wait for the window starts again: at any time in a closed window, and in an open one at `at_`. -/
theorem Stands.waitedFrom (below : at_.val < seq.FAR.val) (stands : Stands iR iM eR eM at_ row) {since : U64}
    (why : BareGoes iR iM eR eM at_ row → row.incarnation.send.window = 0#u64 ∨ since = at_) :
    Stands iR iM eR eM at_ (waitedFrom row since) := by
  rcases waitTimersFrom_cases row since with same | ⟨-, unprobed, -, -, -, sooner, moved⟩ <;>
    refine TimerStep.keeps (old := row) ?_ stands
  · unfold TcpEffect.waitedFrom; rw [same]; exact {}
  unfold TcpEffect.waitedFrom; rw [moved]
  refine { probe := fun _ => ⟨id, fun _ _ _ probed => absurd unprobed probed⟩, persist := fun bare => (why bare).symm.imp_left ?_ }
  rintro rfl
  have ahead : since.val < (persistFrom row since).val := later below (persistMs_pos (stands.rto (live_of_opened bare.opened)))
  rw [TcpLayerTier1.seq_reached_eq, TcpLayerTier1.seq_reached_eq, decide_eq_false fun over => absurd over.1 (Nat.not_le_of_lt ahead),
    decide_eq_false fun over => absurd over.1 (Nat.not_le_of_lt (ahead.trans sooner))]

private theorem resumed (below : at_.val < seq.FAR.val) (run : output.Conn.resume_wait iR iM eR eM row = ok out) (stands : Stands iR iM eR eM at_ row) :
    Stands iR iM eR eM at_ out := by
  cases (resume_wait_effect iR iM eR eM row out).mp run with
  | closed window => exact stands.waitedFrom below fun _ => .inl window
  | nothing | fits => exact stands
  | held putOff => exact stands.waitedFrom below fun bare => .inl (bare.handoff putOff)

private theorem seated {key : Array U8 32#usize} {micros : Std.U64} {now : U64} (unsent : synUnsent row = true)
    (run : seat_syn_iss iR iM eR eM row key micros now = ok out) (stands : Stands iR iM eR eM at_ row) :
    Stands iR iM eR eM at_ out := by
  obtain ⟨-, opening, atIss⟩ := (synUnsent_true _).mp unsent
  rcases stands.kind with timed | bare
  swap
  · rcases bare.opened with is | is | is | is | is | is <;> simp [is] at opening
  have start := timed.unseated unsent
  have untimed : firstUntimed row = false := by simpa [firstWaits, start] using timed.started
  rw [seat_syn_iss_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, seat, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  cases (seat_iss_effect iR iM eR eM row _ _).mp seat <;>
  · refine ⟨stands.retransmit, stands.rto, .inl ⟨Bool.eq_false_iff.mpr fun first => ?_, fun _ => rfl, fun _ probes => ?_⟩⟩
    · obtain ⟨-, live, first, again⟩ := firstUntimed_iff.mp (Bool.and_eq_true_iff.mp first).1
      exact Bool.eq_false_iff.mp untimed (firstUntimed_iff.mpr ⟨atIss.trans start.symm, live, first, fun put =>
        absurd (again put).1 (by simp [TcpLayerRetransmitTimeout.zeroWindow, TcpEffect.seated, seatedUrgent])⟩)
    · exact absurd (probing_iff.mp probes).2.2.1 (Nat.lt_irrefl _)

/-- The persist timer moves to a later time. -/
private theorem Timed.stands (timed : Timed at_ row) (stands : Stands iR iM eR eM at_ row)
    {timers : conn.Timers} (retransmit : timers.retransmit = row.incarnation.timers.retransmit)
    (persist : timers.persist = row.incarnation.timers.persist ∨
      (liveState row.incarnation.state = true → probing row = true → at_.val < timers.persist.val)) {owes : Bool} :
    Stands iR iM eR eM at_ { row with owes, incarnation.timers := timers } where
  retransmit := stands.retransmit.trans_eq (congrArg UScalar.val retransmit).symm
  rto := stands.rto
  kind := .inl {
    started := Bool.eq_false_iff.mpr fun first => by
      refine Bool.eq_false_iff.mp timed.started ?_
      unfold firstWaits firstUntimed at first ⊢
      rwa [← retransmit]
    unseated := timed.unseated
    probe := fun live probes none_ probed no => persist.elim
      (fun same => (timed.probe live probes none_ probed no).trans_eq (congrArg UScalar.val same).symm) (· live probes) }

/-- The planner holds the text, and sets the persist timer to a later time. -/
private theorem Timed.held (below : at_.val < seq.FAR.val) (run : output.Conn.hold iR iM eR eM row at_ = ok out)
    (timed : Timed at_ row) (stands : Stands iR iM eR eM at_ row) : Stands iR iM eR eM at_ out := by
  cases (hold_effect iR iM eR eM row at_ out).mp run with
  | @mk armed room _ arm _ settle =>
    rw [settle_eq] at settle
    obtain rfl := Library.ok_inj settle
    obtain ⟨persist, rfl, ahead⟩ : ∃ persist, armed = withPersist row persist ∧ (persist = row.incarnation.timers.persist ∨
        (liveState row.incarnation.state = true → probing row = true → at_.val < persist.val)) := by
      cases (arm_persist_effect iR iM eR eM row at_ _).mp arm with
      | outstanding | cleared_empty => exact ⟨_, rfl, .inr fun _ _ => below⟩
      | ecn_hold => exact ⟨_, rfl, .inr fun _ _ => stands.retransmit⟩
      | kept => exact ⟨_, rfl, .inl rfl⟩
      | armed _ _ _ _ _ _ delay =>
        obtain ⟨rto⟩ := (persist_ms_effect iR iM eR eM row _).mp delay
        cases Library.ok_inj (rto.symm.trans (rto_ms_eq iR iM eR eM row))
        exact ⟨_, rfl, .inr fun live _ => later below (persistMs_pos (stands.rto live))⟩
    rcases holdTimers_cases (withPersist row persist) room at_ with same | ⟨next, -⟩
    · refine timed.stands stands ?_ ?_ <;> rw [same]
      exact ahead
    · refine timed.stands stands ?_ ?_ <;> rw [next]
      exact .inr fun _ _ => later below Nat.one_pos

/-- **A settled connection that owes a segment stays settled when one is planned.** -/
theorem Settled.of_plan_row {key : Array U8 32#usize} {micros : Std.U64} {built next : output.Built} {code : U8}
    (below : at_.val < seq.FAR.val) (run : plan_row iR iM eR eM row key micros built at_ = ok (code, out, next))
    (owes : row.owes = true) (settled : Settled iR iM eR eM at_ row) : Settled iR iM eR eM at_ out := by
  rcases settled with ⟨rests, -⟩ | stands
  · cases rests.owes.symm.trans owes
  obtain ⟨seat, resume, seatRun, resumeRun, planned⟩ := plan_row_run run
  have first : Stands iR iM eR eM at_ seat := by
    split at seatRun
    · exact seated ‹_› seatRun stands.clocked
    · exact Library.ok_inj seatRun ▸ stands.clocked
  have stands := resumed below resumeRun first
  refine .inr ?_
  have changed (cc : conn.Cc) : (Stands iR iM eR eM at_ { resume with incarnation.cc := cc }) ∧
      (Timed at_ resume → Timed at_ { resume with incarnation.cc := cc }) := by
    have timed (timed : Timed at_ resume) : Timed at_ { resume with incarnation.cc := cc } :=
      ⟨timed.started, timed.unseated, timed.probe⟩
    exact ⟨⟨stands.retransmit, stands.rto, stands.kind.imp timed fun bare => { bare with plans := bare.plans }⟩, timed⟩
  cases planned with
  | nothing => exact TimerStep.keeps {} stands
  | held chosen hold =>
    rcases stands.kind with timed | bare
    · exact Timed.held below hold ⟨timed.started, timed.unseated, timed.probe⟩ (TimerStep.keeps {} stands)
    · obtain ⟨_, same, -⟩ := bare.plans
      cases Library.ok_inj (chosen.symm.trans same)
  | again chosen text restart =>
    obtain ⟨congestion, cc, -, rfl⟩ := restart_after_idle_shape iR iM eR eM restart
    refine ⟨stands.retransmit, stands.rto, stands.kind.elim (fun timed => .inl ?_) fun bare => ?_⟩
    · exact ⟨timed.started, timed.unseated, timed.probe⟩
    · obtain ⟨_, same, none_, -⟩ := bare.plans
      cases Library.ok_inj (chosen.symm.trans same)
      exact absurd text (by simp [none_])
  | @segment _ cc => exact (changed cc).1
  | @denied plan cc timers _ _ _ chosen _ occupies stopped =>
    obtain ⟨standsCc, timedCc⟩ := changed cc
    rcases stopped with rfl | settle
    · exact TimerStep.keeps {} standsCc
    rw [settle_eq] at settle
    obtain rfl := Library.ok_inj settle
    rcases stands.kind with timed | bare
    · refine (timedCc timed).stands standsCc ?_ (.inr fun _ _ => ?_)
      exacts [rfl, below]
    · obtain ⟨_, same, is⟩ := bare.plans
      cases Library.ok_inj (chosen.symm.trans same)
      have none_ : (arrive.ACK &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
        unfold arrive.ACK arrive.SYN arrive.FIN; rfl
      rw [is.1, is.2, none_] at occupies
      have shut := (probing_iff.mp (by simpa using occupies)).1
      exact TimerStep.keeps (old := { resume with incarnation.cc := cc })
        { probe := fun _ => ⟨id, fun _ _ _ _ _ => below⟩, persist := fun _ => .inr shut } standsCc

end TcpLayerSettled
