import TcpLayer.Effect.Output.ProbingFinNotSent
import TcpLayer.Effect.Output.TickWaiter
import TcpLayer.Lemmas.Late.ClosedRow
import TcpLayer.Lemmas.Timers.Settled.Settled

/-! # A settled connection stays settled over a tick

A tick at `at_` finds no retransmission timer that has run out. It may owe an acknowledgment, a keep-alive or a probe,
or it ends the connection, and none of these leaves something that starts a timer. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect TcpLayerLate
open TcpLayerTopStreamResendGate (R2Blocked)

set_option autoImplicit false

namespace TcpLayerSettled

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row out : conn.Conn B E} {at_ : U64}

private theorem arm_idle_keeps (run : alive.Conn.arm_idle iR iM eR eM row = ok out)
    (stands : Stands iR iM eR eM at_ row) : Stands iR iM eR eM at_ out := by
  rw [arm_idle_eq] at run
  obtain rfl := Library.ok_inj run
  exact TimerStep.keeps {} stands

private theorem keep_alive_due_keeps (run : alive.Conn.keep_alive_due iR iM eR eM row at_ = ok (false, out))
    (stands : Stands iR iM eR eM at_ row) : Stands iR iM eR eM at_ out := by
  cases (keep_alive_due_effect iR iM eR eM row at_ _).mp run with
  | owed => exact TimerStep.keeps { keepAlive := fun _ => rfl } stands
  | owedAck => exact TimerStep.keeps { ack := fun _ => rfl, keepAlive := fun _ => rfl } stands
  | restart => exact TimerStep.keeps {} stands

private theorem idle_due_keeps (run : alive.Conn.idle_due iR iM eR eM row at_ = ok (false, out))
    (stands : Stands iR iM eR eM at_ row) : Stands iR iM eR eM at_ out := by
  have rearm {row : conn.Conn B E} (stands : Stands iR iM eR eM at_ row)
      (run : IdleDueRearm iR iM eR eM row at_ (false, out)) : Stands iR iM eR eM at_ out := by
    cases run with
    | keepAlive _ keep arm => exact arm_idle_keeps arm (keep_alive_due_keeps keep stands)
    | noKeepAlive _ arm => exact arm_idle_keeps arm stands
  cases (idle_due_effect iR iM eR eM row at_ _).mp run with
  | quiet => exact stands
  | rearm _ _ _ _ arm => exact rearm stands arm
  | answered _ _ _ _ arm => exact rearm stands arm

private theorem ack_due_keeps {due : Bool} : tickAckOwed row due = true ∨ tickAckOwed row due = row.incarnation.ack_owed := by
  cases due
  · exact .inr rfl
  · exact .inl rfl

/-- The timeout owes a probe. Before it a probe that was not owed was the first one, or its timer had not run out. -/
private theorem probe_keeps (probes : probing row = true) (due : row.incarnation.timers.persist.val ≤ at_.val)
    (run : output.Conn.probe_timeout iR iM eR eM row at_ = ok (false, out)) (stands : Stands iR iM eR eM at_ row) :
    Stands iR iM eR eM at_ (settledRow out) := by
  obtain ⟨ended, -⟩ | ⟨-, -, rfl⟩ := probe_timeout_cases probes run
  · cases ended
  refine TimerStep.keeps (old := row) {
    marks := ?_, ack := ?_, next := probeAsked_next.mp, blocked := ?_, probe := ?_
    persist := fun _ => .inr (probing_iff.mp probes).1 } stands
  · exact UScalar.eq_of_val_eq (timedOut_bit row planNewColdMask (by rw [planNewColdMask_eq, conn.COLD_RX_eq]; decide))
  · intro owed
    change (_ || row.incarnation.ack_owed) = true
    rw [owed, Bool.or_true]
  · refine fun blocked => (blocked.counted ?_ : R2Blocked { row with
      incarnation.retrans.retransmissions := (timedOut row).incarnation.retrans.retransmissions } at_)
    rcases timedOut_eq row with is | is <;> rw [is]
    change _ ≤ (TcpLayerRetransmitTimeout.counted row).val
    unfold TcpLayerRetransmitTimeout.counted
    split
    · rw [core.num.U8.saturating_add_val_eq]
      have := row.incarnation.retrans.retransmissions.hBounds
      scalar_tac
    · exact le_rfl
  · refine fun ahead => ⟨fun untimed => ?_, fun _ _ _ _ no => absurd no (probeAsked_ne_no _)⟩
    obtain ⟨empty, live, first, again⟩ := firstUntimed_iff.mp untimed
    refine firstUntimed_iff.mpr ⟨empty, live, fun none_ => ⟨(first none_).1, or_iff_not_imp_left.mpr fun probed => ?_⟩, again⟩
    refine ⟨?_, ((first none_).2.resolve_left probed).2⟩
    cases owed : row.incarnation.retrans.probe_owed with
    | No => exact absurd due (Nat.not_le_of_lt (ahead live probes none_ probed owed))
    | Owed | Next => nofun

private theorem tail_keeps (below : at_.val < seq.FAR.val) (run : TickTailRun iR iM eR eM row at_ out)
    (stands : Stands iR iM eR eM at_ row) : Stands iR iM eR eM at_ out := by
  have acked {due : Bool} : Stands iR iM eR eM at_ (tickAcked row due) :=
    TimerStep.keeps { ack := fun owed => ack_due_keeps.elim id (·.trans owed) } stands
  cases run with
  | not_due _ _ settle =>
    rw [settle_eq] at settle
    obtain rfl := Library.ok_inj settle
    exact TimerStep.keeps { ack := fun owed => ack_due_keeps.elim id (·.trans owed) } stands
  | probing _ due probes tail =>
    rw [TcpLayerTier1.seq_reached_eq] at due
    cases tail with
    | early unprobed =>
      exact TimerStep.keeps (old := tickAcked row _) {
        probe := fun _ => ⟨id, fun _ _ _ probed => absurd unprobed probed⟩
        persist := fun _ => .inr (probing_iff.mp probes).1 } acked
    | ended _ timeout =>
      obtain ⟨-, -, count⟩ | ⟨goesOn, -⟩ := probe_timeout_cases probes timeout
      · cases count with
        | listen _ _ _ _ listen =>
          exact .of_ended (by rw [listening_row listen]; rfl) below (listening_timers listen)
        | close _ _ _ _ _ _ _ close => exact .of_ended (by rw [closed_row close]; rfl) below (closed_timers close)
      · cases goesOn
    | owed _ timeout => exact probe_keeps probes (of_decide_eq_true (Library.ok_inj due)).1 timeout acked
  | persist_due _ due no_probe read settle =>
    rw [settle_eq] at settle
    obtain rfl := Library.ok_inj settle
    refine TimerStep.keeps {
      ack := fun owed => ack_due_keeps.elim id (·.trans owed)
      probe := fun _ => ⟨id, fun _ probes => absurd probes (Bool.eq_false_iff.mp no_probe)⟩
      persist := fun bare => .inl ?_ } stands
    rw [conn.Conn.unsent_eq] at read
    have same : unsentOf row = _ := Library.ok_inj read
    have waits := same ▸ bare.waits
    have open_ : tickSynState row.incarnation.state = false := by
      rcases bare.opened with is | is | is | is | is | is <;> rw [is] <;> rfl
    simp [tickPersistTimer, waits, open_, bare.empty]

/-- The clock of the connection moves up to `at_`. -/
theorem Stands.clocked (stands : Stands iR iM eR eM at_ row) : Stands iR iM eR eM at_ (tickClocked row at_) := by
  refine ⟨stands.retransmit, stands.rto, stands.kind.imp (fun timed => ⟨timed.started, timed.unseated, timed.probe⟩) fun bare => ?_⟩
  have same : tickClocked row at_ = row := by simp [tickClocked, tickClock, ← bare.clock]
  rw [same]
  exact bare

/-- **A settled connection stays settled over a tick.** -/
theorem Settled.of_tick (below : at_.val < seq.FAR.val) (run : output.Conn.tick iR iM eR eM row at_ = ok out)
    (settled : Settled iR iM eR eM at_ row) : Settled iR iM eR eM at_ out := by
  have closed {last : conn.Conn B E} (close : arrive.Conn.close_row iR iM eR eM last = ok out) :
      Settled iR iM eR eM at_ out := .inr (.of_ended (by rw [closed_row close]; rfl) below (closed_timers close))
  cases tick_to_run iR iM eR eM run with
  | quiet =>
    exact settled.imp (fun ⟨rests, later⟩ => ⟨⟨rests.owes, rests.unmarked, rests.wake⟩, later⟩) .clocked
  | time_wait_close _ _ close => exact closed close
  | fin_wait_2_deleted _ _ _ delete =>
    rw [flush_and_close_eq] at delete
    exact closed delete
  | idle_closed _ _ _ idle => exact (closed_idle idle).elim fun _ => closed
  | timers _ due _ idle retrans tail =>
    rcases settled with ⟨rests, -⟩ | stands
    · have := rests.wake
      rcases tickWakeDue_iff.mp due with ⟨early, -⟩ | ⟨rfl, -⟩ <;> omega
    have owed : Stands iR iM eR eM at_ (tickOwedRow row at_) := TimerStep.keeps {} stands.clocked
    have first := idle_due_keeps idle owed
    refine .inr (tail_keeps below tail ?_)
    cases retrans with
    | not_due => exact first
    | timeout over | ecn_hold_none over | ecn_hold_deferred_wait over | ecn_hold_deferred_due over =>
      rw [TcpLayerTier1.seq_reached_eq] at over
      exact absurd (of_decide_eq_true (Library.ok_inj over)).1 (Nat.not_le_of_lt first.retransmit)

end TcpLayerSettled
