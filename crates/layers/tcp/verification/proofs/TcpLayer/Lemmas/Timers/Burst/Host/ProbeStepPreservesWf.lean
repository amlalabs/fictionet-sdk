import TcpLayer.Effect.Output.Tick
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Effect.Output.ProbeTimeout
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc

/-! # The probe's timeout keeps a well-formed row

`burstRowWf_probe_timeout`: a row the main step of `Conn::tick` left, whose persist timer ran
out while it probed a closed window, stays well formed. `probe_timeout` either ends the row at
R2 (`close_row`, or back to LISTEN) or goes on with the timeout counted, a probe owed and the
persist timer set again (`probe_timeout_cases`); it changes no send variable, no setting and no
idle deadline of a row that goes on (`burstRowWf_live`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent TcpLayerTopTimersProgress
open TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersBurstHost

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lwE : PoolProofs.Lawful eR eM} {now : U64}

/-- The frame of `BurstRowWf` for a row with a connection that is not half open: the timers other than the idle
one, the delayed ACK, the count of timeouts and the reports may move. -/
theorem burstRowWf_live {row : conn.Conn B E} {mask : U8} {timers : conn.Timers} {acked : Bool}
    {retrans : conn.RetransLimits} {reports : conn.Reports}
    (wf : BurstRowWf lwE now row) (four : HasFourTuple row.state)
    (cold : mask.val &&& conn.COLD_TX.val = row.incarnation.cold_mask.val &&& conn.COLD_TX.val)
    (idle : timers.idle = row.incarnation.timers.idle)
    (handoff : retrans.first_handoff = row.incarnation.retrans.first_handoff)
    (probe : retrans.probe_ms = row.incarnation.retrans.probe_ms)
    (retried : retrans.retry_since = row.incarnation.retrans.retry_since)
    (probed : retrans.probe_since = row.incarnation.retrans.probe_since)
    (opened : TcpEffect.halfOpenPassive row = false) :
    BurstRowWf lwE now { row with
      incarnation := { row.incarnation with
        cold_mask := mask, timers := timers, ack_owed := acked, retrans := retrans },
      reports := reports } := by
  set out : conn.Conn B E := { row with
    incarnation := { row.incarnation with
      cold_mask := mask, timers := timers, ack_owed := acked, retrans := retrans },
    reports := reports } with outDef
  have deadline : userTimeoutDeadline out = userTimeoutDeadline row := by
    have waits : TcpEffect.undelivered out = TcpEffect.undelivered row :=
      TcpEffect.undelivered_congr rfl rfl handoff probe
    have since : TcpEffect.undeliveredSince out = TcpEffect.undeliveredSince row := by
      unfold TcpEffect.undeliveredSince
      rw [show out.incarnation.retrans.probe_since = _ from probed,
        show out.incarnation.retrans.retry_since = _ from retried]
    have probing : TcpEffect.probing out = TcpEffect.probing row := TcpEffect.probing_frame rfl rfl
    have answered : TcpEffect.resendAnswered out = TcpEffect.resendAnswered row :=
      TcpEffect.resendAnswered_frame rfl rfl
    unfold userTimeoutDeadline
    rw [waits, since, probing, answered, show TcpEffect.halfOpenPassive out = false from opened, opened]
    rfl
  have idleRead : out.timers.idle = row.timers.idle := idle
  refine ⟨wf.ka_ms_ok, wf.ut_ms_ok, wf.idle_off_iff, wf.idle_off_ka,
    fun closed => ?_, fun listen => ?_,
    ⟨by rw [idleRead]; exact wf.idle_exact.1, wf.idle_exact.2.1, fun on =>
      ⟨(wf.idle_exact.2.2 on).1, (wf.idle_exact.2.2 on).2.trans deadline.symm⟩⟩,
    fun tuple => ?_, wf.now_le, wf.rto_cap, wf.syn_unheld, wf.syn_una⟩
  · change row.state = _ at closed
    rw [closed] at four
    exact four.elim
  · change row.state = _ at listen
    rw [listen] at four
    exact four.elim
  · obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := wf.ft tuple
    exact ⟨fun tx none => a1 tx (cold.symm.trans none),
      a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10,
      ⟨by rw [idleRead]; exact a11.1, a11.2.1,
        by rw [deadline]; exact a11.2.2.1, a11.2.2.2⟩,
      a12, a13⟩

/-- What a probe's timeout keeps of a row of the burst walk: well formed, no higher segment
budget, no more path repair, and flight records a planner can read. -/
def KeepsBurst (lwE : PoolProofs.Lawful eR eM) (now : U64) (row out : conn.Conn B E) : Prop :=
  BurstRowWf lwE now out ∧ rowMssBudget out ≤ rowMssBudget row ∧
    TcpLayerFlight.flightRetryWork out.flight ≤ TcpLayerFlight.flightRetryWork row.flight ∧
    (PlanningFlightWf lwE row → PlanningFlightWf lwE out)

/-- The step after others that kept the budget, the repairs and the records. -/
theorem KeepsBurst.after {before row middle out : conn.Conn B E} (last : KeepsBurst lwE now row out)
    (budget : rowMssBudget row ≤ rowMssBudget middle) (first : rowMssBudget middle ≤ rowMssBudget before)
    (work : TcpLayerFlight.flightRetryWork row.flight ≤ TcpLayerFlight.flightRetryWork middle.flight)
    (firstWork : TcpLayerFlight.flightRetryWork middle.flight ≤ TcpLayerFlight.flightRetryWork before.flight)
    (flight : PlanningFlightWf lwE before → PlanningFlightWf lwE row) : KeepsBurst lwE now before out :=
  ⟨last.1, last.2.1.trans (budget.trans first), last.2.2.1.trans (work.trans firstWork), last.2.2.2 ∘ flight⟩

/-- A row the probe's timeout ended at R2 is stopped: CLOSED or LISTEN, its timers off. -/
theorem probe_ended_keeps {row out : conn.Conn B E} {ackDue : Bool}
    (wf : BurstRowWf lwE now row)
    (probing : TcpEffect.probing (TcpEffect.tickAcked row ackDue) = true)
    (timeout : output.Conn.probe_timeout iR iM eR eM (TcpEffect.tickAcked row ackDue) now =
      ok (true, out)) : KeepsBurst lwE now row out := by
  rcases TcpEffect.probe_timeout_cases probing timeout with ⟨_, _, run⟩ | ⟨impossible, _⟩
  · cases run with
    | listen _ _ _ _ listen =>
      obtain ⟨_, listener, _, ran, shape, _, _, _, _⟩ :=
        TcpLayerTopTimersTickRto.passive_back_to_listen_spec iR iM eR eM
          (TcpLayerRetransmitTimeout.advised (TcpEffect.tickAcked row ackDue))
      rw [ran] at listen
      obtain rfl := ok_inj listen
      rw [shape]
      refine ⟨stopped_burst_wf (Or.inr rfl) rfl rfl rfl wf.idle_off_iff wf.now_le, ?_, ?_, ?_⟩
      · simp [rowMssBudget]
      · simp only [TcpLayerFlight.flightRetryWork_cancelled, Nat.zero_le]
      · intro _
        exact ⟨FlightWf.of_clear _ _ _ _ _ _, fun _ => ⟨rfl, rfl⟩⟩
    | close _ _ _ _ _ _ _ closeRow =>
      obtain ⟨_, closed, _, ran, shape, _, _, _, _⟩ :=
        TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM _
      rw [ran] at closeRow
      obtain rfl := ok_inj closeRow
      rw [shape]
      refine ⟨stopped_burst_wf (Or.inl rfl) rfl rfl rfl wf.idle_off_iff wf.now_le, ?_, ?_, ?_⟩
      · simp [rowMssBudget]
      · simp only [TcpLayerFlight.flightRetryWork_cancelled, Nat.zero_le]
      · intro _
        exact ⟨FlightWf.of_clear _ _ _ _ _ _, fun _ => ⟨rfl, rfl⟩⟩
  · cases impossible

/-- A row that goes on with a probe owed, its timers settled. -/
theorem probe_owed_keeps {row out : conn.Conn B E} {ackDue : Bool} {settled : conn.Timers}
    (wf : BurstRowWf lwE now row) (four : HasFourTuple row.state)
    (probing : TcpEffect.probing (TcpEffect.tickAcked row ackDue) = true)
    (timeout : output.Conn.probe_timeout iR iM eR eM (TcpEffect.tickAcked row ackDue) now =
      ok (false, out))
    (settle : conn.Timers.settle out.incarnation.timers = ok settled) :
    KeepsBurst lwE now row
      { out with incarnation := { out.incarnation with timers := settled } } := by
  have opened : TcpEffect.halfOpenPassive row = false := Bool.eq_false_iff.mpr fun half => by
    have past := (TcpEffect.probing_iff.mp probing).2.2.1
    exact absurd (congrArg UScalar.val (wf.syn_una ((TcpEffect.halfOpenPassive_iff row).mp half).1)).symm past.ne
  rcases TcpEffect.probe_timeout_cases probing timeout with ⟨impossible, _⟩ | ⟨_, _, shape⟩
  · cases impossible
  rw [TcpEffect.settle_eq] at settle
  obtain rfl := ok_inj settle
  subst shape
  exact ⟨burstRowWf_live (row := row) wf four
    (TcpEffect.timedOut_bit _ _ (by rewrite [conn.COLD_RX_eq, conn.COLD_TX_eq]; decide)) rfl rfl rfl rfl rfl opened,
    (rowMssBudget_eq rfl rfl).le, le_rfl, fun flight => flight.kept rfl rfl rfl⟩

end TcpLayerTopTimersBurstHost
