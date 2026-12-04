import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Listen.Restore
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Handshake.SynRecv.Due
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Route
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynRecv.KeepsAwaited
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers
import TcpLayer.Lemmas.RowsInvPlus.Returns
import TcpLayer.Lemmas.RowsInvPlus.Close
import TcpLayer.Step.RowsInvPlus.PreparePhase4
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Residual
import TcpLayer.Lemmas.Timers.Tick.HeldFuture
import TcpLayer.Lemmas.Challenge.Wire
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Step
import TcpLayer.Lemmas.Handshake.SynRecv.SynCheck
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.RestoreSlot
import TcpLayer.Lemmas.Row.Reads.Frame
/-! # TcpLayerTopHandshakeSynRecvDuePlus: RowRecords and LastRecords across a SYN-RECEIVED calm tick -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopHandshakeSynSentDue (rowsInv_of_rowsEquiv)
open TcpLayerTopHandshakeSynSentDuePlus (recordsInv_of_rowsEquiv rowsInvPlus_of_rowsEquiv)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame TickRowOut)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopRowsInvPlusReturns
open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape (TickEcnRelease)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext resumedNext_entries)
open TcpLayerArrive (ok_inj)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvDuePlus

/-! ## Section 2: `RowRecords` and `LastRecords` across a `SYN-RECEIVED` calm tick -/

/-- Across the calm-tick branch of `Conn::tick` on a `SYN-RECEIVED` row, either
the delayed-ACK timer fires (`a' = true`, discharging `FinAckOwed` via
`finAckOwed_of_owed`) or it stays (`a' = row.ack_owed` and `at' = row.timers.ack`,
preserving `FinAckOwed` via `finAckOwed_of_same`), so `rowRecords_of_append_finAckOwed`
carries `RowRecords` unconditionally. -/
theorem rowRecords_synRecv_calm_tick {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (old : RowRecords lwE row inc)
    (hsr : row.state = .SynReceived)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hack_s : if rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = rowI.ack_owed ∧ at' = rowI.timers.ack)
    (hrow1 : row1 = { rowI with
      incarnation.ack_owed := a',
      incarnation.timers := { rowI.timers with ack := at', persist := pt', wake := wt' } })
    (hpt : pt' = seq.FAR ∨ pt' = rowI.timers.persist) :
    RowRecords lwE row1 inc := by
  -- SYN-RECEIVED runs no persist timer (`RowReads.syn_timers_quiet`): the tail keeps it FAR
  have hptR : pt' = row.timers.persist := by
    have hper0 := (old.2.1.syn_timers_quiet (Or.inr hsr)).2.1
    rcases hpt with h | h
    · rw [h, hper0]
    · rw [h]
      rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
      · rfl
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hstI : rowI.state = row.state := (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).state
  have hst1 : row1.state = .SynReceived := by
    have : row1.state = rowI.state := by rw [hrow1]
    exact this.trans (hstI.trans hsr)
  have hnss : row1.state ≠ .SynSent := by rw [hst1]; exact conn.State.noConfusion
  have hackI_owed : rowI.ack_owed = row.ack_owed := by
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hackI_timer : rowI.timers.ack = row.timers.ack := by
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hfinAck : TcpLayerTopRowReads.FinAckOwed row → TcpLayerTopRowReads.FinAckOwed row1 := by
    by_cases hdue_ack : rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
    · rw [ite_eq_left hdue_ack] at hack_s
      exact fun _ => TcpLayerTopRowReads.finAckOwed_of_owed (by rw [hrow1, hack_s.1])
    · rw [ite_eq_right hdue_ack] at hack_s
      have hrecvFin : row1.recv.fin = row.recv.fin := by
        rw [hrow1]
        rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
        · rfl
        · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
      exact fun hfo => TcpLayerTopRowReads.finAckOwed_of_same hfo (hst1.trans hsr.symm) hrecvFin
        (by rw [hrow1, hack_s.2, hackI_timer])
        (fun ho => by rw [hrow1, hack_s.1, hackI_owed]; exact ho)
  have hackm : row.ack_owed = true → row1.ack_owed = true :=
    TcpLayerTopRowReads.tickAck_mono hackI_owed hack_s (by rw [hrow1])
  have hsynack : TcpLayerTopRowReads.SynAckAckOwed row inc →
      TcpLayerTopRowReads.SynAckAckOwed row1 inc := fun o =>
    TcpLayerTopRowReads.synAckAck_of_step o (hst1.trans hsr.symm) id
      (by
        rw [hrow1]
        rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
        · rfl
        · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl)
      (by
        rw [hrow1]
        rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
        · rfl
        · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl)
      hackm
      (by
        rw [hrow1]
        rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
        · rfl
        · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl)
  -- SYN-RECEIVED runs no delayed ACK timer either, so the tick's ACK arm is not due
  have hq := old.2.1.syn_timers_quiet (Or.inr hsr)
  have hatR : at' = row.timers.ack := by
    have hnot : ¬ (rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val) := by
      rw [hackI_timer, hq.1]; exact fun h => Nat.lt_irrefl _ h.2
    have h2 := hack_s
    rw [ite_eq_right hnot] at h2
    rw [h2.2, hackI_timer]
  have hprobesI : rowI.probes_unanswered = row.probes_unanswered := by
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hsynT : TcpLayerTopRowReads.SynTimersQuiet row1 := fun _ => by
    rw [hrow1]
    exact ⟨hatR.trans hq.1, hptR.trans hq.2.1, hprobesI.trans hq.2.2⟩
  subst hrow1
  rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
  all_goals try rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩
  all_goals apply rowRecords_of_append_finAckOwed (es := []) (synTimers := fun _ => hsynT) old
  all_goals first
    | exact fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)
    | exact fun u => u.of_same id rfl rfl rfl rfl rfl
    | rfl
    | exact SendColdKept.of_eq rfl
    | exact hle_now
    | exact fun st => absurd st hnss
    | exact hfinAck
    | exact hsynack
    | exact fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl hle_now
    | exact id
    | simp

/-- `LastRecords` across the calm-tick branch of `Conn::tick` on a `SYN-RECEIVED` row
(preserving `SavedEst` via `ReopenKept.of_same`). -/
theorem lastRecords_synRecv_calm_tick {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI row1 : conn.Conn Bf Rn} {L : List (Inc Msg)}
    {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (old : LastRecords lwE row L)
    (hsr : row.state = .SynReceived)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hack_s : if rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = rowI.ack_owed ∧ at' = rowI.timers.ack)
    (hrow1 : row1 = { rowI with
      incarnation.ack_owed := a',
      incarnation.timers := { rowI.timers with ack := at', persist := pt', wake := wt' } })
    (hpt : pt' = seq.FAR ∨ pt' = rowI.timers.persist) :
    LastRecords lwE row1 L := by
  have hst : row1.state = row.state := by
    rw [hrow1]; exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).state
  have hreop : row1.reopen = row.reopen := by
    rw [hrow1]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have nowLe : row.now.val ≤ row1.now.val := by
    rw [hrow1]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · exact hle_now
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact hle_now
  exact old.of_kept (ReopenKept.of_same hst hreop (now := nowLe))
    (fun _ _ r => rowRecords_synRecv_calm_tick r hsr hle_now hk hack_s hrow1 hpt)

#print axioms rowRecords_synRecv_calm_tick

#print axioms lastRecords_synRecv_calm_tick

end TcpLayerTopHandshakeSynRecvDuePlus
