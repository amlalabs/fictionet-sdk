import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SynRecvProcArmTaken
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.ArmTaken.SynRecvGoStepSynDischarge
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Steps
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Keep
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerTopHandshakeSynRecvDue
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

variable {M Bf Rn Rw Ow : Type}

/-- The SYN retry reaches R2 exactly when the selected row already has at least
three retries and its SYN retry origin is at least 180 seconds old. -/
theorem synRecv_r2_hit_iff
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (rows : RowsInv mem laws config key s cs l)
    (selected : SlotSome mem s slot row) (state : row.state = .SynReceived) :
    RtoR2Hit row eff ↔
      3 ≤ row.retrans.retransmissions.val ∧ row.retrans.retry_since.val + 180000 ≤ eff.val := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  have unaIss := (rows.syn_una_iss_sync slot row selected four).1 (.inr state)
  have limit := rows.retrans_limits_wf slot row selected
  have finiteLimit : (180000#u64).val < seq.FAR.val := by
    rw [seq.FAR_val]
    change 180000 < 18446744073709551615
    omega
  have threshold : conn.R1_RETRANSMISSIONS.val = 3 := conn.R1_RETRANSMISSIONS_val
  have nowBound := TcpLayerTopTimersTickRow.u64_val_le_far eff
  have count (finite : row.retrans.retry_since.val < seq.FAR.val) :
      (TcpLayerTopTimersTickRto.rtoExpiryCount row).val =
        min 255 (row.retrans.retransmissions.val + 1) := by
    rw [TcpLayerTopTimersTickRto.rtoExpiryCount_of_eligible row
      (by simpa [unaIss] using finite) (by simp [unaIss])]
    have cap : UScalar.max UScalarTy.U8 = 255 :=
      UScalar.max_UScalarTy_U8_eq.trans U8.max_eq
    have one : (1#u8).val = 1 := rfl
    rw [core.num.U8.saturating_add_val_eq, cap, one]
  unfold RtoR2Hit
  simp only [unaIss, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, limit, threshold, finiteLimit, true_and, ne_self_iff_false, false_and,
    not_false_eq_true, and_true]
  change (row.retrans.retry_since.val < seq.FAR.val ∧
      3 < (TcpLayerTopTimersTickRto.rtoExpiryCount row).val ∧
      180000 ≤ eff.val - row.retrans.retry_since.val) ↔ _
  constructor
  · rintro ⟨finite, retry, elapsed⟩
    rw [count finite] at retry
    omega
  · rintro ⟨retry, elapsed⟩
    have finite : row.retrans.retry_since.val < seq.FAR.val := by omega
    exact ⟨finite, by rw [count finite]; omega, by omega⟩

theorem synRecv_deferred_expiry_of_reached {Bf Rn : Type}
    {row : conn.Conn Bf Rn} {eff : U64}
    (reached : row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (notPacingOnly : ¬ (row.ecn.timer_hold = true ∧
      (row.retrans.first_handoff = .None ∨
        (row.retrans.first_handoff = .Deferred ∧ ¬ DeferredDeadlineDue row eff)))) :
    (row.ecn.timer_hold = false ∧
      row.timers.retransmit.val ≤ eff.val ∧
      row.timers.retransmit.val < seq.FAR.val) ∨
    (row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .Deferred ∧
      DeferredDeadlineDue row eff ∧
      row.timers.retransmit.val ≤ eff.val ∧
      row.timers.retransmit.val < seq.FAR.val) := by
  by_cases hold : row.ecn.timer_hold = true
  · cases marker : row.retrans.first_handoff with
    | None => exact (notPacingOnly ⟨hold, .inl marker⟩).elim
    | Deferred => exact .inr ⟨hold, rfl, Classical.byContradiction (fun future =>
        notPacingOnly ⟨hold, .inr ⟨marker, future⟩⟩), reached⟩
  · exact .inl ⟨Bool.eq_false_iff.mpr hold, reached⟩

theorem synRecv_unsent_user_timeout_far
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rows : RowsInv mem laws config key s cs l) (nb : NotBeforeInv mem laws s cs l)
    (selected : SlotSome mem s slot row) (state : row.state = .SynReceived)
    (empty : row.send.una = row.send.max) : row.user_timeout_at = seq.FAR := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨_, _, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows selected four
  exact (synRecv_unsent_idle_far nb selected matched state empty).1

theorem synRecv_due_outcome_of_deferred_r2
    {mem : memory.Memory M Bf Rn Rw Ow}
    {after : Tcp M Bf Rn Rw Ow} {slot : Usize} {row : conn.Conn Bf Rn}
    {clock : U64} {closed : Bool}
    (installed : TcpLayerTopTimersTickDeferredReceipt.DeferredR2Installed mem after slot row
      clock closed) :
    ∃ current, SlotSome mem after slot current ∧ SynRecvDueTickOutcome row clock closed current ∧
      (current.state = .SynReceived → SynRecvProcArmTakenPlus) := by
  cases installed with
  | closed selected state =>
    exact ⟨_, selected, .closed _ state, fun stay => conn.State.noConfusion (state.symm.trans stay)⟩
  | listen selected state now wake port bound passive ordinary =>
    exact ⟨_, selected, .listen _ state now wake port bound passive ordinary,
      fun stay => conn.State.noConfusion (state.symm.trans stay)⟩
  | timeWait selected state now quietTw retry timeout ends quietWake quietFar =>
    exact ⟨_, selected, .timeWait _ state now quietTw retry timeout ends quietWake quietFar,
      fun stay => conn.State.noConfusion (state.symm.trans stay)⟩

#print axioms synRecv_r2_hit_iff

end TcpLayerTopHandshakeSynRecvDuePlus
