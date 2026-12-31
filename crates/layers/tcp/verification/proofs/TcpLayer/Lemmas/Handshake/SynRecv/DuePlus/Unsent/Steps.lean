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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Row.Reads.KeepAliveSynAcked
import TcpLayer.Lemmas.Row.Reads.ProbeClockAtIss
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.R2.Abort
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeSynRecvDuePlus: the deferred retry of an unsent SYN-RECEIVED row -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame TickRowOut)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape (TickEcnRelease)
open TcpLayerArrive (ok_inj)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

theorem synRecv_unsent_deferred_retry_guard
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynReceived) (maxIss : row.send.max = row.send.iss)
    (wake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (expiry :
      (row.ecn.timer_hold = false ∧
        row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val) ∨
      (row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .Deferred ∧
        DeferredDeadlineDue row eff ∧
        row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val))
    (noTimeout : ¬ ((row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row eff)) :
    TickDeferredDue row eff ∨ (TickHeldDeferred row eff ∧ DeferredDeadlineDue row eff) := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  have unaIss : row.send.una = row.send.iss :=
    (rows.syn_una_iss_sync slot row selected four).1 (Or.inr state)
  have empty : row.send.una = row.send.max := unaIss.trans maxIss.symm
  obtain ⟨_, _, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows selected four
  have clockOff : row.retrans.probe_ms = 0#u64 :=
    TcpLayerTopRowReads.probe_ms_zero_of_una_le_iss matched four (by rw [state]; nofun)
      (Nat.le_of_eq (congrArg UScalar.val unaIss))
  have noFlight : ¬ row.send.una.val < row.send.max.val := by
    rw [empty]
    exact Nat.lt_irrefl _
  have noTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row eff := by
    intro tw
    exact conn.State.noConfusion (state.symm.trans tw.1)
  have noOrphan : TcpEffect.isFinWait2Due row eff ≠ true :=
    TcpEffect.not_fin_wait_2_due_of_state (fun waiting => conn.State.noConfusion (state.symm.trans waiting))
  have noClose : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff :=
    ⟨fun timeout => noTimeout (.inl timeout), fun far => noTimeout (.inr far),
      TcpLayerTopTimersTickRow.not_keepAliveAbortDue_of_slot_not_eligible notBefore selected
        (by simp [TcpEffect.KeepAliveEligible, show row.incarnation.state = .SynReceived from state])⟩
  rcases expiry with ⟨unheld, reached⟩ | ⟨held, marker, actualDue, reached⟩
  · exact .inl
      { time_wait_not_due := noTw, wake_due := ⟨wake.1, wake.2⟩, idle_kept := noClose,
        retransmit_due := reached, no_outstanding := noFlight, timer_unheld := unheld, orphan_not_due := noOrphan }
  · have release : TickEcnRelease row eff :=
      { time_wait_not_due := noTw, wake_due := ⟨wake.1, wake.2⟩, idle_kept := noClose,
        retransmit_due := reached, no_outstanding := noFlight, timer_held := held, orphan_not_due := noOrphan }
    exact .inr ⟨⟨release, marker⟩, actualDue⟩

/-- The selected deferred retry receipts cover both expiry branches of an unsent
SYN-RECEIVED tick and retain the resulting records for the arrival. -/
theorem synRecv_unsent_deferred_retry_tick_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64} {closed : Bool}
    (deferred : TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key cookieKey deviceMtu)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (clock : s.clock = eff) (selected : SlotSome mem s slot row)
    (state : row.state = .SynReceived) (maxIss : row.send.max = row.send.iss)
    (wake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (tick : Tcp.tick_row_for_take mem s slot eff = ok (closed, after))
    (expiry :
      (row.ecn.timer_hold = false ∧
        row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val) ∨
      (row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .Deferred ∧
        DeferredDeadlineDue row eff ∧
        row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val))
    (noTimeout : ¬ ((row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row eff)) :
    TickRowOut mem laws config key cookieKey deviceMtu s l h slot row eff closed after ∧
      ∃ es cs',
        TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ es) h ∧
        HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws after cs' (l ++ es) ∧ DueInv deviceMtu mem laws after cs' (l ++ es) ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val es ∧
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es eff.val eff.val := by
  subst eff
  have receipt : TickRowOut mem laws config key cookieKey deviceMtu s l h slot row s.clock closed after ∧
      TcpLayerTopRowsInvPlusPrepare.TickRowRecordsPlus laws config key cookieKey deviceMtu after cs l h
        slot (slotRecordId slot row) s.clock := by
    rcases synRecv_unsent_deferred_retry_guard rows.1 nb selected state maxIss wake expiry noTimeout with
      unheld | held
    · exact deferred.unheld s after cs l h slot row closed rel reads rows nb due selected unheld tick
    · exact deferred.heldExpiry s after cs l h slot row closed rel reads rows nb due selected held tick
  obtain ⟨out, es, _, kept, atTime, _, cs', reads', rows', nb', due', _, onTime⟩ := receipt
  exact ⟨out, es, cs',
    ⟨kept.kept, kept.clock_inv, kept.host_queue, ⟨cs', reads', rows', nb', due'⟩,
      kept.only_logged, kept.opened⟩, reads', rows', nb', due', atTime, onTime⟩

#print axioms synRecv_unsent_deferred_retry_tick_plus

end TcpLayerTopHandshakeSynRecvDuePlus
