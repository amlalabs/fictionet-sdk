import TcpProtoSpec.SendStream
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.AuxRfc.EndpointTraceUntimedAndNoPendingSnocFirstDeferred
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRow
open TcpLayerTopTimersTickRto
open TcpLayerTopTimersTickRfc
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux validTraceUntimed_snoc_cwndReduced)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRtoRfc

variable {Message : Type}

/-- The selected first handoff writes the armed row and records its retry
origin in the endpoint history. The ordinary lower callback accompanies it. -/
theorem deferred_chosen_first_trace {cookie : Bool}{M B E Rw Ow Secret : Type}
    (mem : memory.Memory M B E Rw Ow)
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M B E Rw Ow) (now : U64) (at_ : Usize) (row armed : conn.Conn B E) (n : Usize)
    (selected : s.prepared = Prepared.Row at_)
    (rowCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (inRange : at_.val < n.val)
    (oldRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (ready : TcpLayerTopTimersChosen.canArmDeferredFirst row s.built.plan = true)
    (arm : output.Conn.arm_deferred_first mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built.plan
      (TcpLayerStepClock.effNow s now) = ok armed)
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Msg)) (reopened : Bool)
    (valid : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (done : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (times : ∀ entry ∈ tr, entry.time ≤ (TcpLayerStepClock.effNow s now).val)
    (noFlight : earliestOutstanding a (proj tr) = none)
    (noDeferred : deferredRtoOrigin a tr = none) :
    let tick := TcpLayerStepClock.effNow s now
    let position := UInt32.ofNat s.built.plan.seq.val
    let syn := decide (row.incarnation.send.una = row.incarnation.send.iss)
    let history := tr ++ [.lowerDeferred tick.val position syn]
    let event := TcpLayerTopTimersChosen.firstDeferredEvent at_ row s.built.plan tick
    ∃ next marked, Tcp.deferred_chosen mem s now = ok next ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row next.rows at_ = ok (some marked) ∧
      toHostLog ([.deferred tick.val (slotRecordId at_ row), event] : List (CallsEv Msg)) =
        [.conn (slotRecordId at_ row)
          ⟨some (endsToPair row.ends), none, .entry (.lowerDeferred tick.val position syn)⟩] ∧
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a history reopened (cookie := cookie) ∧
      NoPendingEndpointObligations cfg a history reopened (cookie := cookie) ∧
      earliestRtoPosition a history = some (UInt32.ofNat marked.incarnation.send.una.val) ∧
      ordinaryRtoStallSince a history position = some marked.incarnation.retrans.retry_since.val ∧
      marked.incarnation.retrans.retransmissions.val =
        min (retransmissionTimeouts a history position) U8.max := by
  let tick := TcpLayerStepClock.effNow s now
  have sameSend := (TcpLayerTopTimersChosen.arm_deferred_first_send_frame
    _ _ _ _ row armed s.built.plan tick arm).1
  obtain ⟨rows, turn, run, _, _, reads⟩ := TcpLayerTopTimersChosen.deferred_chosen_row
    mem laws s now at_ row armed n selected rowCount inRange oldRow arm
  obtain ⟨position, clock, count, _⟩ := arm_deferred_first_trace_count
    _ _ _ _ row armed s.built.plan tick a tr ready arm noFlight noDeferred
  rw [sameSend] at position
  have onlySyn : decide (armed.incarnation.send.una = armed.incarnation.send.iss) =
      decide (row.incarnation.send.una = row.incarnation.send.iss) := by rw [sameSend]
  simp only [onlySyn] at position clock count
  obtain ⟨trace, pending⟩ :=
    TcpLayerTopTimersAuxRfc.endpointTraceUntimed_and_noPending_snoc_firstDeferred
      cfgOf secret net tolPpm cfg a tr reopened tick.val _ _ valid done times noFlight noDeferred
  refine ⟨_, TcpLayerTopTimersChosen.deferRow armed, run, ?_, ?_, trace, pending,
    ?_, clock, count⟩
  · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows at_ = _
    simpa using reads at_
  · exact (TcpLayerTopTimersChosen.first_deferred_event_readback at_ row s.built.plan tick).1
  · simpa only [TcpLayerTopTimersChosen.deferRow, sameSend] using position

#print axioms deferred_chosen_first_trace

/-- The first SYN may already be on the wire when its native R2 timer closes
the active open. The ordinary retry age still begins at the first handoff. -/
theorem active_syn_handoff_r2_close {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) (now : U64)
    (opening : row.incarnation.state = .SynSent)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (nativeLimit : row.incarnation.retrans.r2_syn_ms.val = 180000)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (oldest : earliestOutstanding a (proj tr) =
      some (UInt32.ofNat row.incarnation.send.una.val))
    (origin : deferredRtoOrigin a tr =
      some ⟨row.incarnation.retrans.retry_since.val,
        UInt32.ofNat row.incarnation.send.una.val, true, none⟩)
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (count : row.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.incarnation.send.una.val)) U8.max)
    (hit : 4 ≤ (rtoExpiryCount row).val ∧
      row.incarnation.retrans.retry_since.val + 180000 ≤ now.val)
    (r1 : cfg.r1Syn = .timeouts 3) (r2 : cfg.r2Syn = some (.elapsed 180000))
    (userTimer : userTimeoutExpiredAt a tr now.val = false)
    (noAnswer : probesAnswered a (proj tr) = false)
    (noEce : ∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
      x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
      reducedThisWindow a (tr.take i) = false →
      ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
      (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
        e'.ecnHoldExpiry? = none) →
      (x.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (now.val : Rat))
    (run : output.Conn.retransmit_timeout bR bM eR eM row now = ok after) :
    TimerCloseCond cfg a tr now.val .r2Timeout ∧
      after.incarnation.state = .Closed ∧ after.incarnation.timers = conn.Timers.NONE ∧
      after.incarnation.retrans.retransmissions = rtoExpiryCount row ∧
      after.incarnation.retrans.r1_advised = true ∧
      after.incarnation.retrans.negative_advice_owed = true ∧
      after.reports.close = .Aborted ∧ after.reports.pending = true ∧
      after.reports.r1 = (row.reports.r1 || (!row.incarnation.retrans.r1_advised &&
        (match row.settings.reports with | .On => true | .Off => false))) := by
  let position := UInt32.ofNat row.incarnation.send.una.val
  have selected : earliestRtoPosition a tr = some position := by
    simp [earliestRtoPosition, oldest, position]
  obtain ⟨threshold, expired⟩ := deferred_syn_r2_readback row cfg a tr now syn
    unacknowledged origin selected finite count r1 r2
  have reached := expired.trans (decide_eq_true hit)
  have handoff : ordinaryRtoStallSince a (tr ++ [.timerExpired now.val]) position =
      some row.incarnation.retrans.retry_since.val := by
    simp [ordinaryRtoStallSince, deferredRtoOrigin_snoc_timer, origin, position]
  refine ⟨⟨userTimer, ⟨position, .timeoutsAndElapsed 4 180000, noAnswer, selected, threshold,
    reached, ?_⟩, noEce⟩, ?_⟩
  · intro _ first since
    rw [handoff] at since
    obtain rfl := Option.some.inj since
    exact hit.2
  · exact TcpLayerTopTimersTickRto.retransmit_timeout_active_syn_close bR bM eR eM
      row after now opening syn finite nativeLimit hit run

#print axioms active_syn_handoff_r2_close

end TcpLayerTopTimersRtoRfc
