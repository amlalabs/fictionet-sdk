import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.PairMemStateOfTcbsOfFourTuple
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Tcp.SendOfWith

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs rowMatchesInc_row_step Inc.appendOwn appendOwn_entries
  appendOwn_proto)
open TcpLayerTopFrameHost (SlotStep ChangedPairs active_after active_before slot_after slot_before
  recordId_eq other_id_ne names_after)
open TcpLayerTopFrameHostRows (ChangedRows rowsInv_after)
open TcpLayerTopRowsInvPlus (RowRecords RecordsInv TcpTopInvPlus recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val)
open TcpLayerTopTimersBurst (unsentAfterSent planOccupies refusedRow refusalPhase unsentAfterSent_persist unsentAfterSent_finite_persist
  unsentAfterSent_persistWake unsentAfterSent_timersWake)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore
  emitSentTag emitCallsEvs prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec
  changedPairs_of_fourTuple)
open TcpLayerTopTimersRowEmitInputs (emitAuxNil emitBaseKeptObs rowPathCong_after_emit
  rowSackCong_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowUnsentCond

/-! # Refused-row frames for `Layer.unsent` (`TcpLayerTopTimersRowUnsentCond`)

1. **Refusal row and call-log frames**:
   * Refusal restores the timer resend frontier and sets NEXT to MAX in
     timeout recovery. The sent event removes the owed SYN,ACK from the
     carried reply list, and the refusal keeps the send cursor bounds.
   * The proof transfers row, deadline, and record invariants to the
     refused writeback. Its call log has the sent entry, with an unsent
     segment event at the layer boundary.

2. **Inputs for the selected unsent step**:
   * Extracts `SendOk` and `UnsentSentCond.valid_extra` from the valid sent
     trace, and reads the ACK deadlines from `Recoverable`.
-/

section UnsentEmitEquiv

/-! ## Unsent segment frame equivalences -/

/-- The row written by TCP's native unsent commit. It clears the wait
marker before committing the send and applies the refusal to that row. -/
abbrev unsentWithWaitCleared {B E : Type} (occ : Bool) (after : conn.Conn B E) : conn.Conn B E :=
  { unsentAfterSent occ after with incarnation.wait_v6 := 0#u128 }

/-- The refusal's cursor and persist updates keep the structural frame. -/
theorem sentCorePreserved_unsentAfterSent {B E : Type} {occ : Bool} {row after : conn.Conn B E}
    (hcore : SentCorePreserved row after) :
    SentCorePreserved row (unsentWithWaitCleared occ after) :=
  hcore.trans { SentCorePreserved.refl after with }

theorem part_same_unsentAfterSent {B E : Type} {occ : Bool} (after : conn.Conn B E)
    (p : Part) (next : p ≠ .sendNext) : p.Same after (unsentWithWaitCleared occ after) := by
  cases p <;> dsimp only [Part.Same] <;>
    repeat (first | exact rfl | exact le_refl _ | exact (next rfl).elim | apply And.intro)

theorem unsentAfterSent_next_bounds {B E : Type} {occ : Bool} (after : conn.Conn B E)
    (bound : after.send.next.val ≤ after.send.max.val) :
    after.send.next.val ≤ (unsentAfterSent occ after).send.next.val ∧
      (unsentAfterSent occ after).send.next.val ≤ after.send.max.val := by
  change after.incarnation.send.next.val ≤ (unsentAfterSent occ after).incarnation.send.next.val ∧
    (unsentAfterSent occ after).incarnation.send.next.val ≤ after.incarnation.send.max.val
  cases recovery : refusalPhase occ after <;>
    simp only [unsentAfterSent, recovery]
  case None => exact ⟨Nat.le_refl _, bound⟩
  case Fast => exact ⟨Nat.le_refl _, bound⟩
  case Timeout => exact ⟨bound, Nat.le_refl _⟩

/-- Before any SYN,ACK has gone, a non-reset send discharges the owed SYN,ACK
at the unique queue head. After one has gone, the acknowledgment sent alone
while its retransmission is held leaves the SYN,ACK owed (`retryAckForm`,
`TcpLayerTopHandshakeSynRecv.owed_after_blocked_retry_ack`). -/
theorem synAck_not_owed_after_non_rst {a : Agreed} {p : List Event} {tx : Tx}
    (old : TcpLayerTopRowSynUnacked.SynAckHeadLog a p)
    (noRst : tx.seg.header.flags.rst = false)
    (first : (ourSyns p).any (·.isSynAck) = false) :
    Reply.synAck ∉ owedReplies a (p ++ [.sent tx]) := by
  intro member
  have prior := TcpLayerTopRowSynUnacked.retained_synAck_has_prior noRst old member
  rw [first] at prior
  cases prior

/-- `toHostLog` of `[CallsEv.unsentSeg ..]` is definitionally identical to
`toHostLog (emitCallsEvs .. emitAuxNil)`. -/
@[simp] theorem toHostLog_unsentSeg_eq_emitCallsEvs (nm : Nat) (pair : Pair Address)
    (t : Nat) (tx : Tx) (more : SendMore) (r : IpRefusal) :
    toHostLog ([CallsEv.unsentSeg nm pair tx more r true] : List (CallsEv Msg)) =
      toHostLog (emitCallsEvs nm pair t tx more emitAuxNil) := rfl

/-- `AckDeferredBelow` ignores a trailing `CallsEv.unsentSeg`. -/
theorem ackDeferredBelow_snoc_unsentSeg_iff {l : List (CallsEv Msg)}
    {nm nm0 : Nat} {pair : Pair Address} {tx : Tx} {more : SendMore}
    {r : IpRefusal} {rx : Rx} :
    AckDeferredBelow (l ++ [CallsEv.unsentSeg nm pair tx more r true]) nm0 rx ↔
      AckDeferredBelow l nm0 rx := by
  constructor
  · rintro ⟨t_def, hmem, h1, h2⟩
    rcases List.mem_append.mp hmem with hl | hr0
    · exact ⟨t_def, hl, h1, h2⟩
    · simp at hr0
  · exact TcpLayerTopRecoverable.ackDeferredBelow_append_right

/-- `AckDeferredBelow` ignores `emitCallsEvs .. emitAuxNil`. -/
theorem ackDeferredBelow_snoc_emitCallsEvs_iff {l : List (CallsEv Msg)}
    {nm nm0 : Nat} {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore} {rx : Rx} :
    AckDeferredBelow (l ++ emitCallsEvs nm pair t tx more emitAuxNil) nm0 rx ↔
      AckDeferredBelow l nm0 rx := by
  constructor
  · rintro ⟨t_def, hmem, h1, h2⟩
    rcases List.mem_append.mp hmem with hl | hr0
    · exact ⟨t_def, hl, h1, h2⟩
    · simp [emitCallsEvs, emitAuxNil, TcpLayerTopTimersRowEmit.emitTags] at hr0
  · exact TcpLayerTopRecoverable.ackDeferredBelow_append_right

end UnsentEmitEquiv

section UnsentCondAndTimerRowUnsent

/-! ## Section 3: `ValidTraceUntimed` Readback, `UnsentSentCond` Producer, and `timer_row_unsent` -/

/-- Extract `rq.tos = tos` and `rq.hop_limit = hop` from `send_of_with`. -/
theorem send_of_with_tos_hop {net : fictionet_proto_tcp.segment.Network}
    {len : Usize} {tos : U8} {hop : Option U8}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit}
    (h : send_of_with net len tos hop = ok rq) :
    rq.tos = tos ∧ rq.hop_limit = hop := by
  simp only [TcpEffect.send_of_with_eq] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  exact ⟨rfl, rfl⟩

/-- Extract `SendOk` and all 7 conjuncts of `UnsentSentCond.valid_extra` directly from
`ValidTraceUntimed` on `p ++ [.sent tx]`. -/
theorem sendOk_and_validExtra_of_validTraceUntimed
    {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {a : Agreed} {p : List Event} {tx : Tx}
    (hvu : ValidTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 a (p ++ [.sent tx])) :
    SendOk net (tcpLocalConfigOf rb deviceMtu key) a p tx ∧
    ((∀ cap, (tcpLocalConfigOf rb deviceMtu key).maxSndWndCap = some cap →
        (sndState a (p ++ [.sent tx])).maxWnd ≤ cap ∧ cap ≤ 65535 * 2 ^ maxShift) ∧
     (a.tsOk = true → (txs (p ++ [.sent tx])).any
        (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
        TsClockOk (tcpLocalConfigOf rb deviceMtu key).clock 0 (bytesSent (p ++ [.sent tx])) mslMs) ∧
     (!(ourSyns (p ++ [.sent tx])).isEmpty = true →
        IsnClockOk (tcpLocalConfigOf rb deviceMtu key).isnClock 0 ∧
          IsnKeyedOk (tcpLocalConfigOf rb deviceMtu)) ∧
     (bareAck a p tx.seg = true → windowUpdate a p tx.seg = false →
        0 < (ackAllowance a p).1) ∧
     AgreedOk net.version (tcpLocalConfigOf rb deviceMtu key).rcvShiftWanted (p ++ [.sent tx]) a ∧
     ¬ (lastAck a p = true ∧ ourFinAcked a p = true) ∧
     ¬ (timeWait a p = true ∧ twAnchor a p + 2 * mslMs ≤ tx.t)) := by
  rcases hvu with ⟨_, _, _, hCap, _, _, _, hTs, hIsn, hAckCnt, hEvs⟩
  have hmem : (p, Event.sent tx) ∈ withPrefix (p ++ [.sent tx]) := by
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc]
    simp
  have hack_allow := hAckCnt.2 (p, .sent tx) hmem
  have hev := hEvs (p, .sent tx) hmem
  obtain ⟨hag, _, _, _, hla, htw, hsend⟩ := hev
  refine ⟨hsend, hCap, hTs, hIsn, hack_allow, hag, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨_, hc⟩ := hla h1 h2
    cases hc
  · rintro ⟨h1, h2⟩
    obtain ⟨_, hc⟩ := htw h1 h2
    cases hc

end UnsentCondAndTimerRowUnsent

#print axioms sentCorePreserved_unsentAfterSent
#print axioms toHostLog_unsentSeg_eq_emitCallsEvs
#print axioms ackDeferredBelow_snoc_unsentSeg_iff
#print axioms ackDeferredBelow_snoc_emitCallsEvs_iff
#print axioms send_of_with_tos_hop
#print axioms sendOk_and_validExtra_of_validTraceUntimed
end TcpLayerTopTimersRowUnsentCond
