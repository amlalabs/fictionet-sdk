import TcpLayer.Lemmas.Data.EcnRefused
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Lists.RecvOctetsHeldSubsetQueued
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Timers.Send.Rfc

/-! # What a reset changes in the protocol log, read by each observer

A `.sent x` whose segment is an `<RST>` (ACK set or not) with no SYN, FIN or data and no
ECT (`QuietRst x`) leaves every protocol-log observer a connection row is read
against as it was: `SND` (`sndState`), our SYNs and FIN, the receive state
(when the reset holds every queued position: `rstHeld`), the closing states,
the ECN, keep-alive, ACK-allowance and timestamp state (but the time of the
last segment), and the received stream.

`replyRstTx` with `rstHeld` (`TcpLayerTopHandshakeSynRecvRstRfc`) is such a
reset (`quietRst_replyRst`, `receiveState_snoc_rstHeld`).
-/

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeSynRecvRstRfc
open TcpLayerTopTimersSendRfc (rxs_snoc_sent txs_snoc_sent peerSyn_snoc_sent peerSyns_snoc_sent
  ourSyns_snoc_sent sndState_snoc_sent receiveState_snoc_sent ourFinSeq_snoc_sent tsState_snoc_sent
  eceOn_snoc_sent ectEver_snoc_sent cwrPending_snoc_sent sentAcks_snoc_sent ackAllowance_snoc_sent)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvRstObs

/-- A sent `<RST>` (with or without ACK) with no SYN, FIN, data or ECT mark.
Every observer below reads an ACK only on a segment without RST. -/
structure QuietRst (x : Tx) : Prop where
  rst : x.seg.header.flags.rst = true
  syn : x.seg.header.flags.syn = false
  fin : x.seg.header.flags.fin = false
  data : x.seg.data = []
  ect : x.ect = false

theorem quietRst_replyRst (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32)
    (held : UInt32 → Bool) (tsval : UInt32 := 0) :
    QuietRst (replyRstTx net sIn t stamp held (tsval := tsval)) := by
  obtain ⟨hrst, hsyn, -, hfin, -, -, -, -⟩ := replyRstTx_flags net sIn t stamp held (tsval := tsval)
  exact ⟨hrst, hsyn, hfin, (replyRstTx_fields net sIn t stamp held (tsval := tsval)).2.2.2.2.2.2.2.2, rfl⟩

theorem quietRst_rstTx (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32)
    (held : UInt32 → Bool) (tsval : UInt32 := 0) : QuietRst (rstTx net sIn t stamp held (tsval := tsval)) := by
  obtain ⟨hrst, hsyn, -, hfin, -, -, -, -⟩ := rstTx_flags net sIn t stamp held (tsval := tsval)
  exact ⟨hrst, hsyn, hfin, (rstTx_fields net sIn t stamp held (tsval := tsval)).2.2.2.2.2, rfl⟩

/-- The positions a reset declares held: the queued ones but the FIN's
(`SendRules`: a held position is queued and not the FIN). -/
def rstHeld (a : Agreed) (p : List Event) : UInt32 → Bool := fun y =>
  match receiveState a p with
  | some q => decide (y ∈ q.queued) && (q.fin != some y)
  | none => false

theorem rstHeld_ok (a : Agreed) (p : List Event) :
    ∀ y, rstHeld a p y = true → ∃ q, receiveState a p = some q ∧ y ∈ q.queued ∧ q.fin ≠ some y := by
  intro y hy
  unfold rstHeld at hy
  cases hrs : receiveState a p with
  | none => rw [hrs] at hy; cases hy
  | some q =>
    rw [hrs] at hy
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hy
    exact ⟨q, rfl, hy.1, hy.2⟩

section quiet

variable (a : Agreed) (p : List Event) (x : Tx) (hq : QuietRst x)
include hq

theorem streamSend_quiet (q : List Event) : streamSend a q x.seg = false := by
  simp [streamSend, hq.rst]

theorem keepAliveForm_quiet (st : SndState) : keepAliveForm st x.seg = false := by
  simp [keepAliveForm, hq.rst]

theorem bareAck_quiet (q : List Event) : bareAck a q x.seg = false := by
  simp [bareAck, hq.rst]

theorem isProbe_quiet (q : List Event) : isProbe a q x.seg = false := by
  simp [isProbe, hq.data]

theorem segLen_quiet : x.seg.segLen = 0 := by
  simp [Segment.segLen, hq.data, hq.syn, hq.fin]

theorem sndState_snoc_quiet : sndState a (p ++ [.sent x]) = sndState a p := by
  rw [sndState_snoc_sent]; simp [sndStep, hq.rst]

theorem ourSyns_snoc_quiet : ourSyns (p ++ [.sent x]) = ourSyns p := by
  rw [ourSyns_snoc_sent]; simp [Segment.isSyn, hq.syn]

theorem ourFinSeq_snoc_quiet : ourFinSeq (p ++ [.sent x]) = ourFinSeq p := by
  rw [ourFinSeq_snoc_sent]; simp [hq.fin]

theorem established_snoc_quiet : established a (p ++ [.sent x]) = established a p := by
  unfold established
  rw [peerSyn_snoc_sent, sndState_snoc_quiet a p x hq]

theorem phase_snoc_quiet : phase a (p ++ [.sent x]) = phase a p := by
  unfold phase
  rw [established_snoc_quiet a p x hq, peerSyn_snoc_sent, ourFinSeq_snoc_quiet p x hq,
    ourSyns_snoc_quiet p x hq]

omit hq in
theorem passiveOpen_snoc_quiet (_hq : QuietRst x) :
    passiveOpen (p ++ [.sent x]) = passiveOpen p := by
  unfold passiveOpen
  rw [peerSyn_snoc_sent]

omit hq in
theorem receiveState_snoc_quiet
    (hheld : ∀ q, receiveState a p = some q → ∀ y ∈ q.queued, x.loc.held y = true ∨ q.fin = some y) :
    receiveState a (p ++ [.sent x]) = receiveState a p := by
  rw [receiveState_snoc_sent]
  cases hrs : receiveState a p with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.some.injEq]
    have hfilt : q.queued.filter (fun y => x.loc.held y || q.fin == some y) = q.queued := by
      apply List.filter_eq_self.mpr
      intro y hy
      rcases hheld q hrs y hy with h | h
      · simp [h]
      · simp [h]
    rw [hfilt]

omit hq in
theorem peerFinSeq_snoc_quiet (hrs : receiveState a (p ++ [.sent x]) = receiveState a p) :
    peerFinSeq a (p ++ [.sent x]) = peerFinSeq a p := by
  unfold peerFinSeq; rw [hrs]

theorem activeClose_snoc_quiet : activeClose a (p ++ [.sent x]) = activeClose a p := by
  unfold activeClose
  rw [withPrefix_snoc, List.find?_append]
  cases (withPrefix p).find? (fun pe => match pe.2 with
      | .closeRequested _ => true
      | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst
      | _ => false) with
  | some pe => rfl
  | none => simp [hq.fin]

theorem ourFinAcked_snoc_quiet : ourFinAcked a (p ++ [.sent x]) = ourFinAcked a p := by
  unfold ourFinAcked; rw [ourFinSeq_snoc_quiet p x hq, sndState_snoc_quiet a p x hq]

theorem state_flags_snoc_quiet (hrs : receiveState a (p ++ [.sent x]) = receiveState a p) :
    timeWait a (p ++ [.sent x]) = timeWait a p ∧
    closing a (p ++ [.sent x]) = closing a p ∧
    lastAck a (p ++ [.sent x]) = lastAck a p ∧
    ourFinAcked a (p ++ [.sent x]) = ourFinAcked a p := by
  have h1 := activeClose_snoc_quiet a p x hq
  have h2 := ourFinAcked_snoc_quiet a p x hq
  have h3 := peerFinSeq_snoc_quiet a p x hrs
  have h4 := ourFinSeq_snoc_quiet p x hq
  refine ⟨?_, ?_, ?_, h2⟩
  · unfold timeWait; rw [h1, h2, h3]
  · unfold closing; rw [h1, h2, h3]
  · unfold lastAck; rw [h1, h3, h4]

theorem crossingSyns_snoc_quiet : crossingSyns (p ++ [.sent x]) = crossingSyns p := by
  unfold crossingSyns; rw [ourSyns_snoc_quiet p x hq, rxs_snoc_sent]

theorem crossingAckSeen_snoc_quiet : crossingAckSeen (p ++ [.sent x]) = crossingAckSeen p :=
  TcpProtoSpec.Progress.crossingAckSeen_snoc_sent p x (by simp [Segment.isInitialSyn, hq.syn])

theorem crossingOptionsSettled_snoc_quiet :
    crossingOptionsSettled (p ++ [.sent x]) = crossingOptionsSettled p := by
  unfold crossingOptionsSettled
  rw [crossingAckSeen_snoc_quiet p x hq, ourSyns_snoc_quiet p x hq, peerSyns_snoc_sent]

theorem tsState_snoc_quiet :
    tsState a (p ++ [.sent x]) = (tsState a p).map (fun c => { c with lastSegmentMs := x.t }) := by
  rw [tsState_snoc_sent]
  cases tsState a p with
  | none => rfl
  | some c => simp [tsAfterSend, hq.rst]

theorem ecn_observers_snoc_quiet :
    ectEver (p ++ [.sent x]) = ectEver p ∧
    ecnMayMark (p ++ [.sent x]) = ecnMayMark p ∧
    ecnRequired (p ++ [.sent x]) = ecnRequired p ∧
    cwrPending a (p ++ [.sent x]) = cwrPending a p ∧
    eceOn (p ++ [.sent x]) = eceOn p := by
  have hse : x.seg.isEcnSetup = false := by
    simp [Segment.isEcnSetup, Segment.isEcnSetupSyn, Segment.isEcnSetupSynAck, Segment.isInitialSyn,
      Segment.isSynAck, hq.syn]
  have hsn : x.seg.isNonEcnSetup = false := by simp [Segment.isNonEcnSetup, Segment.isSyn, hq.syn]
  refine ⟨?_, ?_, ?_, ?_, eceOn_snoc_sent p x⟩
  · rw [ectEver_snoc_sent]; simp [hq.ect]
  · unfold ecnMayMark
    rw [TcpLayerEcnRefused.ecnRefused_snoc (peerSyns_snoc_sent p x) rfl, txs_snoc_sent, peerSyns_snoc_sent]
    simp [hse, hsn]
  · unfold ecnRequired
    rw [TcpLayerEcnRefused.ecnRefused_snoc (peerSyns_snoc_sent p x) rfl, txs_snoc_sent]
    simp [hse]
  · rw [cwrPending_snoc_sent]; simp [newData, hq.rst]

theorem sentAcks_snoc_quiet : sentAcks a (p ++ [.sent x]) = sentAcks a p := by
  rw [sentAcks_snoc_sent]; simp [hq.rst]

theorem ackAllowance_snoc_quiet : ackAllowance a (p ++ [.sent x]) = ackAllowance a p := by
  rw [ackAllowance_snoc_sent]; simp [bareAck_quiet a x hq, hq.rst]

theorem sentOctets_snoc_quiet : sentOctets a (p ++ [.sent x]) = sentOctets a p := by
  unfold sentOctets
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [hq.rst]

theorem sentBefore_snoc_quiet (y : UInt32) : sentBefore a (p ++ [.sent x]) y = sentBefore a p y := by
  unfold sentBefore; rw [sentOctets_snoc_quiet a p x hq]

theorem bytesSent_snoc_quiet (t0 : Nat) : bytesSent (p ++ [.sent x]) t0 = bytesSent p t0 := by
  unfold bytesSent
  rw [txs_snoc_sent, List.filter_append, List.map_append, List.sum_append]
  by_cases hle : x.t ≤ t0 <;> simp [hle, hq.data]

theorem keepAlive_observers_snoc_quiet {M : Type} (tr : List (Entry M)) (m : SendMore) :
    keepAlivesUnanswered a (tr ++ [.sent x m]) = keepAlivesUnanswered a tr ∧
    lastKeepAliveTime a (tr ++ [.sent x m]) = lastKeepAliveTime a tr := by
  constructor
  · unfold keepAlivesUnanswered
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [keepAliveForm_quiet x hq]
  · unfold lastKeepAliveTime
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [keepAliveForm_quiet x hq]

theorem ackedStreamOffset_snoc_quiet : ackedStreamOffset a (p ++ [.sent x]) = ackedStreamOffset a p := by
  unfold ackedStreamOffset
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [sndStep, hq.rst, TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]

omit hq in
theorem rcvdData_snoc_quiet : rcvdData a (p ++ [.sent x]) = rcvdData a p := by
  unfold rcvdData
  rw [withPrefix_snoc, List.map_append, List.sum_append]
  simp

omit hq in
theorem rcvUpOffset_snoc_quiet : rcvUpOffset a (p ++ [.sent x]) = rcvUpOffset a p := by
  unfold rcvUpOffset
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

omit hq in
theorem acceptedBytes_snoc_quiet : acceptedBytes a (p ++ [.sent x]) = acceptedBytes a p := by
  unfold acceptedBytes
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

omit hq in
theorem recvOctets_snoc_quiet (hrs : receiveState a (p ++ [.sent x]) = receiveState a p) :
    recvOctets a (p ++ [.sent x]) = recvOctets a p := by
  unfold recvOctets
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  show recvOctetStep a (recvOctets a p) (p, .sent x) = recvOctets a p
  unfold recvOctetStep
  dsimp only
  rw [hrs]
  cases hc : receiveState a p with
  | none => rfl
  | some c =>
    dsimp only
    have hsub := TcpLayerTopDataArriveRfcCore.recvOctets_held_subset_queued a p c hc
    have hf : (recvOctets a p).held.filter (fun h => c.queued.contains h.1) = (recvOctets a p).held :=
      List.filter_eq_self.mpr hsub
    rw [hf]

omit hq in
theorem peerOctets_snoc_quiet (hrs : receiveState a (p ++ [.sent x]) = receiveState a p) :
    peerOctets a (p ++ [.sent x]) = peerOctets a p := by
  unfold peerOctets; rw [recvOctets_snoc_quiet a p x hrs]

end quiet

theorem mem_withPrefix_length {p : List Event} {pe : List Event × Event} (h : pe ∈ withPrefix p) :
    pe.1.length < p.length := by
  induction p using List.reverseRecOn generalizing pe with
  | nil => simp [withPrefix, withPrefixAux] at h
  | append_singleton xs e ih =>
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · have := ih h; simp; omega
    · simp

theorem length_withPrefix (p : List Event) : (withPrefix p).length = p.length := by
  induction p using List.reverseRecOn with
  | nil => simp [withPrefix, withPrefixAux]
  | append_singleton xs e ih => rw [withPrefix_snoc]; simp [ih]

theorem probesAnswered_snoc_quiet (a : Agreed) (p : List Event) (x : Tx) (hq : QuietRst x) :
    probesAnswered a (p ++ [.sent x]) = probesAnswered a p := by
  unfold probesAnswered
  have hpw : adoptedZero a (p ++ [.sent x]) = adoptedZero a p := by
    unfold adoptedZero effectiveWindow; rw [sndState_snoc_quiet a p x hq]
  rw [hpw, withPrefix_snoc, List.filter_append]
  have notProbe : isEffProbe a p x.seg = false := by simp [isEffProbe, hq.data, hq.fin]
  simp only [List.filter_cons, List.filter_nil, notProbe, Bool.false_eq_true,
    ↓reduceIte, List.append_nil]
  congr 1
  cases hl : ((withPrefix p).filter fun pe => match pe.2 with
      | .sent y => isEffProbe a pe.1 y.seg
      | _ => false).getLast? with
  | none => rfl
  | some last =>
    have hmem : last ∈ withPrefix p := by
      have := List.mem_of_getLast? hl
      exact (List.mem_filter.mp this).1
    have hlt := mem_withPrefix_length hmem
    have hle : last.1.length + 1 ≤ (withPrefix p).length := by rw [length_withPrefix]; omega
    dsimp only
    rw [List.drop_append_of_le_length hle, List.any_append, List.any_append]
    simp [opensWindow]

end TcpLayerTopHandshakeSynRecvRstObs
