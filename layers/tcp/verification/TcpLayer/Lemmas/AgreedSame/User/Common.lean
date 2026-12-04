import TcpProtoSpec.Endpoint
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common

/-! # Values of the log the user-call, data and report rules read, under `Same`

For the values of `rfc/tcp` that the user-call, data and report rules read,
this module proves that they are the same under `a` and `a'` on a log `a` and
`a'` read the same (`TcpLayerTopAgreedSameBase.Same`). Each proof unfolds the
`rfc/tcp` definition and rewrites its callees.

* Prefix facts: `Same` holds of every prefix in `withPrefix`, `prefixes` and
  `take` of the entry log.
* Event-log values: `sndStep`, `established`, `phase`, `synced`,
  `peerFinSeq`, `sentAcks`, `peerAckWindow`, `sentOctets`, `sentBefore`,
  `sendCount`, `streamSend`, `retransmits`, `earliestOutstanding`,
  `flightSize`, `newOctets`, `ackedStreamOffset`, `segStreamOffset`,
  `bareAck`, `announcedWindow`, `windowUpdate`, `ackAllowance`, `rcvdData`,
  `rxUrgentOffset`, `rcvUpOffset`, `demandedReply`, `owedReplies`,
  `IcmpError.seqInFlight`, `receivePositions`, `recvOctets`, `peerOctets`,
  `acceptedBytes`.
* Entry-log values: `sentNew`, `queued`, `connectionLive`.
-/

open TcpProtoSpec TcpLayerTopAgreedSameBase

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAgreedSameUserCommon

variable {Message : Type}

variable {a a' : Agreed}

/-! ## Prefixes -/

export TcpLayerTopHandshakeSynSentAgreedUserCommon (foldl_congr_mem withPrefixAux_split
  withPrefix_split prefixesAux_split prefixes_split' proj_append take_succ_of_getElem?
  proj_take_succ_received)

/-- Every entry of `withPrefix p` has a prefix `a` and `a'` read the same, with and
without its event. -/
theorem same_mem_withPrefix {a a' : Agreed} {p q : List Event} {e : Event} (h : Same a a' p)
    (hm : (q, e) ∈ withPrefix p) : Same a a' q ∧ Same a a' (q ++ [e]) := by
  obtain ⟨rest, rfl⟩ := withPrefix_split hm
  have h2 : Same a a' (q ++ [e]) := same_append_left (q := rest) (by simpa using h)
  exact ⟨same_append_left h2, h2⟩

theorem same_proj_append_left {a a' : Agreed} {xs ys : List (Entry Message)}
    (h : Same a a' (proj (xs ++ ys))) : Same a a' (proj xs) := by
  rw [proj_append] at h; exact same_append_left h

/-- Every entry of `prefixes tr` has a prefix `a` and `a'` read the same, with and
without its entry. -/
theorem same_mem_prefixes {a a' : Agreed} {tr q : List (Entry Message)} {e : Entry Message}
    (h : Same a a' (proj tr)) (hm : (q, e) ∈ prefixes tr) :
    Same a a' (proj q) ∧ Same a a' (proj (q ++ [e])) := by
  obtain ⟨rest, rfl⟩ := prefixes_split' hm
  have h2 : Same a a' (proj (q ++ [e])) := same_proj_append_left (ys := rest) (by simpa using h)
  exact ⟨same_proj_append_left h2, h2⟩

theorem same_take {a a' : Agreed} {tr : List (Entry Message)} (h : Same a a' (proj tr)) (i : Nat) :
    Same a a' (proj (tr.take i)) :=
  same_proj_append_left (ys := tr.drop i) (by rw [List.take_append_drop]; exact h)

/-- The protocol log before a received entry, with that segment. -/
theorem same_take_received {a a' : Agreed} {tr : List (Entry Message)} (h : Same a a' (proj tr))
    {i : Nat} {x : Rx} {m : RecvMore} (hi : tr[i]? = some (.received x m)) :
    Same a a' (proj (tr.take i) ++ [.received x]) := by
  rw [← proj_take_succ_received hi]
  exact same_take h (i + 1)

/-! ## Send state -/

theorem sndStep_same (a a' : Agreed) {q : List Event} {e : Event} (h : Same a a' (q ++ [e]))
    (st : SndState) : sndStep a st (q, e) = sndStep a' st (q, e) :=
  sndStep_base (same_append_left h) st

theorem established_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    established a p = established a' p := by
  unfold established; rw [sndState_agreed_same a a' p h]

theorem phase_same (a a' : Agreed) {p : List Event} (h : Same a a' p) : phase a p = phase a' p := by
  unfold phase; rw [established_same a a' h]

theorem synced_same (a a' : Agreed) {p : List Event} (h : Same a a' p) : synced a p = synced a' p := by
  unfold synced; rw [phase_same a a' h]

theorem peerFinSeq_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    peerFinSeq a p = peerFinSeq a' p := by
  unfold peerFinSeq; rw [receiveState_agreed_same a a' p h]

theorem peerAckWindow_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    peerAckWindow a p = peerAckWindow a' p := by
  unfold peerAckWindow; rw [sndState_agreed_same a a' p h]

theorem adoptedZero_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    adoptedZero a p = adoptedZero a' p := by
  unfold adoptedZero effectiveWindow; rw [sndState_agreed_same a a' p h]

theorem effectiveProbe_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    isEffProbe a p s = isEffProbe a' p s := by
  unfold isEffProbe
  rw [sndState_agreed_same a a' p h, adoptedZero_same a a' h]

theorem sentAcks_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    sentAcks a p = sentAcks a' p := by
  unfold sentAcks
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  have h1 := (same_mem_withPrefix h hm).1
  simp only [rcvShiftNow_same a a' h1]

theorem sentOctets_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    sentOctets a p = sentOctets a' p := by
  unfold sentOctets
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := same_mem_withPrefix h hm
  simp only [sndState_agreed_same a a' q h1, sndState_agreed_same a a' (q ++ [e]) h2,
    peerAckWindow_same a a' h1]

theorem sentBefore_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (y : UInt32) :
    sentBefore a p y = sentBefore a' p y := by
  unfold sentBefore; rw [sentOctets_same a a' h]

theorem sendCount_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (y : UInt32) :
    sendCount a p y = sendCount a' p y := by
  unfold sendCount; rw [sentOctets_same a a' h]

theorem streamSend_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    streamSend a p s = streamSend a' p s := by
  unfold streamSend; rw [sndState_agreed_same a a' p h]

theorem retransmits_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) (y : UInt32) :
    retransmits a p s y = retransmits a' p s y := by
  unfold retransmits; rw [streamSend_same a a' h, sndState_agreed_same a a' p h]

theorem earliestOutstanding_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    earliestOutstanding a p = earliestOutstanding a' p := by
  unfold earliestOutstanding; rw [sndState_agreed_same a a' p h]

theorem flightSize_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    flightSize a p = flightSize a' p := by
  unfold flightSize; rw [sndState_agreed_same a a' p h]

theorem newOctets_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    newOctets a p s = newOctets a' p s := by
  unfold newOctets; simp only [streamSend_same a a' h, sentBefore_same a a' h]

theorem ackedStreamOffset_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    ackedStreamOffset a p = ackedStreamOffset a' p := by
  unfold ackedStreamOffset
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := same_mem_withPrefix h hm
  simp only [sndState_agreed_same a a' q h1, sndStep_same a a' h2]

theorem segStreamOffset_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (seq : UInt32) :
    segStreamOffset a p seq = segStreamOffset a' p seq := by
  unfold segStreamOffset
  simp only [sndState_agreed_same a a' p h, ackedStreamOffset_same a a' h]

theorem bareAck_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    bareAck a p s = bareAck a' p s := by
  unfold bareAck; rw [sndState_agreed_same a a' p h]

theorem announcedWindow_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    announcedWindow a p s = announcedWindow a' p s := by
  unfold announcedWindow; rw [rcvShiftNow_same a a' h]

theorem windowUpdate_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    windowUpdate a p s = windowUpdate a' p s := by
  unfold windowUpdate
  simp only [announcedWindow_same a a' h, sentAcks_same a a' h]

theorem ackAllowance_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    ackAllowance a p = ackAllowance a' p := by
  unfold ackAllowance
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  have h1 := (same_mem_withPrefix h hm).1
  simp only [bareAck_same a a' h1, sndState_agreed_same a a' q h1]

/-! ## Receive side -/

theorem rcvdData_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    rcvdData a p = rcvdData a' p := by
  unfold rcvdData
  congr 1
  refine List.map_congr_left (fun pe hm => ?_)
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := same_mem_withPrefix h hm
  simp only [receiveState_agreed_same a a' q h1,
    receiveState_agreed_same a a' (q ++ [e]) h2]

theorem rxUrgentOffset_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (r : Rx) :
    rxUrgentOffset a p r = rxUrgentOffset a' p r := by
  unfold rxUrgentOffset
  simp only [phase_same a a' h, rcvdData_same a a' h]

theorem rcvUpOffset_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    rcvUpOffset a p = rcvUpOffset a' p := by
  unfold rcvUpOffset
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := same_mem_withPrefix h hm
  cases e with
  | received _r =>
    simp only [phase_same a a' h2, peerFinSeq_same a a' h1, rxUrgentOffset_same a a' h1]
  | _ => rfl

theorem receivePositions_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (r : Rx) :
    receivePositions a p r = receivePositions a' p r := by
  unfold receivePositions; simp only [sentAcks_same a a' h]

theorem recvOctets_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    recvOctets a p = recvOctets a' p := by
  unfold recvOctets
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := same_mem_withPrefix h hm
  unfold recvOctetStep
  simp only [receiveState_agreed_same a a' q h1,
    receiveState_agreed_same a a' (q ++ [e]) h2, receivePositions_same a a' h1]

theorem peerOctets_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    peerOctets a p = peerOctets a' p := by
  unfold peerOctets; rw [recvOctets_same a a' h]

theorem acceptedBytes_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    acceptedBytes a p = acceptedBytes a' p := by
  unfold acceptedBytes
  congr 1
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := same_mem_withPrefix h hm
  simp only [receiveState_agreed_same a a' q h1,
    receiveState_agreed_same a a' (q ++ [e]) h2,
    receivePositions_same a a' h1]

/-! ## Replies and ICMP -/

theorem demandedReply_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (x : Rx) :
    demandedReply a p x = demandedReply a' p x := by
  unfold demandedReply; rw [phase_same a a' h]

theorem owedReplies_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    owedReplies a p = owedReplies a' p := by
  unfold owedReplies
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := same_mem_withPrefix h hm
  cases e with
  | received x =>
    have hs : settleOwed a q x acc = settleOwed a' q x acc := by
      unfold settleOwed entersEstablished
      rw [phase_same a a' h1, established_same a a' h2]
    unfold owedStep
    simp only [demandedReply_same a a' h1, hs]
  | _ => rfl

theorem seqInFlight_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (e : IcmpError Message) :
    e.seqInFlight a p = e.seqInFlight a' p := by
  unfold IcmpError.seqInFlight; rw [sndState_agreed_same a a' p h]

/-! ## Entry-log values -/

theorem sentNew_same (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr)) :
    sentNew a tr = sentNew a' tr := by
  unfold sentNew
  congr 1
  refine List.map_congr_left (fun pe hm => ?_)
  obtain ⟨q, e⟩ := pe
  have h1 := (same_mem_prefixes h hm).1
  simp only [newOctets_same a a' h1]

theorem queued_same (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr)) :
    queued a tr = queued a' tr := by
  unfold queued; rw [sentNew_same a a' h]

theorem connectionLive_same (a a' : Agreed) {pre : List (Entry Message)} (h : Same a a' (proj pre))
    (reopened : Bool) : connectionLive a pre reopened = connectionLive a' pre reopened := by
  unfold connectionLive; rw [phase_same a a' h]

end TcpLayerTopAgreedSameUserCommon
