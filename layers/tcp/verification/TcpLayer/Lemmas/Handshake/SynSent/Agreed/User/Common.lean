import TcpProtoSpec.Endpoint
import RfcFormTcpCalls
import TcpProtoSpec.ResetProgress
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base

/-! # SYN-SENT `Agreed` independence: values of the log read the same for any `Agreed`

RFC 9293 §3.10.7.3: before the peer's SYN is processed, no received segment
was processed (`NoProc`), so nothing the SYN exchange fixes (send MSS, window
shifts, timestamps) has been read yet. This module proves, for the values of
`rfc/tcp` that the user-call, data and report rules read, that under
`NoProc` of the log they are the same for any two `Agreed` values `a` and
`a'`. Each proof unfolds the `rfc/tcp` definition (a spec definition) and
rewrites its callees.

* Prefix facts: `NoProc` holds of every prefix in `withPrefix`, `prefixes`,
  and `take` of the entry log, and a received entry of such a log is not
  processed.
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

open TcpProtoSpec TcpLayerTopHandshakeSynSentAgreedBase

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedUserCommon

variable {Message : Type}

/-! ## Prefixes -/

theorem foldl_congr_mem {α β : Type} (f g : β → α → β) :
    ∀ (l : List α), (∀ x ∈ l, ∀ b, f b x = g b x) → ∀ init, l.foldl f init = l.foldl g init := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro H init
    simp only [List.foldl_cons]
    rw [H x (by simp) init]
    exact ih (fun y hy => H y (by simp [hy])) _

theorem withPrefixAux_split (acc l q : List Event) (e : Event) (h : (q, e) ∈ withPrefixAux acc l) :
    ∃ rest, acc ++ l = q ++ e :: rest := by
  induction l generalizing acc with
  | nil => simp [withPrefixAux] at h
  | cons x r ih =>
    simp only [withPrefixAux, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨r, rfl⟩
    · obtain ⟨rest, hr⟩ := ih (acc ++ [x]) h
      exact ⟨rest, by simpa using hr⟩

theorem withPrefix_split {p q : List Event} {e : Event} (h : (q, e) ∈ withPrefix p) :
    ∃ rest, p = q ++ e :: rest := by
  simpa using withPrefixAux_split [] p q e h

/-- Every entry of `withPrefix p` has a `NoProc` prefix, with and without its event. -/
theorem noProc_mem_withPrefix {p q : List Event} {e : Event} (h : NoProc p)
    (hm : (q, e) ∈ withPrefix p) : NoProc q ∧ NoProc (q ++ [e]) := by
  obtain ⟨rest, rfl⟩ := withPrefix_split hm
  have h2 : NoProc (q ++ [e]) := noProc_append_left (q := rest) (by simpa using h)
  exact ⟨noProc_append_left h2, h2⟩

theorem prefixesAux_split {α : Type} (acc l q : List α) (e : α) (h : (q, e) ∈ prefixesAux acc l) :
    ∃ rest, acc ++ l = q ++ e :: rest := by
  induction l generalizing acc with
  | nil => simp [prefixesAux] at h
  | cons x r ih =>
    simp only [prefixesAux, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨r, rfl⟩
    · obtain ⟨rest, hr⟩ := ih (acc ++ [x]) h
      exact ⟨rest, by simpa using hr⟩

theorem prefixes_split' {α : Type} {l q : List α} {e : α} (h : (q, e) ∈ prefixes l) :
    ∃ rest, l = q ++ e :: rest := by
  simpa using prefixesAux_split [] l q e h

theorem proj_append (xs ys : List (Entry Message)) : proj (xs ++ ys) = proj xs ++ proj ys := by
  unfold proj; exact List.filterMap_append

theorem noProc_proj_append_left {xs ys : List (Entry Message)} (h : NoProc (proj (xs ++ ys))) :
    NoProc (proj xs) := by
  rw [proj_append] at h; exact noProc_append_left h

/-- Every entry of `prefixes tr` has a `NoProc` prefix, with and without its entry. -/
theorem noProc_mem_prefixes {tr q : List (Entry Message)} {e : Entry Message}
    (h : NoProc (proj tr)) (hm : (q, e) ∈ prefixes tr) :
    NoProc (proj q) ∧ NoProc (proj (q ++ [e])) := by
  obtain ⟨rest, rfl⟩ := prefixes_split' hm
  have h2 : NoProc (proj (q ++ [e])) := noProc_proj_append_left (ys := rest) (by simpa using h)
  exact ⟨noProc_proj_append_left h2, h2⟩

theorem noProc_take {tr : List (Entry Message)} (h : NoProc (proj tr)) (i : Nat) :
    NoProc (proj (tr.take i)) :=
  noProc_proj_append_left (ys := tr.drop i) (by rw [List.take_append_drop]; exact h)

theorem take_succ_of_getElem? {tr : List (Entry Message)} {i : Nat} {e : Entry Message}
    (hi : tr[i]? = some e) : tr.take (i + 1) = tr.take i ++ [e] := by
  rw [List.take_add_one, hi]; rfl

theorem proj_take_succ_received {tr : List (Entry Message)} {i : Nat} {x : Rx} {m : RecvMore}
    (hi : tr[i]? = some (.received x m)) :
    proj (tr.take (i + 1)) = proj (tr.take i) ++ [.received x] := by
  rw [take_succ_of_getElem? hi, proj_append]; rfl

/-- Under `NoProc`, the protocol log before a received entry, with that segment, is `NoProc`. -/
theorem noProc_take_received {tr : List (Entry Message)} (h : NoProc (proj tr)) {i : Nat} {x : Rx}
    {m : RecvMore} (hi : tr[i]? = some (.received x m)) :
    NoProc (proj (tr.take i) ++ [.received x]) := by
  rw [← proj_take_succ_received hi]; exact noProc_take h (i + 1)

/-- Under `NoProc`, no received entry of the log was processed. -/
theorem action_ne_process {tr : List (Entry Message)} (h : NoProc (proj tr)) {i : Nat} {x : Rx}
    {m : RecvMore} (hi : tr[i]? = some (.received x m)) : x.d.action ≠ .process :=
  noProc_snoc_received (noProc_take_received h hi)

theorem entersFastRecovery_noProc {tr : List (Entry Message)} (a : Agreed)
    (h : NoProc (proj tr)) {j : Nat} {x : Rx} {m : RecvMore}
    (hj : tr[j]? = some (.received x m)) :
    entersFastRecovery a (tr.take j) x = false := by
  have ha : (x.d.action == .process) = false :=
    beq_false_of_ne (action_ne_process h hj)
  simp [entersFastRecovery, isDuplicateAck, ha]

theorem fastRetransmitLoss_noProc {tr : List (Entry Message)} (a : Agreed)
    (h : NoProc (proj tr)) (t : Nat) (y : UInt32) :
    fastRetransmitLoss a tr t y = false := by
  unfold fastRetransmitLoss
  split
  · rename_i j x m hlast
    simp only [entersFastRecovery_noProc a h (lastTrigger_getElem? hlast), Bool.false_and]
  · rfl

theorem fastRetransmitRecord_noProc {tr : List (Entry Message)} (a : Agreed)
    (h : NoProc (proj tr)) :
    fastRetransmitRecord a tr = false := by
  unfold fastRetransmitRecord
  split
  · rename_i j x m hlast
    exact entersFastRecovery_noProc a h (lastTrigger_getElem? hlast)
  · rename_i j t y _
    exact fastRetransmitLoss_noProc a (noProc_take h j) t y
  · rfl

/-! ## Send state -/

theorem sndStep_noProc (a a' : Agreed) {q : List Event} {e : Event} (h : NoProc (q ++ [e]))
    (st : SndState) : sndStep a st (q, e) = sndStep a' st (q, e) := by
  cases e with
  | received x =>
    have hb : (x.d.action == .process) = false := beq_false_of_ne (noProc_snoc_received h)
    simp [sndStep, hb]
  | _ => rfl

theorem established_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    established a p = established a' p := by
  unfold established; rw [sndState_agreed_noProc a a' p h]

theorem phase_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) : phase a p = phase a' p := by
  unfold phase; rw [established_noProc a a' h]

theorem synced_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) : synced a p = synced a' p := by
  unfold synced; rw [phase_noProc a a' h]

theorem peerFinSeq_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    peerFinSeq a p = peerFinSeq a' p := by
  unfold peerFinSeq; rw [receiveState_none_of_noProc a p h, receiveState_none_of_noProc a' p h]

theorem peerAckWindow_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    peerAckWindow a p = peerAckWindow a' p := by
  unfold peerAckWindow; rw [sndState_agreed_noProc a a' p h]

theorem adoptedZero_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    adoptedZero a p = adoptedZero a' p := by
  unfold adoptedZero effectiveWindow; rw [sndState_agreed_noProc a a' p h]

theorem effectiveProbe_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    isEffProbe a p s = isEffProbe a' p s := by
  unfold isEffProbe
  rw [sndState_agreed_noProc a a' p h, adoptedZero_noProc a a' h]

theorem sentAcks_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    sentAcks a p = sentAcks a' p := by
  unfold sentAcks
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  have h1 := (noProc_mem_withPrefix h hm).1
  simp only [rcvShiftNow_noProc a h1, rcvShiftNow_noProc a' h1]

theorem sentOctets_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    sentOctets a p = sentOctets a' p := by
  unfold sentOctets
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := noProc_mem_withPrefix h hm
  simp only [sndState_agreed_noProc a a' q h1, sndState_agreed_noProc a a' (q ++ [e]) h2,
    peerAckWindow_noProc a a' h1]

theorem sentBefore_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (y : UInt32) :
    sentBefore a p y = sentBefore a' p y := by
  unfold sentBefore; rw [sentOctets_noProc a a' h]

theorem sendCount_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (y : UInt32) :
    sendCount a p y = sendCount a' p y := by
  unfold sendCount; rw [sentOctets_noProc a a' h]

theorem streamSend_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    streamSend a p s = streamSend a' p s := by
  unfold streamSend; rw [sndState_agreed_noProc a a' p h]

theorem retransmits_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) (y : UInt32) :
    retransmits a p s y = retransmits a' p s y := by
  unfold retransmits; rw [streamSend_noProc a a' h, sndState_agreed_noProc a a' p h]

theorem earliestOutstanding_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    earliestOutstanding a p = earliestOutstanding a' p := by
  unfold earliestOutstanding; rw [sndState_agreed_noProc a a' p h]

theorem flightSize_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    flightSize a p = flightSize a' p := by
  unfold flightSize; rw [sndState_agreed_noProc a a' p h]

theorem newOctets_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    newOctets a p s = newOctets a' p s := by
  unfold newOctets; simp only [streamSend_noProc a a' h, sentBefore_noProc a a' h]

theorem ackedStreamOffset_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    ackedStreamOffset a p = ackedStreamOffset a' p := by
  unfold ackedStreamOffset
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := noProc_mem_withPrefix h hm
  simp only [sndState_agreed_noProc a a' q h1, sndStep_noProc a a' h2]

theorem segStreamOffset_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (seq : UInt32) :
    segStreamOffset a p seq = segStreamOffset a' p seq := by
  unfold segStreamOffset
  simp only [sndState_agreed_noProc a a' p h, ackedStreamOffset_noProc a a' h]

theorem bareAck_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    bareAck a p s = bareAck a' p s := by
  unfold bareAck; rw [sndState_agreed_noProc a a' p h]

theorem announcedWindow_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    announcedWindow a p s = announcedWindow a' p s := by
  unfold announcedWindow; rw [rcvShiftNow_noProc a h, rcvShiftNow_noProc a' h]

theorem windowUpdate_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    windowUpdate a p s = windowUpdate a' p s := by
  unfold windowUpdate
  simp only [announcedWindow_noProc a a' h, sentAcks_noProc a a' h]

theorem ackAllowance_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    ackAllowance a p = ackAllowance a' p := by
  unfold ackAllowance
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  have h1 := (noProc_mem_withPrefix h hm).1
  simp only [bareAck_noProc a a' h1, sndState_agreed_noProc a a' q h1]

/-! ## Receive side -/

theorem rcvdData_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    rcvdData a p = rcvdData a' p := by
  unfold rcvdData
  congr 1
  refine List.map_congr_left (fun pe hm => ?_)
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := noProc_mem_withPrefix h hm
  simp only [receiveState_none_of_noProc a q h1, receiveState_none_of_noProc a' q h1,
    receiveState_none_of_noProc a (q ++ [e]) h2, receiveState_none_of_noProc a' (q ++ [e]) h2]

theorem rxUrgentOffset_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (r : Rx) :
    rxUrgentOffset a p r = rxUrgentOffset a' p r := by
  unfold rxUrgentOffset
  simp only [phase_noProc a a' h, rcvdData_noProc a a' h]

theorem rcvUpOffset_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    rcvUpOffset a p = rcvUpOffset a' p := by
  unfold rcvUpOffset
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := noProc_mem_withPrefix h hm
  cases e with
  | received _r =>
    simp only [phase_noProc a a' h2, peerFinSeq_noProc a a' h1, rxUrgentOffset_noProc a a' h1]
  | _ => rfl

theorem receivePositions_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (r : Rx) :
    receivePositions a p r = receivePositions a' p r := by
  unfold receivePositions; simp only [sentAcks_noProc a a' h]

theorem recvOctets_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    recvOctets a p = recvOctets a' p := by
  unfold recvOctets
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := noProc_mem_withPrefix h hm
  unfold recvOctetStep
  simp only [receiveState_none_of_noProc a q h1, receiveState_none_of_noProc a' q h1,
    receiveState_none_of_noProc a (q ++ [e]) h2, receiveState_none_of_noProc a' (q ++ [e]) h2]

theorem peerOctets_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    peerOctets a p = peerOctets a' p := by
  unfold peerOctets; rw [recvOctets_noProc a a' h]

theorem acceptedBytes_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    acceptedBytes a p = acceptedBytes a' p := by
  unfold acceptedBytes
  congr 1
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := noProc_mem_withPrefix h hm
  simp only [receiveState_none_of_noProc a q h1, receiveState_none_of_noProc a' q h1,
    receiveState_none_of_noProc a (q ++ [e]) h2, receiveState_none_of_noProc a' (q ++ [e]) h2,
    receivePositions_noProc a a' h1]

/-! ## Replies and ICMP -/

theorem demandedReply_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (x : Rx) :
    demandedReply a p x = demandedReply a' p x := by
  unfold demandedReply; rw [phase_noProc a a' h]

theorem owedReplies_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    owedReplies a p = owedReplies a' p := by
  unfold owedReplies
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := noProc_mem_withPrefix h hm
  cases e with
  | received x =>
    have hx : x.d.action ≠ .process :=
      h2 x (by simp [rxs, List.filterMap_append, Event.rx?])
    unfold owedStep
    simp only [demandedReply_noProc a a' h1, settleOwed_of_not_process _ hx]
  | _ => rfl

theorem seqInFlight_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (e : IcmpError Message) :
    e.seqInFlight a p = e.seqInFlight a' p := by
  unfold IcmpError.seqInFlight; rw [sndState_agreed_noProc a a' p h]

/-! ## Entry-log values -/

theorem sentNew_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr)) :
    sentNew a tr = sentNew a' tr := by
  unfold sentNew
  congr 1
  refine List.map_congr_left (fun pe hm => ?_)
  obtain ⟨q, e⟩ := pe
  have h1 := (noProc_mem_prefixes h hm).1
  simp only [newOctets_noProc a a' h1]

theorem queued_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr)) :
    queued a tr = queued a' tr := by
  unfold queued; rw [sentNew_noProc a a' h]

theorem connectionLive_noProc (a a' : Agreed) {pre : List (Entry Message)} (h : NoProc (proj pre))
    (reopened : Bool) : connectionLive a pre reopened = connectionLive a' pre reopened := by
  unfold connectionLive; rw [phase_noProc a a' h]

end TcpLayerTopHandshakeSynSentAgreedUserCommon
