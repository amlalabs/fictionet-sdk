import RfcFormTcpReading
import TcpProtoSpec.HandshakeDebt.RetryAck
import TcpProtoSpec.ResetProgress
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base

/-! # Phase 1 (`Handshake`), SYN-SENT: the log's derived state before a segment is processed

Before the peer's SYN is processed (RFC 9293 §3.10.7.3: in SYN-SENT only a
SYN is processed) every value the log derives reads the same for any two
`Agreed` values. This module states that for the values the per-entry rules
(`EventOk`) and `AckCountOk` read, on top of
`TcpLayerTopHandshakeSynSentAgreedBase`:

* `noProc_of_mem_withPrefix`, `noProc_take`, and `foldl_withPrefix_congr`,
  the fold congruence every log-fold below uses;
* values that are fixed under `NoProc` (`tsState`, `peerFinSeq`, `timeWait`,
  `closing`, `lastAck`, `synced`, `abortMayRst`, `missingTs`, `lastTsVal`,
  `phase`);
* values that are equal for any two `Agreed` values under `NoProc`
  (`sentAcks`, `sentOctets` and what reads it, `owedReplies`,
  `pendingAbort`, `activeClose`, `ourFinAcked`, `twAnchor`, `cwrPending`,
  `sackTrigger`, `sackPriorQueued`, the ACK-count folds).
-/

open TcpProtoSpec TcpLayerTopHandshakeSynSentAgreedBase

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedEventCommon

/-! ## Prefixes of a `NoProc` log -/

theorem mem_withPrefixAux_split :
    ∀ (acc l : List Event) (pe : List Event × Event), pe ∈ withPrefixAux acc l →
      ∃ rest, acc ++ l = pe.1 ++ pe.2 :: rest := by
  intro acc l
  induction l generalizing acc with
  | nil => intro pe h; simp [withPrefixAux] at h
  | cons e r ih =>
    intro pe h
    simp only [withPrefixAux, List.mem_cons] at h
    rcases h with h | h
    · subst h; exact ⟨r, rfl⟩
    · obtain ⟨rest, hr⟩ := ih (acc ++ [e]) pe h
      exact ⟨rest, by rw [← hr]; simp⟩

theorem mem_withPrefix_split {tr : List Event} {pe : List Event × Event}
    (h : pe ∈ withPrefix tr) : ∃ rest, tr = pe.1 ++ pe.2 :: rest := by
  have := mem_withPrefixAux_split [] tr pe h
  simpa using this

theorem noProc_of_mem_withPrefix {tr : List Event} (hp : NoProc tr)
    {pe : List Event × Event} (h : pe ∈ withPrefix tr) : NoProc (pe.1 ++ [pe.2]) := by
  obtain ⟨rest, hr⟩ := mem_withPrefix_split h
  rw [hr, show pe.1 ++ pe.2 :: rest = (pe.1 ++ [pe.2]) ++ rest by simp] at hp
  exact noProc_append_left hp

theorem noProc_fst_of_mem_withPrefix {tr : List Event} (hp : NoProc tr)
    {pe : List Event × Event} (h : pe ∈ withPrefix tr) : NoProc pe.1 :=
  noProc_append_left (noProc_of_mem_withPrefix hp h)

theorem noProc_take {tr : List Event} (hp : NoProc tr) (n : Nat) : NoProc (tr.take n) := by
  rw [← List.take_append_drop n tr] at hp
  exact noProc_append_left hp

theorem noProc_dropLast {tr : List Event} (hp : NoProc tr) : NoProc tr.dropLast := by
  rw [List.dropLast_eq_take]; exact noProc_take hp _

theorem foldl_congr_mem {α β : Type} :
    ∀ (l : List α) {f g : β → α → β}, (∀ b x, x ∈ l → f b x = g b x) →
      ∀ (init : β), l.foldl f init = l.foldl g init := by
  intro l
  induction l with
  | nil => intro f g _ init; rfl
  | cons x r ih =>
    intro f g h init
    simp only [List.foldl_cons]
    rw [h init x (List.mem_cons_self ..)]
    exact ih (fun b y hy => h b y (List.mem_cons_of_mem _ hy)) _

/-- The congruence every log fold below uses: the steps agree on each entry
of a `NoProc` log. -/
theorem foldl_withPrefix_congr {β : Type} {tr : List Event} (hp : NoProc tr)
    {f g : β → List Event × Event → β}
    (h : ∀ b pe, NoProc (pe.1 ++ [pe.2]) → f b pe = g b pe) (init : β) :
    (withPrefix tr).foldl f init = (withPrefix tr).foldl g init :=
  foldl_congr_mem _ (fun b pe hm => h b pe (noProc_of_mem_withPrefix hp hm)) init

theorem noProc_snoc_of_ne {p : List Event} {e : Event} (hp : NoProc p)
    (he : ∀ x, e = .received x → x.d.action ≠ .process) : NoProc (p ++ [e]) := by
  intro r hr
  rw [rxs_append'] at hr
  rcases List.mem_append.1 hr with hr | hr
  · exact hp r hr
  · cases e with
    | received x =>
      simp [rxs, Event.rx?] at hr; subst hr; exact he _ rfl
    | _ => simp [rxs, Event.rx?] at hr

/-! ## Values fixed under `NoProc` -/

theorem tsState_none (a : Agreed) :
    ∀ (p : List Event), NoProc p → tsState a p = none := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton p e ih =>
    intro hnp
    have hp := noProc_append_left hnp
    have ih' := ih hp
    unfold tsState at ih' ⊢
    rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil, ih']
    cases e with
    | received x =>
      have hne := noProc_snoc_received hnp
      have hb : (x.d.action == .process) = false := beq_false_of_ne hne
      simp [tsStep, rxEffect, peerSyn_none_of_noProc hp, hb]
    | sent t => simp [tsStep]
    | _ => simp [tsStep]

theorem peerFinSeq_none (a : Agreed) {p : List Event} (h : NoProc p) : peerFinSeq a p = none := by
  unfold peerFinSeq; rw [receiveState_none_of_noProc a p h]; rfl

theorem timeWait_false (a : Agreed) {p : List Event} (h : NoProc p) : timeWait a p = false := by
  unfold timeWait; simp [peerFinSeq_none a h]

theorem closing_false (a : Agreed) {p : List Event} (h : NoProc p) : closing a p = false := by
  unfold closing; simp [peerFinSeq_none a h]

theorem lastAck_false (a : Agreed) {p : List Event} (h : NoProc p) : lastAck a p = false := by
  unfold lastAck; simp [peerFinSeq_none a h]

theorem established_false (a : Agreed) {p : List Event} (h : NoProc p) :
    established a p = false := by
  unfold established; simp [peerSyn_none_of_noProc h]

theorem phase_noProc (a : Agreed) {p : List Event} (h : NoProc p) :
    phase a p = if (ourSyns p).isEmpty then .start else .synSent := by
  unfold phase; simp [established_false a h, peerSyn_none_of_noProc h]

theorem phase_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) : phase a p = phase a' p := by
  rw [phase_noProc a h, phase_noProc a' h]

/-- The ACK check's reach reads the send state only while no segment is processed. -/
theorem ackReach_agreed_noProc (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : NoProc p) : ackReach cfg a p = ackReach cfg a' p := by
  have before : (phase a' p == .synchronized) = false := by
    rw [phase_noProc a' h]; split <;> rfl
  unfold ackReach
  simp only [sndState_agreed_noProc a a' p h, synAcked_noProc a' p h, phase_agreed a a' h, before,
    Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- SND.UNA as the check reads it, likewise. -/
theorem ackCheckUna_agreed_noProc (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : NoProc p) : ackCheckUna cfg a p = ackCheckUna cfg a' p := by
  unfold ackCheckUna
  simp only [sndState_agreed_noProc a a' p h, phase_agreed a a' h]

/-- Before the peer's SYN is processed, the log cannot contain an answered challenge. -/
theorem challengeCountSince_noProc {M : Type} (lcfg : LocalConfig) (a : Agreed)
    (tr : List (Entry M)) (start : Nat) (quiet : NoProc (proj tr)) :
    TcpLayerTopDataRfcRx.challengeCountSince lcfg a tr start = 0 := by
  unfold TcpLayerTopDataRfcRx.challengeCountSince
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro j _
  have splitLog : proj tr = proj (tr.take j) ++ proj (tr.drop j) := by
    unfold proj
    rw [← List.filterMap_append, List.take_append_drop]
  rw [splitLog] at quiet
  have prefixQuiet := noProc_append_left quiet
  split
  · unfold challengeAnswered
    rw [phase_noProc a prefixQuiet]
    split <;> simp
  · decide

#print axioms challengeCountSince_noProc

theorem synced_false (a : Agreed) {p : List Event} (h : NoProc p) : synced a p = false := by
  unfold synced; rw [phase_noProc a h]; cases (ourSyns p).isEmpty <;> simp

theorem abortMayRst_false (a : Agreed) {p : List Event} (h : NoProc p) :
    abortMayRst a p = false := by
  unfold abortMayRst; simp [synced_false a h]

theorem missingTs_false (a : Agreed) {p : List Event} (h : NoProc p) (x : Rx) :
    missingTs a p x = false := by
  unfold missingTs; simp [synced_false a h]

theorem lastTsVal_none (a : Agreed) {p : List Event} (h : NoProc p) : lastTsVal a p = none := by
  unfold lastTsVal; rw [tsState_none a p h]; rfl

theorem rcvNxtOk_true (a : Agreed) {p : List Event} (h : NoProc p) (n : UInt32) :
    RcvNxtOk a p n = True := by
  unfold RcvNxtOk; rw [receiveState_none_of_noProc a p h]

theorem receiveArrival_of_ne (a : Agreed) (p : List Event) (st : Option ReceiveState) {x : Rx}
    (hx : x.d.action ≠ .process) : receiveArrival a p st x = st := by
  unfold receiveArrival; simp [taken_false_of_ne hx]

/-! ## Values equal for any two `Agreed` values under `NoProc` -/

theorem ourFinAcked_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    ourFinAcked a p = ourFinAcked a' p := by
  unfold ourFinAcked; rw [sndState_agreed_noProc a a' p h]

theorem activeClose_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    activeClose a p = activeClose a' p := by
  unfold activeClose
  cases hf : (withPrefix p).find? (fun pe =>
      match pe.2 with
      | .closeRequested _ => true
      | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst
      | _ => false) with
  | none => rfl
  | some pe =>
    have hm := List.mem_of_find?_eq_some hf
    simp only [peerFinSeq_none a (noProc_fst_of_mem_withPrefix h hm),
      peerFinSeq_none a' (noProc_fst_of_mem_withPrefix h hm)]

theorem twAnchor_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    twAnchor a p = twAnchor a' p := by
  unfold twAnchor
  refine foldl_withPrefix_congr h (fun acc pe hpe => ?_) 0
  simp [timeWait_false a hpe, timeWait_false a' hpe]

theorem rcvShiftNow_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    rcvShiftNow a p = rcvShiftNow a' p := by
  rw [rcvShiftNow_noProc a h, rcvShiftNow_noProc a' h]

theorem sndShiftNow_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    sndShiftNow a p = sndShiftNow a' p := by
  rw [sndShiftNow_noProc a h, sndShiftNow_noProc a' h]

theorem tsOkNow_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    tsOkNow a p = tsOkNow a' p := by
  rw [tsOkNow_noProc a h, tsOkNow_noProc a' h]

theorem peerAckWindow_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    peerAckWindow a p = peerAckWindow a' p := by
  unfold peerAckWindow; rw [sndState_agreed_noProc a a' p h]

theorem sentAcks_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    sentAcks a p = sentAcks a' p := by
  unfold sentAcks
  refine foldl_withPrefix_congr h (fun w pe hpe => ?_) []
  simp only [rcvShiftNow_agreed a a' (noProc_append_left hpe)]

theorem sentOctets_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    sentOctets a p = sentOctets a' p := by
  unfold sentOctets
  refine foldl_withPrefix_congr h (fun held pe hpe => ?_) []
  have h1 := noProc_append_left hpe
  simp only [sndState_agreed_noProc a a' pe.1 h1, sndState_agreed_noProc a a' _ hpe,
    peerAckWindow_agreed a a' h1]

theorem sentBefore_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (y : UInt32) :
    sentBefore a p y = sentBefore a' p y := by
  unfold sentBefore; simp only [sentOctets_agreed a a' h]

theorem sendCount_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (y : UInt32) :
    sendCount a p y = sendCount a' p y := by
  unfold sendCount; simp only [sentOctets_agreed a a' h]

theorem origInWindow_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (y : UInt32) :
    OrigInWindow a p y = OrigInWindow a' p y := by
  unfold OrigInWindow; simp only [sentOctets_agreed a a' h]

theorem newData_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    newData a p s = newData a' p s := by
  unfold newData
  simp only [sndState_agreed_noProc a a' p h, sentBefore_agreed a a' h]

theorem isProbe_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    isProbe a p s = isProbe a' p s := by
  unfold isProbe effectiveWindow; rw [sndState_agreed_noProc a a' p h]

theorem cwrPending_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    cwrPending a p = cwrPending a' p := by
  unfold cwrPending
  refine foldl_withPrefix_congr h (fun pend pe hpe => ?_) false
  have h1 := noProc_append_left hpe
  simp only [newData_agreed a a' h1, isProbe_agreed a a' h1]

theorem receivePositions_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (r : Rx) :
    receivePositions a p r = receivePositions a' p r := by
  unfold receivePositions; simp [peerSyn_none_of_noProc h]

/-- The last received entry of a `NoProc` log, with the log before it, has a
`NoProc` prefix. -/
theorem noProc_of_lastRx {tr : List Event} (hp : NoProc tr) {q : List Event} {r : Rx}
    (hl : ((withPrefix tr).filterMap (fun pe => pe.2.rx?.map (pe.1, ·))).getLast? = some (q, r)) :
    NoProc q := by
  have hm := List.mem_of_getLast? hl
  obtain ⟨pe, hpe, he⟩ := List.mem_filterMap.1 hm
  cases h2 : pe.2.rx? with
  | none => simp [h2] at he
  | some y =>
    simp only [h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    rw [← he.1]
    exact noProc_fst_of_mem_withPrefix hp hpe

theorem sackTrigger_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    sackTrigger a p = sackTrigger a' p := by
  unfold sackTrigger
  cases hl : ((withPrefix p).filterMap (fun pe => pe.2.rx?.map (pe.1, ·))).getLast? with
  | none => rfl
  | some qr =>
    obtain ⟨q, r⟩ := qr
    have hq := noProc_of_lastRx h hl
    simp only [receivePositions_agreed a a' hq, receiveState_none_of_noProc a q hq,
      receiveState_none_of_noProc a' q hq]

theorem sackPriorQueued_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (y : UInt32) :
    sackPriorQueued a p y = sackPriorQueued a' p y := by
  unfold sackPriorQueued
  cases hl : ((withPrefix p).filterMap (fun pe => pe.2.rx?.map (pe.1, ·))).getLast? with
  | none => rfl
  | some qr =>
    obtain ⟨q, r⟩ := qr
    have hq := noProc_of_lastRx h hl
    simp only [receiveState_none_of_noProc a q hq, receiveState_none_of_noProc a' q hq]

/-- `sackPriorQueued` as a function, the form `SendRules` passes it in. -/
theorem sackPriorQueued_agreed_fun (a a' : Agreed) {p : List Event} (h : NoProc p) :
    sackPriorQueued a p = sackPriorQueued a' p :=
  funext (sackPriorQueued_agreed a a' h)

theorem synInWindow_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (x : Rx) :
    synInWindow a p x = synInWindow a' p x := by
  unfold synInWindow; simp only [sentAcks_agreed a a' h]

theorem effectiveRcvWnd_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (x : Rx) :
    effectiveRcvWnd a p x = effectiveRcvWnd a' p x := by
  unfold effectiveRcvWnd; simp only [sentAcks_agreed a a' h]

theorem demandedReply_agreed (a a' : Agreed) {p : List Event} (_h : NoProc p) (x : Rx) :
    demandedReply a p x = demandedReply a' p x :=
  TcpLayerTopDataAgreedIndep.demandedReply_agreed_indep a a' p x

theorem owedReplies_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    owedReplies a p = owedReplies a' p := by
  unfold owedReplies
  refine foldl_withPrefix_congr h (fun o pe hpe => ?_) []
  obtain ⟨q, e⟩ := pe
  cases e with
  | received x =>
    have hx : x.d.action ≠ .process :=
      hpe x (by simp [rxs, List.filterMap_append, Event.rx?])
    unfold owedStep
    simp only [demandedReply_agreed a a' (noProc_append_left hpe), settleOwed_of_not_process _ hx]
  | sent tx =>
    have prior := noProc_append_left hpe
    cases o with
    | nil => rfl
    | cons head rest =>
      simp only [owedStep, Replies.retryAckForm_of_no_received (receiveState_none_of_noProc _ q prior)]
  | _ => rfl

theorem pendingAbort_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    pendingAbort a p = pendingAbort a' p := by
  unfold pendingAbort; simp only [owedReplies_agreed a a' (noProc_dropLast h)]

/-! ## The ACK-count folds (`AckCountOk`) -/

theorem announcedWindow_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    announcedWindow a p s = announcedWindow a' p s := by
  unfold announcedWindow; simp only [rcvShiftNow_agreed a a' h]

theorem bareAck_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    bareAck a p s = bareAck a' p s := by
  unfold bareAck; simp only [sndState_agreed_noProc a a' p h]

theorem windowUpdate_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    windowUpdate a p s = windowUpdate a' p s := by
  unfold windowUpdate
  simp only [announcedWindow_agreed a a' h, sentAcks_agreed a a' h]

theorem acksSpent_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    acksSpent a p = acksSpent a' p := by
  unfold acksSpent
  congr 1
  apply List.filter_congr
  intro pe hpe
  have h1 := noProc_fst_of_mem_withPrefix h hpe
  simp only [bareAck_agreed a a' h1, windowUpdate_agreed a a' h1]

theorem ackAllowance_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    ackAllowance a p = ackAllowance a' p := by
  unfold ackAllowance
  refine foldl_withPrefix_congr h (fun st pe hpe => ?_) (0, false)
  have h1 := noProc_append_left hpe
  simp only [bareAck_agreed a a' h1, sndState_agreed_noProc a a' pe.1 h1]

theorem finWait2_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    finWait2 a p = finWait2 a' p := by
  unfold finWait2
  rw [activeClose_agreed a a' h, ourFinAcked_agreed a a' h, peerFinSeq_none a h, peerFinSeq_none a' h]

end TcpLayerTopHandshakeSynSentAgreedEventCommon
