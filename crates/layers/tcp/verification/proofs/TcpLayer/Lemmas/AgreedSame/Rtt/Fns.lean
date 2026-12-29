import TcpProtoSpec.SendStream
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import TcpProtoSpec.Endpoint.SackedSkip
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.AgreedSame.User.Timers
import TcpLayer.Lemmas.Data.AgreedIndep

/-! # Prefixes, the send state, the RTO and loss recovery under `Same`

* Congruence of `foldl`, `filter`, `filterMap`, `takeWhile` and `any` for
  functions that agree on the members of the list.
* `Same` of the projection of every prefix (`take`, `prefixes`,
  `withPrefix`) of an endpoint log whose projection has it.
* Under `Same a a' p`, `f a p = f a' p` for the send-side functions of the
  protocol log: `sndState` of `p ++ [e]` for any `e` (a processed segment
  reads `sndShiftNow` at `p`), `streamSend`, `retransmits`,
  `earliestOutstanding`, `awaitingSynAck`, `peerAckWindow`, `isProbe`,
  `acksNew`, `isDuplicateAck`, `tsOkNow`, `probesAnswered`,
  `keepAlivesUnanswered` and `lastKeepAliveTime`.
* Under `Same a a' (proj q)` for an endpoint log `q`: RFC 6298 `rtoStep`,
  `rtoAfter`, `lastSend`; RFC 5681 sections 3.1, 3.2, 4.3 `dupAcks`,
  `outstandingSegments`, `lossEpisode`, `newRenoRecoveryEnd`,
  `entersFastRecovery`, `fastRetransmitLoss`, `fastRetransmitRecord`,
  `inRecovery`, `episodeRetransmitted`, `fastRetransmit`.
* RFC 2018 section 5.1, RFC 6675 section 4: `sackIsLost`, which reads
  `Agreed.sendMss` (the same under `Same`).
-/

open TcpProtoSpec
open TcpLayerTopAgreedSameBase
open TcpLayerTopAgreedSameUserTimers (earliestRtoPosition_same deferredRtoOrigin_same)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAgreedSameRttFns

variable {a a' : Agreed}

/-! ## Congruence on the members of a list -/

theorem foldl_congr_mem {α β : Type} {f g : β → α → β} :
    ∀ (l : List α) (b : β), (∀ x ∈ l, ∀ acc, f acc x = g acc x) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | x :: l, b, h => by
    simp only [List.foldl_cons]
    rw [h x (List.mem_cons_self ..) b]
    exact foldl_congr_mem l _ (fun y hy acc => h y (List.mem_cons_of_mem _ hy) acc)

theorem filter_congr_mem {α : Type} {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = q x) → l.filter p = l.filter q
  | [], _ => rfl
  | x :: l, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := filter_congr_mem l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.filter_cons, hx, ih]

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := filterMap_congr_mem l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.filterMap_cons, hx, ih]

theorem takeWhile_congr_mem {α : Type} {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = q x) → l.takeWhile p = l.takeWhile q
  | [], _ => rfl
  | x :: l, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := takeWhile_congr_mem l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.takeWhile_cons, hx, ih]

theorem any_congr_mem {α : Type} {l l' : List α} {p q : α → Bool} (hl : l = l')
    (h : ∀ x ∈ l', p x = q x) : l.any p = l'.any q := by
  subst hl
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.any_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-! ## Prefixes -/

theorem withPrefixAux_eq_prefixesAux (acc l : List Event) :
    withPrefixAux acc l = prefixesAux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons e l ih => simp only [withPrefixAux, prefixesAux, ih]

theorem withPrefix_eq_prefixes (p : List Event) : withPrefix p = prefixes p :=
  withPrefixAux_eq_prefixesAux [] p

theorem prefix_of_mem_prefixes {α : Type} {l : List α} {pe : List α × α} (h : pe ∈ prefixes l) :
    pe.1 ++ [pe.2] <+: l := by
  obtain ⟨q, e⟩ := pe
  obtain ⟨rest, rfl⟩ := SendStream.prefixes_split h
  exact ⟨rest, by simp⟩

theorem same_of_prefix {p p' : List Event} (hp : p <+: p') (h : Same a a' p') : Same a a' p := by
  obtain ⟨r, rfl⟩ := hp
  exact same_append_left h

theorem same_withPrefix {p : List Event} (h : Same a a' p) {pe : List Event × Event}
    (hpe : pe ∈ withPrefix p) : Same a a' pe.1 := by
  rw [withPrefix_eq_prefixes] at hpe
  exact same_of_prefix ((List.prefix_append pe.1 [pe.2]).trans (prefix_of_mem_prefixes hpe)) h

variable {Message : Type}

theorem same_proj_prefix {q tr : List (Entry Message)} (hq : q <+: tr) (h : Same a a' (proj tr)) :
    Same a a' (proj q) := by
  obtain ⟨r, rfl⟩ := hq
  rw [SendStream.proj_append] at h
  exact same_append_left h

theorem same_take {tr : List (Entry Message)} (h : Same a a' (proj tr)) (n : Nat) :
    Same a a' (proj (tr.take n)) :=
  same_proj_prefix (List.take_prefix n tr) h

theorem same_pe {tr : List (Entry Message)} (h : Same a a' (proj tr))
    {pe : List (Entry Message) × Entry Message} (hpe : pe ∈ prefixes tr) :
    Same a a' (proj (pe.1 ++ [pe.2])) :=
  same_proj_prefix (prefix_of_mem_prefixes hpe) h

theorem same_pe1 {tr : List (Entry Message)} (h : Same a a' (proj tr))
    {pe : List (Entry Message) × Entry Message} (hpe : pe ∈ prefixes tr) :
    Same a a' (proj pe.1) :=
  same_proj_prefix ((List.prefix_append pe.1 [pe.2]).trans (prefix_of_mem_prefixes hpe)) h

/-! ## The send state and what reads it, under `Same a a' p` -/

variable (a a')

theorem sndStep_same {p : List Event} (h : Same a a' p) (st : SndState) (e : Event) :
    sndStep a st (p, e) = sndStep a' st (p, e) := by
  cases e <;> simp only [sndStep, sndShiftNow_same a a' h]

theorem sndState_snoc_same {p : List Event} (h : Same a a' p) (e : Event) :
    sndState a (p ++ [e]) = sndState a' (p ++ [e]) := by
  rw [ZeroWindow.sndState_append, ZeroWindow.sndState_append, sndState_agreed_same a a' p h,
    sndStep_same a a' h]

theorem streamSend_same {p : List Event} (h : Same a a' p) (s : Segment) :
    streamSend a p s = streamSend a' p s := by
  unfold streamSend; rw [sndState_agreed_same a a' p h]

theorem retransmits_same {p : List Event} (h : Same a a' p) (s : Segment) (y : UInt32) :
    retransmits a p s y = retransmits a' p s y := by
  unfold retransmits; rw [streamSend_same a a' h, sndState_agreed_same a a' p h]

theorem earliestOutstanding_same {p : List Event} (h : Same a a' p) :
    earliestOutstanding a p = earliestOutstanding a' p := by
  unfold earliestOutstanding; rw [sndState_agreed_same a a' p h]

theorem awaitingSynAck_same {p : List Event} (h : Same a a' p) :
    awaitingSynAck a p = awaitingSynAck a' p := by
  unfold awaitingSynAck; rw [sndState_agreed_same a a' p h]

theorem peerAckWindow_same {p : List Event} (h : Same a a' p) :
    peerAckWindow a p = peerAckWindow a' p := by
  unfold peerAckWindow; rw [sndState_agreed_same a a' p h]

theorem adoptedZero_same {p : List Event} (h : Same a a' p) :
    adoptedZero a p = adoptedZero a' p := by
  unfold adoptedZero effectiveWindow; rw [sndState_agreed_same a a' p h]

theorem isProbe_same {p : List Event} (h : Same a a' p) (s : Segment) :
    isProbe a p s = isProbe a' p s := by
  unfold isProbe effectiveWindow; rw [sndState_agreed_same a a' p h]

theorem acksNew_same {p : List Event} (h : Same a a' p) (x : Rx) :
    acksNew a p x = acksNew a' p x := by
  unfold acksNew; rw [sndState_agreed_same a a' p h, sndState_snoc_same a a' h]

theorem isDuplicateAck_same {p : List Event} (h : Same a a' p) (x : Rx) :
    isDuplicateAck a p x = isDuplicateAck a' p x := by
  unfold isDuplicateAck; rw [sndState_agreed_same a a' p h]

theorem tsOkNow_same' {p : List Event} (h : Same a a' p) : tsOkNow a p = tsOkNow a' p := by
  rw [tsOkNow_same a a' h]

theorem probesAnswered_same {p : List Event} (h : Same a a' p) :
    probesAnswered a p = probesAnswered a' p := by
  exact TcpLayerTopAgreedSameUserTimers.probesAnswered_same a a' h

theorem keepAlivesUnanswered_same {M : Type} {tr : List (Entry M)} (h : Same a a' (proj tr)) :
    keepAlivesUnanswered a tr = keepAlivesUnanswered a' tr := by
  unfold keepAlivesUnanswered
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨q, e⟩ := pe
  have hq := (TcpLayerTopAgreedSameUserCommon.same_mem_prefixes h hpe).1
  cases e <;> simp only [sndState_agreed_same a a' _ hq,
    TcpLayerTopAgreedSameUserTimers.isWindowProbe_same a a' hq]

theorem lastKeepAliveTime_same {M : Type} {tr : List (Entry M)} (h : Same a a' (proj tr)) :
    lastKeepAliveTime a tr = lastKeepAliveTime a' tr := by
  unfold lastKeepAliveTime
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨q, e⟩ := pe
  have hq := (TcpLayerTopAgreedSameUserCommon.same_mem_prefixes h hpe).1
  cases e <;> simp only [sndState_agreed_same a a' _ hq,
    TcpLayerTopAgreedSameUserTimers.isWindowProbe_same a a' hq]

/-! ## RFC 6298: the RTO -/

theorem rtoStep_same (p : RtoProfile) (st : RtoState) {pe : List (Entry Message) × Entry Message}
    (h : Same a a' (proj pe.1)) : rtoStep p a st pe = rtoStep p a' st pe := by
  unfold rtoStep
  simp only [earliestRtoPosition_same a a' h, deferredRtoOrigin_same a a' h,
    awaitingSynAck_same a a' h,
    TcpLayerTopDataAgreedIndep.established_agreed_indep a a' (proj (pe.1 ++ [pe.2])),
    TcpLayerTopDataAgreedIndep.established_agreed_indep a a' (proj pe.1)]

theorem rtoAfter_same (p : RtoProfile) {q : List (Entry Message)} (h : Same a a' (proj q)) :
    rtoAfter p a q = rtoAfter p a' q := by
  unfold rtoAfter
  apply foldl_congr_mem
  intro pe hpe acc
  exact rtoStep_same a a' p acc (same_pe1 h hpe)

theorem lastSend_same (p : RtoProfile) {q : List (Entry Message)} (h : Same a a' (proj q))
    (y : UInt32) : lastSend p a q y = lastSend p a' q y := by
  unfold lastSend
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : Same a a' (proj r) := same_pe1 h hpe
  have h2 : Same a a' (proj (r ++ [e])) := same_pe h hpe
  cases e <;> simp only [streamSend_same a a' h1, rtoAfter_same a a' p h1,
    rtoAfter_same a a' p h2, synRtoReinit,
    TcpLayerTopDataAgreedIndep.established_agreed_indep a a']
  rfl

/-! ## RFC 5681: duplicate ACKs, fast recovery and loss recovery -/

theorem dupAcks_same {q : List (Entry Message)} (h : Same a a' (proj q)) :
    dupAcks a q = dupAcks a' q := by
  unfold dupAcks
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : Same a a' (proj r) := same_pe1 h hpe
  cases e <;> simp only [acksNew_same a a' h1, isDuplicateAck_same a a' h1]

theorem outstandingSegments_same {q : List (Entry Message)} (h : Same a a' (proj q)) :
    outstandingSegments a q = outstandingSegments a' q := by
  unfold outstandingSegments
  simp only [sndState_agreed_same a a' (proj q) h]
  congr 2
  apply filterMap_congr_mem
  intro pe hpe
  obtain ⟨r, e⟩ := pe
  have h1 : Same a a' (proj r) := same_pe1 h hpe
  cases e <;> simp only [streamSend_same a a' h1]

theorem lossEpisode_same {q : List (Entry Message)} (h : Same a a' (proj q)) :
    lossEpisode a q = lossEpisode a' q := by
  unfold lossEpisode
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : Same a a' (proj r) := same_pe1 h hpe
  have h2 : Same a a' (proj (r ++ [e])) := same_pe h hpe
  cases e <;> simp only [sndState_agreed_same a a' (proj r) h1,
    sndState_agreed_same a a' _ h2, outstandingSegments_same a a' h1,
    streamSend_same a a' h1, acksNew_same a a' h1]

theorem newRenoRecoveryEnd_same {q : List (Entry Message)} (h : Same a a' (proj q)) :
    newRenoRecoveryEnd a q = newRenoRecoveryEnd a' q := by
  unfold newRenoRecoveryEnd
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : Same a a' (proj r) := same_pe1 h hpe
  cases e <;> simp only [sndState_agreed_same a a' (proj r) h1, earliestOutstanding_same a a' h1,
    acksNew_same a a' h1, sndState_snoc_same a a' h1, lossEpisode_same a a' h1,
    isDuplicateAck_same a a' h1, dupAcks_same a a' h1, deferredRtoOrigin_same a a' h1]

theorem entersFastRecovery_same {tr : List (Entry Message)} (h : Same a a' (proj tr)) (x : Rx) :
    entersFastRecovery a tr x = entersFastRecovery a' tr x := by
  unfold entersFastRecovery
  rw [isDuplicateAck_same a a' h, dupAcks_same a a' h, lossEpisode_same a a' h,
    newRenoRecoveryEnd_same a a' h]

theorem fastRetransmitLoss_same {tr : List (Entry Message)} (h : Same a a' (proj tr)) (t : Nat)
    (y : UInt32) : fastRetransmitLoss a tr t y = fastRetransmitLoss a' tr t y := by
  unfold fastRetransmitLoss
  cases hl : lastTrigger tr with
  | none => rfl
  | some v =>
    obtain ⟨j, e⟩ := v
    cases e <;> simp only [entersFastRecovery_same a a' (same_take h j),
      sndState_agreed_same a a' _ (same_take h j)]

theorem fastRetransmitRecord_same {tr : List (Entry Message)} (h : Same a a' (proj tr)) :
    fastRetransmitRecord a tr = fastRetransmitRecord a' tr := by
  unfold fastRetransmitRecord
  cases hl : lastTrigger tr with
  | none => rfl
  | some v =>
    obtain ⟨j, e⟩ := v
    cases e <;> simp only [entersFastRecovery_same a a' (same_take h j),
      fastRetransmitLoss_same a a' (same_take h j)]

theorem inRecovery_same {q : List (Entry Message)} (h : Same a a' (proj q)) :
    inRecovery a q = inRecovery a' q := by
  unfold inRecovery
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : Same a a' (proj r) := same_pe1 h hpe
  cases e <;> simp only [acksNew_same a a' h1,
    fastRetransmitRecord_same a a' h1]

theorem episodeRetransmitted_same {q : List (Entry Message)} (h : Same a a' (proj q)) (y : UInt32) :
    episodeRetransmitted a q y = episodeRetransmitted a' q y := by
  unfold episodeRetransmitted
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : Same a a' (proj r) := same_pe1 h hpe
  cases e <;> simp only [lossEpisode_same a a' h1, retransmits_same a a' h1]

theorem fastRetransmit_same {q : List (Entry Message)} (h : Same a a' (proj q)) (x : Tx) :
    fastRetransmit a q x = fastRetransmit a' q x := by
  unfold fastRetransmit
  simp only [inRecovery_same a a' h, sndState_agreed_same a a' (proj q) h]
  congr 2
  apply any_congr_mem
  · apply takeWhile_congr_mem
    intro pe hpe
    rw [List.mem_reverse] at hpe
    obtain ⟨r, e⟩ := pe
    have h1 : Same a a' (proj r) := same_pe1 h hpe
    cases e <;> simp only [acksNew_same a a' h1]
  · intro pe hpe
    have hpe' := List.mem_reverse.mp ((List.takeWhile_sublist _).subset hpe)
    obtain ⟨r, e⟩ := pe
    have h1 : Same a a' (proj r) := same_pe1 h hpe'
    cases e <;> simp only [sndState_agreed_same a a' (proj r) h1, retransmits_same a a' h1]

/-! ## RFC 2018 §5.1, RFC 6675 §4: the SACK loss test -/

theorem sackedBlocksSinceRto_same {q : List (Entry Message)} (h : Same a a' (proj q)) :
    sackedBlocksSinceRto a q = sackedBlocksSinceRto a' q := by
  unfold sackedBlocksSinceRto
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : Same a a' (proj r) := same_pe1 h hpe
  cases e with
  | received x m =>
    simp only [sackHistStep, validSackBlocks, sndState_agreed_same a a' (proj r) h1, sndState_snoc_same a a' h1]
  | _ => rfl

theorem sackedRuns_same (places : Nat) {q : List (Entry Message)} (h : Same a a' (proj q)) :
    sackedRuns places a q = sackedRuns places a' q := by
  unfold sackedRuns
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : Same a a' (proj r) := same_pe1 h hpe
  cases e with
  | received x m =>
    simp only [sackRunsStep, validSackBlocks, sndState_agreed_same a a' (proj r) h1, sndState_snoc_same a a' h1]
  | _ => rfl

theorem sackIsLost_same {q : List (Entry Message)} (h : Same a a' (proj q)) (y : UInt32) :
    sackIsLost a q y = sackIsLost a' q y := by
  unfold sackIsLost
  simp only [sndState_agreed_same a a' (proj q) h, h.mss, sackedBlocksSinceRto_same a a' h]

theorem isSackDupAck_same {q : List (Entry Message)} (h : Same a a' (proj q)) (x : Rx) :
    isSackDupAck a q x = isSackDupAck a' q x := by
  unfold isSackDupAck
  simp only [sndState_agreed_same a a' (proj q) h, sndState_snoc_same a a' h,
    sackedBlocksSinceRto_same a a' h]

theorem sackDupAcks_same {q : List (Entry Message)} (h : Same a a' (proj q)) :
    sackDupAcks a q = sackDupAcks a' q := by
  unfold sackDupAcks
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : Same a a' (proj r) := same_pe1 h hpe
  cases e with
  | received x m =>
    have hproj : proj (r ++ [Entry.received x m]) = proj r ++ [Event.received x] := by
      simp [proj, Entry.event?]
    simp only [acksNew_same a a' h1, lossEpisode_same a a' h1, hproj,
      sndState_snoc_same a a' h1, isSackDupAck_same a a' h1]
  | _ => rfl

end TcpLayerTopAgreedSameRttFns
