import TcpProtoSpec.SendStream
import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import TcpLayer.Inv.TopInv.RowDefs.WholeRto
import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Timers

/-! # SYN-SENT `Agreed` independence: prefixes, the send state, the RTO and loss recovery

`TcpLayerTopHandshakeSynSentAgreedBase.NoProc p` says no received segment of
`p` was processed. That is the case for every log before the peer's SYN is
processed (RFC 9293 §3.10.7.3), and it carries to every prefix. This module
gives:

* Congruence of `foldl`, `filter`, `filterMap`, `takeWhile` and `any` for
  functions that agree on the members of the list.
* `NoProc` of the projection of every prefix (`take`, `prefixes`,
  `withPrefix`) of an endpoint log whose projection has it.
* Under `NoProc p`, `f a p = f a' p` for the send-side functions of the
  protocol log: `sndState` of `p ++ [e]` for any `e` (a processed segment
  would read `sndShiftNow`, which is `0` under `NoProc p`), `streamSend`,
  `retransmits`, `earliestOutstanding`, `awaitingSynAck`, `peerAckWindow`,
  `isProbe`, `acksNew`, `isDuplicateAck`, `tsOkNow`, `probesAnswered`,
  `keepAlivesUnanswered` and `lastKeepAliveTime`.
* Under `NoProc (proj q)` for an endpoint log `q`: RFC 6298 `rtoStep`,
  `rtoAfter`, `lastSend`; RFC 5681 §§3.1, 3.2, 4.3 `dupAcks`, `inRecovery`,
  `outstandingSegments`, `lossEpisode`, `episodeRetransmitted`,
  `fastRetransmit`.
* RFC 2018 §5.1, RFC 6675 §4: no SACK block was taken from a processed ACK
  (`sackedBlocksSinceRto a q = []`), so `sackIsLost a q y = false` for every
  `a`; this is the one place a field of `Agreed` (`sendMss`) is read.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerTopHandshakeSynSentAgreedUserTimers (earliestRtoPosition_noProc deferredRtoOrigin_noProc isWindowProbe_noProc)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedRttFns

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

theorem noProc_of_prefix {p p' : List Event} (hp : p <+: p') (h : NoProc p') : NoProc p := by
  obtain ⟨r, rfl⟩ := hp
  exact noProc_append_left h

theorem noProc_withPrefix {p : List Event} (h : NoProc p) {pe : List Event × Event}
    (hpe : pe ∈ withPrefix p) : NoProc pe.1 := by
  rw [withPrefix_eq_prefixes] at hpe
  exact noProc_of_prefix ((List.prefix_append pe.1 [pe.2]).trans (prefix_of_mem_prefixes hpe)) h

variable {Message : Type}

theorem noProc_proj_prefix {q tr : List (Entry Message)} (hq : q <+: tr) (h : NoProc (proj tr)) :
    NoProc (proj q) := by
  obtain ⟨r, rfl⟩ := hq
  rw [SendStream.proj_append] at h
  exact noProc_append_left h

theorem noProc_take {tr : List (Entry Message)} (h : NoProc (proj tr)) (n : Nat) :
    NoProc (proj (tr.take n)) :=
  noProc_proj_prefix (List.take_prefix n tr) h

theorem noProc_pe {tr : List (Entry Message)} (h : NoProc (proj tr))
    {pe : List (Entry Message) × Entry Message} (hpe : pe ∈ prefixes tr) :
    NoProc (proj (pe.1 ++ [pe.2])) :=
  noProc_proj_prefix (prefix_of_mem_prefixes hpe) h

theorem noProc_pe1 {tr : List (Entry Message)} (h : NoProc (proj tr))
    {pe : List (Entry Message) × Entry Message} (hpe : pe ∈ prefixes tr) :
    NoProc (proj pe.1) :=
  noProc_proj_prefix ((List.prefix_append pe.1 [pe.2]).trans (prefix_of_mem_prefixes hpe)) h

/-- Every received entry of a log whose projection has `NoProc` was not processed. -/
theorem received_not_process {tr : List (Entry Message)} (h : NoProc (proj tr))
    {r : Rx} {m : RecvMore} (hr : Entry.received r m ∈ tr) : r.d.action ≠ .process := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hr
  have h' : NoProc (proj (s ++ [Entry.received r m])) :=
    noProc_proj_prefix ⟨t, by simp⟩ h
  rw [SendStream.proj_append] at h'
  exact noProc_snoc_received h'

/-! ## The send state and what reads it, under `NoProc p` -/

variable (a a' : Agreed)

theorem sndStep_noProc {p : List Event} (h : NoProc p) (st : SndState) (e : Event) :
    sndStep a st (p, e) = sndStep a' st (p, e) := by
  cases e <;> simp only [sndStep, sndShiftNow_noProc a h, sndShiftNow_noProc a' h]

theorem sndState_snoc_noProc {p : List Event} (h : NoProc p) (e : Event) :
    sndState a (p ++ [e]) = sndState a' (p ++ [e]) := by
  rw [ZeroWindow.sndState_append, ZeroWindow.sndState_append, sndState_agreed_noProc a a' p h,
    sndStep_noProc a a' h]

theorem streamSend_noProc {p : List Event} (h : NoProc p) (s : Segment) :
    streamSend a p s = streamSend a' p s := by
  unfold streamSend; rw [sndState_agreed_noProc a a' p h]

theorem retransmits_noProc {p : List Event} (h : NoProc p) (s : Segment) (y : UInt32) :
    retransmits a p s y = retransmits a' p s y := by
  unfold retransmits; rw [streamSend_noProc a a' h, sndState_agreed_noProc a a' p h]

theorem earliestOutstanding_noProc {p : List Event} (h : NoProc p) :
    earliestOutstanding a p = earliestOutstanding a' p := by
  unfold earliestOutstanding; rw [sndState_agreed_noProc a a' p h]

theorem awaitingSynAck_noProc {p : List Event} (h : NoProc p) :
    awaitingSynAck a p = awaitingSynAck a' p := by
  unfold awaitingSynAck; rw [sndState_agreed_noProc a a' p h]

theorem peerAckWindow_noProc {p : List Event} (h : NoProc p) :
    peerAckWindow a p = peerAckWindow a' p := by
  unfold peerAckWindow; rw [sndState_agreed_noProc a a' p h]

theorem adoptedZero_noProc {p : List Event} (h : NoProc p) :
    adoptedZero a p = adoptedZero a' p := by
  unfold adoptedZero effectiveWindow; rw [sndState_agreed_noProc a a' p h]

theorem isProbe_noProc {p : List Event} (h : NoProc p) (s : Segment) :
    isProbe a p s = isProbe a' p s := by
  unfold isProbe effectiveWindow; rw [sndState_agreed_noProc a a' p h]

theorem acksNew_noProc {p : List Event} (h : NoProc p) (x : Rx) :
    acksNew a p x = acksNew a' p x := by
  unfold acksNew; rw [sndState_agreed_noProc a a' p h, sndState_snoc_noProc a a' h]

theorem isDuplicateAck_noProc {p : List Event} (h : NoProc p) (x : Rx) :
    isDuplicateAck a p x = isDuplicateAck a' p x := by
  unfold isDuplicateAck; rw [sndState_agreed_noProc a a' p h]

theorem tsOkNow_noProc' {p : List Event} (h : NoProc p) : tsOkNow a p = tsOkNow a' p := by
  rw [tsOkNow_noProc a h, tsOkNow_noProc a' h]

theorem probesAnswered_noProc {p : List Event} (h : NoProc p) :
    probesAnswered a p = probesAnswered a' p := by
  exact TcpLayerTopHandshakeSynSentAgreedUserTimers.probesAnswered_noProc a a' h

theorem keepAlivesUnanswered_noProc {tr : List (Entry Message)} (h : NoProc (proj tr)) :
    keepAlivesUnanswered a tr = keepAlivesUnanswered a' tr := by
  unfold keepAlivesUnanswered
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨q, e⟩ := pe
  have hq : NoProc (proj q) := noProc_pe1 h hpe
  cases e <;> simp only [sndState_agreed_noProc a a' (proj q) hq, isWindowProbe_noProc a a' hq]

theorem lastKeepAliveTime_noProc {tr : List (Entry Message)} (h : NoProc (proj tr)) :
    lastKeepAliveTime a tr = lastKeepAliveTime a' tr := by
  unfold lastKeepAliveTime
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨q, e⟩ := pe
  have hq : NoProc (proj q) := noProc_pe1 h hpe
  cases e <;> simp only [sndState_agreed_noProc a a' (proj q) hq, isWindowProbe_noProc a a' hq]

/-! ## RFC 6298: the RTO -/

theorem rtoStep_noProc (p : RtoProfile) (st : RtoState) {pe : List (Entry Message) × Entry Message}
    (h : NoProc (proj pe.1)) : rtoStep p a st pe = rtoStep p a' st pe := by
  unfold rtoStep
  simp only [earliestRtoPosition_noProc a a' h, deferredRtoOrigin_noProc a a' h,
    awaitingSynAck_noProc a a' h,
    TcpLayerTopDataAgreedIndep.established_agreed_indep a a' (proj (pe.1 ++ [pe.2])),
    TcpLayerTopDataAgreedIndep.established_agreed_indep a a' (proj pe.1)]

theorem rtoAfter_noProc (p : RtoProfile) {q : List (Entry Message)} (h : NoProc (proj q)) :
    rtoAfter p a q = rtoAfter p a' q := by
  unfold rtoAfter
  apply foldl_congr_mem
  intro pe hpe acc
  exact rtoStep_noProc a a' p acc (noProc_pe1 h hpe)

theorem wholeRto_noProc (p : RtoProfile) {q : List (Entry Message)} (h : NoProc (proj q)) :
    TcpLayerRtoWhole.wholeRto p a q = TcpLayerRtoWhole.wholeRto p a' q :=
  TcpLayerRtoWhole.wholeRto_congr fun _ head => rtoAfter_noProc a a' p (noProc_proj_prefix head h)

theorem lastSend_noProc (p : RtoProfile) {q : List (Entry Message)} (h : NoProc (proj q))
    (y : UInt32) : lastSend p a q y = lastSend p a' q y := by
  unfold lastSend
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  have h2 : NoProc (proj (r ++ [e])) := noProc_pe h hpe
  cases e <;> simp only [streamSend_noProc a a' h1, rtoAfter_noProc a a' p h1,
    rtoAfter_noProc a a' p h2, synRtoReinit,
    TcpLayerTopDataAgreedIndep.established_agreed_indep a a']
  rfl

/-! ## RFC 5681: duplicate ACKs, fast recovery and loss recovery -/

theorem dupAcks_noProc {q : List (Entry Message)} (h : NoProc (proj q)) :
    dupAcks a q = dupAcks a' q := by
  unfold dupAcks
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  cases e <;> simp only [acksNew_noProc a a' h1, isDuplicateAck_noProc a a' h1]

theorem inRecovery_noProc {q : List (Entry Message)} (h : NoProc (proj q)) :
    inRecovery a q = inRecovery a' q := by
  unfold inRecovery
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  cases e <;> simp only [acksNew_noProc a a' h1,
    TcpLayerTopHandshakeSynSentAgreedUserCommon.fastRetransmitRecord_noProc a h1,
    TcpLayerTopHandshakeSynSentAgreedUserCommon.fastRetransmitRecord_noProc a' h1]

theorem outstandingSegments_noProc {q : List (Entry Message)} (h : NoProc (proj q)) :
    outstandingSegments a q = outstandingSegments a' q := by
  unfold outstandingSegments
  simp only [sndState_agreed_noProc a a' (proj q) h]
  congr 2
  apply filterMap_congr_mem
  intro pe hpe
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  cases e <;> simp only [streamSend_noProc a a' h1]

theorem lossEpisode_noProc {q : List (Entry Message)} (h : NoProc (proj q)) :
    lossEpisode a q = lossEpisode a' q := by
  unfold lossEpisode
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  have h2 : NoProc (proj (r ++ [e])) := noProc_pe h hpe
  cases e <;> simp only [sndState_agreed_noProc a a' (proj r) h1,
    sndState_agreed_noProc a a' _ h2, outstandingSegments_noProc a a' h1,
    streamSend_noProc a a' h1, acksNew_noProc a a' h1]

theorem episodeRetransmitted_noProc {q : List (Entry Message)} (h : NoProc (proj q)) (y : UInt32) :
    episodeRetransmitted a q y = episodeRetransmitted a' q y := by
  unfold episodeRetransmitted
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  cases e <;> simp only [lossEpisode_noProc a a' h1, retransmits_noProc a a' h1]

theorem fastRetransmit_noProc {q : List (Entry Message)} (h : NoProc (proj q)) (x : Tx) :
    fastRetransmit a q x = fastRetransmit a' q x := by
  unfold fastRetransmit
  simp only [inRecovery_noProc a a' h, sndState_agreed_noProc a a' (proj q) h]
  congr 2
  apply any_congr_mem
  · apply takeWhile_congr_mem
    intro pe hpe
    rw [List.mem_reverse] at hpe
    obtain ⟨r, e⟩ := pe
    have h1 : NoProc (proj r) := noProc_pe1 h hpe
    cases e <;> simp only [acksNew_noProc a a' h1]
  · intro pe hpe
    have hpe' := List.mem_reverse.mp ((List.takeWhile_sublist _).subset hpe)
    obtain ⟨r, e⟩ := pe
    have h1 : NoProc (proj r) := noProc_pe1 h hpe'
    cases e <;> simp only [sndState_agreed_noProc a a' (proj r) h1, retransmits_noProc a a' h1]

/-! ## RFC 2018 §5.1, RFC 6675 §4: no SACK information before a segment is processed -/

theorem sackedBlocksSinceRto_nil :
    ∀ {q : List (Entry Message)}, NoProc (proj q) → sackedBlocksSinceRto a q = [] := by
  intro q
  induction q using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton q e ih =>
    intro h
    have hq : NoProc (proj q) := noProc_proj_prefix (List.prefix_append q [e]) h
    rw [sackedBlocksSinceRto_snoc, ih hq]
    cases e with
    | received r m =>
      have hr := received_not_process h (List.mem_append_right q (List.mem_singleton_self _))
      simp [sackHistStep, hr]
    | _ => rfl

theorem sackIsLost_false {q : List (Entry Message)} (h : NoProc (proj q)) (y : UInt32) :
    sackIsLost a q y = false := by
  unfold sackIsLost
  rw [sackedBlocksSinceRto_nil a h]
  simp [mergeSackIntervals]

theorem sackIsLost_noProc {q : List (Entry Message)} (h : NoProc (proj q)) (y : UInt32) :
    sackIsLost a q y = sackIsLost a' q y := by
  rw [sackIsLost_false a h, sackIsLost_false a' h]

theorem sackDupAcks_zero :
    ∀ {q : List (Entry Message)}, NoProc (proj q) → sackDupAcks a q = 0 := by
  intro q
  induction q using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton q e ih =>
    intro h
    have hq : NoProc (proj q) := noProc_proj_prefix (List.prefix_append q [e]) h
    have hih := ih hq
    unfold sackDupAcks at hih ⊢
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, hih]
    cases e with
    | received r m =>
      have hr := received_not_process h (List.mem_append_right q (List.mem_singleton_self _))
      have hsd : isSackDupAck a q r = false := by unfold isSackDupAck; simp [hr]
      simp [hsd]
    | timerExpired _ => rfl
    | _ => rfl

theorem sackDupAcks_noProc {q : List (Entry Message)} (h : NoProc (proj q)) :
    sackDupAcks a q = sackDupAcks a' q := by
  rw [sackDupAcks_zero a h, sackDupAcks_zero a' h]

end TcpLayerTopHandshakeSynSentAgreedRttFns
