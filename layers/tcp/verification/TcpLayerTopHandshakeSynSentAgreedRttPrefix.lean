import TcpLayerTopHandshakeSynSentAgreedBase
import TcpProtoSpec.SendStream

/-! # SYN-SENT `Agreed` independence: prefixes and the send-side functions of the protocol log

`TcpLayerTopHandshakeSynSentAgreedBase.NoProc p` says no received segment of
`p` was processed. That is the case for every log before the peer's SYN is
processed (RFC 9293 §3.10.7.3), and it carries to every prefix. This module
gives:

* `NoProc` of the projection of every prefix (`take`, `prefixes`,
  `withPrefix`) of an endpoint log whose projection has it.
* Under `NoProc p`, `f a p = f a' p` for the send-side functions of the
  protocol log the RTT, RTO and retransmission rules read: `sndState` of
  `p ++ [e]` for any `e` (a processed segment would read `sndShiftNow`, which
  is `0` under `NoProc p`), `streamSend`, `retransmits`,
  `earliestOutstanding`, `awaitingSynAck`, `peerAckWindow`, `isProbe`,
  `acksNew`, `isDuplicateAck`, `tsOkNow`, `probesAnswered`,
  `keepAlivesUnanswered` and `lastKeepAliveTime`.
* Congruence of `foldl`, `filter`, `filterMap`, `takeWhile` and `any` for
  functions that agree on the members of the list.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedRttPrefix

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

theorem isProbe_noProc {p : List Event} (h : NoProc p) (s : Segment) :
    isProbe a p s = isProbe a' p s := by
  unfold isProbe; rw [peerAckWindow_noProc a a' h]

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
  unfold probesAnswered
  rw [peerAckWindow_noProc a a' h]
  congr 3
  apply filter_congr_mem
  intro pe hpe
  obtain ⟨q, e⟩ := pe
  have hq : NoProc q := noProc_withPrefix h hpe
  cases e <;> simp only [isProbe_noProc a a' hq]

theorem keepAlivesUnanswered_noProc {p : List Event} (h : NoProc p) :
    keepAlivesUnanswered a p = keepAlivesUnanswered a' p := by
  unfold keepAlivesUnanswered
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨q, e⟩ := pe
  have hq : NoProc q := noProc_withPrefix h hpe
  cases e <;> simp only [sndState_agreed_noProc a a' q hq]

theorem lastKeepAliveTime_noProc {p : List Event} (h : NoProc p) :
    lastKeepAliveTime a p = lastKeepAliveTime a' p := by
  unfold lastKeepAliveTime
  apply foldl_congr_mem
  intro pe hpe acc
  obtain ⟨q, e⟩ := pe
  have hq : NoProc q := noProc_withPrefix h hpe
  cases e <;> simp only [sndState_agreed_noProc a a' q hq]

end TcpLayerTopHandshakeSynSentAgreedRttPrefix
