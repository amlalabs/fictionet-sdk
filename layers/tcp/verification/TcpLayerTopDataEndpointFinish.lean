import TcpLayerTopDataReclaim

/-! # Universal `EndpointFinished` suffix (`TcpLayerTopDataEndpointFinish`)

Proves `endpoint_reclaim_finish` (100% pure `rfc/tcp` + `RfcFormTcpHost`,
independent of `HostCalls` and `TcpLayerTopInv`):

Any live endpoint trace `tr` with `EndpointTraceUntimed`,
`NoPendingEndpointObligations`, `AckDeadlinesOk`, `ended = false`,
`awaitingRstClose = false`, `pendingAbort = false`, `tr.any Entry.abortCall = false`,
ports/localAddress matching `p`, timestamps `≤ t`, and every unacked past arrival
having `t < rx.t + ackDelayMs` can be extended at time `t` by a finite suffix `suf`
of `Own` entries (`Ev.below = [] ∧ Ev.above = []`, `Ev.Ok net`, `TagOk p`) to achieve:
* `EndpointFinished cfgOf secret net tolPpm cfg a (tr ++ suf) reopened`
* `AckDeadlinesOk a (proj (tr ++ suf))`
* `ended (proj (tr ++ suf)) = true`
* last protocol event is `Event.closed t c` (so `nextStart = .fresh`).
-/

open TcpProtoSpec TcpProtoSpec.Progress TcpProtoSpec.ResetProgress TcpProtoSpec.WireRoundTrip
open TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataRfcLoss TcpLayerTopDataReclaimCore TcpLayerTopDataReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataEndpointFinish

variable {Message : Type}

/-! ## Protocol helpers for `abortRstTx` and `closed` -/

private theorem receiveState_snoc_sent_fields (a : Agreed) (p : List Event) (tx : Tx) :
    match receiveState a p, receiveState a (p ++ [.sent tx]) with
    | none, none => True
    | some q1, some q2 => q2.next = q1.next ∧ q2.fin = q1.fin ∧ q2.finDone = q1.finDone
    | _, _ => False := by
  unfold receiveState
  rw [withPrefix_append, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, receiveStep]
  cases List.foldl (receiveStep a) none (withPrefix p) with
  | none => trivial
  | some q => exact ⟨rfl, rfl, rfl⟩

private theorem peerFinSeq_snoc_sent (a : Agreed) (p : List Event) (tx : Tx) :
    peerFinSeq a (p ++ [.sent tx]) = peerFinSeq a p := by
  unfold peerFinSeq
  have h := receiveState_snoc_sent_fields a p tx
  cases h1 : receiveState a p <;> cases h2 : receiveState a (p ++ [.sent tx]) <;>
    simp [h1, h2] at h ⊢
  rcases h with ⟨_, hfin, hfd⟩
  rw [hfin, hfd]

private theorem ourFinSeq_snoc_rst {p : List Event} {tx : Tx}
    (hrst : tx.seg.header.flags.rst = true) :
    ourFinSeq (p ++ [.sent tx]) = ourFinSeq p := by
  unfold ourFinSeq
  have htxs : txs (p ++ [.sent tx]) = txs p ++ [tx] := by simp [txs, List.filterMap_append, Event.tx?]
  rw [htxs, List.find?_append]
  cases List.find? (fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst) (txs p) with
  | none => simp [hrst]
  | some _ => rfl

private theorem activeClose_snoc_rst {a : Agreed} {p : List Event} {tx : Tx}
    (hrst : tx.seg.header.flags.rst = true) :
    activeClose a (p ++ [.sent tx]) = activeClose a p := by
  unfold activeClose
  rw [withPrefix_append, List.find?_append]
  simp [hrst]

private theorem phase_snoc_rst {a : Agreed} {p : List Event} {tx : Tx}
    (hrst : tx.seg.header.flags.rst = true) (hsyn : tx.seg.isSyn = false) :
    phase a (p ++ [.sent tx]) = phase a p := by
  have hrxs : rxs (p ++ [.sent tx]) = rxs p := by simp [rxs, List.filterMap_append, Event.rx?]
  have hpsyn : peerSyn (p ++ [.sent tx]) = peerSyn p := by simp [peerSyn, hrxs]
  have htxs : txs (p ++ [.sent tx]) = txs p ++ [tx] := by simp [txs, List.filterMap_append, Event.tx?]
  have hsyns : ourSyns (p ++ [.sent tx]) = ourSyns p := by simp [ourSyns, htxs, hsyn]
  unfold phase established
  rw [hpsyn, sndState_rst hrst, ourFinSeq_snoc_rst hrst, hsyns]

private theorem abortMayRst_snoc_rst {a : Agreed} {p : List Event} {tx : Tx}
    (hrst : tx.seg.header.flags.rst = true) (hsyn : tx.seg.isSyn = false) :
    abortMayRst a (p ++ [.sent tx]) = abortMayRst a p := by
  unfold abortMayRst synced closing lastAck timeWait ourFinAcked
  rw [phase_snoc_rst hrst hsyn, activeClose_snoc_rst hrst, peerFinSeq_snoc_sent,
    ourFinSeq_snoc_rst hrst, sndState_rst hrst]

private theorem lastAck_snoc_rst {a : Agreed} {p : List Event} {tx : Tx}
    (hrst : tx.seg.header.flags.rst = true) :
    lastAck a (p ++ [.sent tx]) = lastAck a p := by
  unfold lastAck
  rw [activeClose_snoc_rst hrst, ourFinSeq_snoc_rst hrst, peerFinSeq_snoc_sent]

private theorem timeWait_snoc_rst {a : Agreed} {p : List Event} {tx : Tx}
    (hrst : tx.seg.header.flags.rst = true) :
    timeWait a (p ++ [.sent tx]) = timeWait a p := by
  unfold timeWait ourFinAcked
  rw [activeClose_snoc_rst hrst, ourFinSeq_snoc_rst hrst, sndState_rst hrst, peerFinSeq_snoc_sent]

private theorem awaitingRstClose_snoc_sent (p : List Event) (tx : Tx) :
    awaitingRstClose (p ++ [.sent tx]) = false := by
  unfold awaitingRstClose lastRxTx
  simp [List.filter_append]

private theorem ended_snoc_sent {p : List Event} (haw : awaitingRstClose p = false) (tx : Tx) :
    ended (p ++ [.sent tx]) = ended p := by
  rw [ended_append]; simp [haw]

private theorem mem_received_of_synced_shape {a : Agreed} {tr : List (Entry Message)}
    (hShape : ShapeOk tr) (hs : synced a (proj tr) = true) :
    ∃ x m, Entry.received x m ∈ tr := by
  have hps : (peerSyn (proj tr)).isSome = true := by
    unfold synced phase established at hs
    cases h1 : (peerSyn (proj tr)).isSome
    · simp only [h1, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hs
      cases h2 : (ourSyns (proj tr)).isEmpty <;> simp [h2] at hs
    · rfl
  unfold peerSyn at hps
  cases hfind : (rxs (proj tr)).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | none => rw [hfind] at hps; cases hps
  | some rx =>
    have hmem_rx : rx ∈ rxs (proj tr) := List.mem_of_find?_eq_some hfind
    unfold rxs at hmem_rx
    obtain ⟨ev, hev, hrx⟩ := List.mem_filterMap.mp hmem_rx
    cases ev with
    | received x =>
      simp [Event.rx?] at hrx; subst hrx
      unfold proj at hev
      obtain ⟨ent, hent, hev'⟩ := List.mem_filterMap.mp hev
      cases ent with
      | received x' m =>
        simp [Entry.event?] at hev'; subst hev'; exact ⟨x', m, hent⟩
      | wire w =>
        simp [Entry.event?] at hev'; subst hev'
        have := hShape (.wire (.received x)) hent; cases this
      | user _ c => cases c <;> simp [Entry.event?] at hev'
      | _ => simp [Entry.event?] at hev'
    | _ => simp [Event.rx?] at hrx

private theorem open_loc_of_synced {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hloc_fits : ∀ y ∈ tr,
      (∀ s m, y = Entry.sent s m → m.localAddress = p.localSocket.address) ∧
      (∀ x m, y = Entry.received x m → m.localAddress = p.localSocket.address))
    (hsync : synced a (proj tr) = true) :
    ∀ (i t0 : Nat) (c : UserCall) (l : Address), tr[i]? = some (Entry.user t0 c) →
      ((∃ b r, c = UserCall.openActive (some l) b r) ∨
        c = UserCall.openPassive (some l)) →
      p.localSocket.address = l := by
  intro i t0 c l hi hl
  obtain ⟨x, m, hmem⟩ := mem_received_of_synced_shape htr.1 hsync
  have h1 := ((htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 i t0 c hi).1 l hl).2.2 x m hmem
  have h2 := (hloc_fits _ hmem).2 x m rfl
  rw [← h2, h1]

/-! ## `NoPendingEndpointObligations` after `.closed .abort` and `.closed c ++ [.report .closedNormally]` -/

private theorem takeWhile_append_nonMatch {α : Type} (p : α → Bool) (l rest : List α)
    (e : α) (h : p e = false) :
    (l ++ e :: rest).takeWhile p = l.takeWhile p := by
  induction l with
  | nil => simp [List.takeWhile, h]
  | cons a t ih =>
    simp only [List.cons_append, List.takeWhile]
    cases p a
    · rfl
    · exact congrArg (List.cons a) ih

private theorem reactionEnd_append_nonReaction (tr suf : List (Entry Message))
    (e : Entry Message) (i : Nat) (hlt : i < tr.length) (hnr : e.isReaction = false) :
    reactionEnd (tr ++ e :: suf) i = reactionEnd tr i := by
  unfold reactionEnd
  dsimp only
  have hdrop : (tr ++ e :: suf).drop (i + 1) = tr.drop (i + 1) ++ e :: suf :=
    List.drop_append_of_le_length (by omega)
  rw [hdrop, takeWhile_append_nonMatch Entry.isReaction _ suf e hnr]

private theorem inResponse_append_of_le (tr suf : List (Entry Message)) (i k : Nat)
    (hk : k < tr.length) :
    inResponse (tr ++ suf) i k = inResponse tr i k := by
  unfold inResponse
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range]
  constructor <;> intro h j hj
  · have := h j hj; rwa [List.getElem?_append_left (by omega)] at this
  · rw [List.getElem?_append_left (by omega)]; exact h j hj

theorem noPending_snoc_closed_abort {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat}
    (hnp : NoPendingEndpointObligations cfg a tr reopened) :
    NoPendingEndpointObligations cfg a (tr ++ [.wire (.closed t .abort)]) reopened := by
  have hnr : (Entry.wire (Event.closed t .abort) : Entry Message).isReaction = false := rfl
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x m hi hact
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
    have := h1 i x m hi' hact; simp; omega
  · intro i t0 c hi hc
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by
      intro h; cases h; rcases hc with hc | hc <;> cases hc)
    have := h2 i t0 c hi' hc; simp; omega
  · intro i x m hi hact
    dsimp only; intro hest hfin uOff hu hlt hup
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hfin hu hlt hup ⊢
    obtain ⟨k, t0, n, hik, hkre, hk, hn⟩ := h3 i x m hi' hact hest hfin uOff hu hlt hup
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t0, n, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlti hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hn⟩
  · intro i t0 ic hi hsoft hfl hrep
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hfl hrep
    have := h4 i t0 ic hi' hsoft hfl hrep; simp; omega
  · intro i t0 hi hlive hph
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hlive hph ⊢
    obtain ⟨ha, hb⟩ := h5 i t0 hi' hlive hph
    exact ⟨by simp; omega, fun hq => by have := hb hq; simp; omega⟩
  · intro i t0 hi y hy r2 hr2 hreach hpa
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hy hr2 hreach hpa
    have := h6 i t0 hi' y hy r2 hr2 hreach hpa; simp; omega
  · intro i t0 y hi hep
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hep ⊢
    obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := h7 i t0 y hi' hep
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlti hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
  · intro i x m hi hrep
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
    obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := h8 i x m hi' hrep
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlti hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
  · intro i t0 y hi; dsimp only; intro hcond
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcond ⊢
    obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, hcw, hss, hcw2, hss2⟩ := h9 i t0 y hi' hcond
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t', c, pc, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlti hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hpc, hcw, hss, hcw2, hss2⟩
  · intro i j s n x m hij hi hj hss hso hocc hsampling
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (by intro h; cases h)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso
    have hsamp := (rttSamplingPossible_append a tr [.wire (.closed t .abort)] i j hltj).mp hsampling
    obtain ⟨k, hik, hkre, t', r, hk⟩ := h10 i j s n x m hij hi hj' hss hso hocc hsamp
    have hre_le := reactionEnd_le_length tr j hltj
    exact ⟨k, hik, by rw [reactionEnd_snoc_nonReaction tr _ j hltj hnr]; exact hkre,
      t', r, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  · intro i t0 hi hexp
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hexp
    have := h11 i t0 hi' hexp; simp; omega
  · intro i t0 hi hexp
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hexp
    obtain ⟨k, t', hk, hresp⟩ := h12 i t0 hi' hexp
    have hltk : k < tr.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
    refine ⟨k, t', by rw [getElem?_snoc_lt hltk]; exact hk, ?_⟩
    rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
    · exact Or.inl (by rw [inResponse_snoc_of_le tr _ i k (Nat.le_of_lt hltk)]; exact hri)
    · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [inResponse_snoc_of_le tr _ j i (Nat.le_of_lt hlt)]; exact hr1,
        by rw [inResponse_snoc_of_le tr _ j k (Nat.le_of_lt hltk)]; exact hr2⟩

theorem noPending_snoc_closed_normal {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat} {c : CloseCause}
    (hc : c = .finished ∨ c = .timeWaitDone)
    (hnp : NoPendingEndpointObligations cfg a tr reopened) :
    NoPendingEndpointObligations cfg a
      (tr ++ [.wire (.closed t c), .report t .closedNormally]) reopened := by
  let suf : List (Entry Message) := [.wire (.closed t c), .report t .closedNormally]
  have hnr : (Entry.wire (Event.closed t c) : Entry Message).isReaction = false := rfl
  have hne_suf : ∀ i e, (tr ++ suf)[i]? = some e →
      e ≠ .wire (.closed t c) → e ≠ .report t .closedNormally →
      i < tr.length ∧ tr[i]? = some e := by
    intro i e hi hne1 hne2
    by_cases hlt : i < tr.length
    · rw [List.getElem?_append_left hlt] at hi; exact ⟨hlt, hi⟩
    · by_cases heq1 : i = tr.length
      · subst heq1; simp [suf] at hi; exact absurd hi.symm hne1
      · by_cases heq2 : i = tr.length + 1
        · subst heq2; rw [List.getElem?_append_right (by omega)] at hi
          have : tr.length + 1 - tr.length = 1 := by omega
          rw [this] at hi; simp [suf] at hi; exact absurd hi.symm hne2
        · have hge : (tr ++ suf).length ≤ i := by simp [suf]; omega
          rw [List.getElem?_eq_none hge] at hi; cases hi
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x m hi hact
    obtain ⟨hlt, hi'⟩ := hne_suf i _ hi (by intro h; cases h) (by intro h; cases h)
    have := h1 i x m hi' hact; simp [suf]; omega
  · intro i t0 c0 hi hc0
    by_cases hlt : i < tr.length
    · simp [suf]; omega
    · by_cases heq1 : i = tr.length
      · subst heq1; simp [suf]
      · by_cases heq2 : i = tr.length + 1
        · subst heq2; rw [List.getElem?_append_right (by omega)] at hi
          have : tr.length + 1 - tr.length = 1 := by omega
          rw [this] at hi; simp [suf] at hi
        · have hge : (tr ++ suf).length ≤ i := by simp [suf]; omega
          rw [List.getElem?_eq_none hge] at hi; cases hi
  · intro i x m hi hact; dsimp only; intro hest hfin uOff hu hlt hup
    obtain ⟨hlti, hi'⟩ := hne_suf i _ hi (by intro h; cases h) (by intro h; cases h)
    rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hest hfin hu hlt hup ⊢
    obtain ⟨k, t0, n, hik, hkre, hk, hn⟩ := h3 i x m hi' hact hest hfin uOff hu hlt hup
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t0, n, hik, by rw [reactionEnd_append_nonReaction tr _ _ i hlti hnr]; exact hkre,
      by rw [List.getElem?_append_left (by omega)]; exact hk, hn⟩
  · intro i t0 ic hi hsoft hfl hrep
    obtain ⟨hlt, hi'⟩ := hne_suf i _ hi (by intro h; cases h) (by intro h; cases h)
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hfl hrep
    have := h4 i t0 ic hi' hsoft hfl hrep; simp [suf]; omega
  · intro i t0 hi hlive hph
    obtain ⟨hlt, hi'⟩ := hne_suf i _ hi (by intro h; cases h) (by intro h; cases h)
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hlive hph ⊢
    obtain ⟨ha, hb⟩ := h5 i t0 hi' hlive hph
    exact ⟨by simp [suf]; omega, fun hq => by have := hb hq; simp [suf]; omega⟩
  · intro i t0 hi y hy r2 hr2 hreach hpa
    obtain ⟨hlt, hi'⟩ := hne_suf i _ hi (by intro h; cases h) (by intro h; cases h)
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hy hr2 hreach hpa
    have := h6 i t0 hi' y hy r2 hr2 hreach hpa; simp [suf]; omega
  · intro i t0 y hi hep
    obtain ⟨hlti, hi'⟩ := hne_suf i _ hi (by intro h; cases h) (by intro h; cases h)
    rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hep ⊢
    obtain ⟨k, t', c0, hik, hkre, hk, hc0⟩ := h7 i t0 y hi' hep
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t', c0, hik, by rw [reactionEnd_append_nonReaction tr _ _ i hlti hnr]; exact hkre,
      by rw [List.getElem?_append_left (by omega)]; exact hk, hc0⟩
  · intro i x m hi hrep
    obtain ⟨hlti, hi'⟩ := hne_suf i _ hi (by intro h; cases h) (by intro h; cases h)
    rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hrep
    obtain ⟨k, t', c0, hik, hkre, hk, hc0⟩ := h8 i x m hi' hrep
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t', c0, hik, by rw [reactionEnd_append_nonReaction tr _ _ i hlti hnr]; exact hkre,
      by rw [List.getElem?_append_left (by omega)]; exact hk, hc0⟩
  · intro i t0 y hi; dsimp only; intro hcond
    obtain ⟨hlti, hi'⟩ := hne_suf i _ hi (by intro h; cases h) (by intro h; cases h)
    rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hcond ⊢
    obtain ⟨k, t', c0, pc, hik, hkre, hk, hpc, hcw, hss, hcw2, hss2⟩ := h9 i t0 y hi' hcond
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t', c0, pc, hik, by rw [reactionEnd_append_nonReaction tr _ _ i hlti hnr]; exact hkre,
      by rw [List.getElem?_append_left (by omega)]; exact hk, hpc, hcw, hss, hcw2, hss2⟩
  · intro i j s n x m hij hi hj hss hso hocc hsampling
    obtain ⟨hltj, hj'⟩ := hne_suf j _ hj (by intro h; cases h) (by intro h; cases h)
    have hlti : i < tr.length := by omega
    rw [List.getElem?_append_left hlti] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hss
    rw [List.take_append_of_le_length (Nat.le_of_lt hltj),
      List.take_append_of_le_length (by omega)] at hocc
    rw [List.take_append_of_le_length (Nat.le_of_lt hltj)] at hso
    have hsamp := (rttSamplingPossible_append a tr suf i j hltj).mp hsampling
    obtain ⟨k, hik, hkre, t', r, hk⟩ := h10 i j s n x m hij hi hj' hss hso hocc hsamp
    have hre_le := reactionEnd_le_length tr j hltj
    exact ⟨k, hik, by rw [reactionEnd_append_nonReaction tr _ _ j hltj hnr]; exact hkre,
      t', r, by rw [List.getElem?_append_left (by omega)]; exact hk⟩
  · intro i t0 hi hexp
    obtain ⟨hlt, hi'⟩ := hne_suf i _ hi (by intro h; cases h) (by intro h; cases h)
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hexp
    have := h11 i t0 hi' hexp; simp [suf]; omega
  · intro i t0 hi hexp
    obtain ⟨hlt, hi'⟩ := hne_suf i _ hi
      (by intro h; cases h; rcases hc with hc | hc <;> cases hc) (by intro h; cases h)
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hexp
    obtain ⟨k, t', hk, hresp⟩ := h12 i t0 hi' hexp
    have hltk : k < tr.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
    refine ⟨k, t', by rw [List.getElem?_append_left hltk]; exact hk, ?_⟩
    rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
    · exact Or.inl (by rw [inResponse_append_of_le tr suf i k hltk]; exact hri)
    · exact Or.inr ⟨j, te, hji, by rw [List.getElem?_append_left (by omega)]; exact hj,
        by rw [inResponse_append_of_le tr suf j i hlt]; exact hr1,
        by rw [inResponse_append_of_le tr suf j k hltk]; exact hr2⟩

/-! ## Parameterized `AckDeadlinesOkWith` / `FinishedAckOkWith` for `HostCalls` -/

def AckDeadlinesOkWith (D : Rx → Prop) (a : Agreed) (tr : List Event) : Prop :=
  ∀ i j r, i < j → tr[i]? = some (.received r) → needsAck a (tr.take i) r = true →
    (∃ e, tr[j]? = some e ∧ r.t + ackDelayMs ≤ e.time) →
    (∃ k t, i < k ∧ k < j ∧ tr[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧
      acksRx a (tr.take i) r t = true) ∨ D r

def FinishedAckOkWith (D : Rx → Prop) (a : Agreed) (tr : List Event) : Prop :=
  ∀ i r, tr[i]? = some (.received r) → needsAck a (tr.take i) r = true →
    (∃ k t, i < k ∧ tr[k]? = some (.sent t) ∧
      (t.t < r.t + ackDelayMs ∨ D r) ∧
      acksRx a (tr.take i) r t = true) ∨
    (∃ k e, i < k ∧ tr[k]? = some e ∧
      (e.time < r.t + ackDelayMs ∨ D r) ∧
      ended (tr.take (k + 1)) = true)

theorem ackDeadlinesOkWith_snoc_noRx {D : Rx → Prop} {e : Event} (hne : e.rx? = none)
    (a : Agreed) (p : List Event)
    (hdead : AckDeadlinesOkWith D a p)
    (hfresh : ∀ i r, p[i]? = some (.received r) → needsAck a (p.take i) r = true →
      r.t + ackDelayMs ≤ e.time →
      (∃ k tx, i < k ∧ k < p.length ∧ p[k]? = some (.sent tx) ∧ tx.t < r.t + ackDelayMs ∧
        acksRx a (p.take i) r tx = true) ∨ D r) :
    AckDeadlinesOkWith D a (p ++ [e]) := by
  intro i j r hij hi hn ⟨ej, hj, hge⟩
  have hlti : i < p.length := by
    have h1 := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_append, List.length_singleton] at h1
    by_contra hgei
    have heq : i = p.length := by omega
    subst heq
    rw [List.getElem?_append_right (Nat.le_refl _)] at hi
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi; simp [Event.rx?] at hne
  rw [List.getElem?_append_left hlti] at hi
  rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hn ⊢
  by_cases hjlt : j < p.length
  · rw [List.getElem?_append_left hjlt] at hj
    rcases hdead i j r hij hi hn ⟨ej, hj, hge⟩ with ⟨k, tx, hik, hkj, hk, htk, hacks⟩ | hd
    · exact Or.inl ⟨k, tx, hik, hkj, by rw [List.getElem?_append_left (by omega)]; exact hk, htk, hacks⟩
    · exact Or.inr hd
  · have hjeq : j = p.length := by
      have h1 := (List.getElem?_eq_some_iff.mp hj).1
      simp only [List.length_append, List.length_singleton] at h1
      omega
    subst hjeq
    rw [List.getElem?_append_right (Nat.le_refl _)] at hj
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    rcases hfresh i r hi hn hge with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hd
    · exact Or.inl ⟨k, tx, hik, hkl, by rw [List.getElem?_append_left hkl]; exact hk, htk, hacks⟩
    · exact Or.inr hd

theorem finishedAckOkWith_snoc_closed {D : Rx → Prop} (a : Agreed) (p : List Event)
    (t : Nat) (c : CloseCause)
    (hfresh : ∀ i r, p[i]? = some (.received r) → needsAck a (p.take i) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, i < k ∧ k < p.length ∧ p[k]? = some (.sent tx) ∧ tx.t < r.t + ackDelayMs ∧
        acksRx a (p.take i) r tx = true) ∨ D r) :
    FinishedAckOkWith D a (p ++ [.closed t c]) := by
  intro i r hi hn
  have hlti : i < p.length := by
    have h1 := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_append, List.length_singleton] at h1
    by_contra hge
    have heq : i = p.length := by omega
    subst heq; simp at hi
  rw [List.getElem?_append_left hlti] at hi
  rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hn ⊢
  have hend' : ended (p ++ [.closed t c]) = true := by rw [ended_append]; simp
  by_cases hle : r.t + ackDelayMs ≤ t
  · rcases hfresh i r hi hn hle with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hd
    · exact Or.inl ⟨k, tx, hik, by rw [List.getElem?_append_left hkl]; exact hk, Or.inl htk, hacks⟩
    · refine Or.inr ⟨p.length, .closed t c, hlti, by simp, Or.inr hd, ?_⟩
      have hlen : (p ++ [Event.closed t c]).length = p.length + 1 := by simp
      rw [List.take_of_length_le (by omega)]; exact hend'
  · refine Or.inr ⟨p.length, .closed t c, hlti, by simp, Or.inl (by simp [Event.time]; omega), ?_⟩
    have hlen : (p ++ [Event.closed t c]).length = p.length + 1 := by simp
    rw [List.take_of_length_le (by omega)]; exact hend'

/-! ## Draining owed `<RST>` replies with `abortRstTx` until `pendingAbort = true` -/

/-- Each suffix entry produced by `endpoint_reclaim_finish` is `Own`, timed at `t`,
valid under `Ev.Ok net`, and fits `p` (`TagOk`). -/
def ValidFinishEntry (net : Network) (p : Lookup.Pair Address) (t : Nat) (e : Entry Message) : Prop :=
  (Ev.entry e).below = [] ∧
  (Ev.entry e).above = [] ∧
  e.time = t ∧
  (Ev.entry e).Ok net ∧
  (∀ x m, e = .sent x m →
    x.seg.header.srcPort = p.localSocket.port ∧
    x.seg.header.dstPort = p.remoteSocket.port ∧
    m.localAddress = p.localSocket.address ∧
    x.seg.header.flags.rst = true ∧
    x.seg.isSyn = false) ∧
  ((∃ t0, e = .reclaimed t0) ∨ (∃ tx m, e = .sent tx m) ∨
   (∃ t0 cl, e = .wire (.closed t0 cl)) ∨ (∃ t0 r, e = .report t0 r))

private theorem abortRst_drain_owed {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {p : Lookup.Pair Address}
    {D : Rx → Prop} {a : Agreed} {reopened : Bool} {t : Nat}
    (n : Nat) :
    ∀ (tr : List (Entry Message)),
      (owedReplies a (proj tr)).length ≤ n →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened →
      NoPendingEndpointObligations cfg a tr reopened →
      AckDeadlinesOkWith D a (proj tr) →
      ended (proj tr) = false →
      awaitingRstClose (proj tr) = false →
      pendingAbort a (proj tr) = false →
      abortMayRst a (proj tr) = true →
      (∀ y ∈ tr, y.time ≤ t) →
      (∀ ep ∈ (proj tr).filterMap (fun e => match e with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
        | _ => none), ep = (p.localSocket.port, p.remoteSocket.port)) →
      (∀ y ∈ tr,
        (∀ s m, y = Entry.sent s m → m.localAddress = p.localSocket.address) ∧
        (∀ x m, y = Entry.received x m → m.localAddress = p.localSocket.address)) →
      (∃ j < tr.length, ∃ t', tr[j]? = some (Entry.reclaimed t') ∧
        ∀ i ti ic, tr[i]? = some (Entry.icmp ti ic) → i < j) →
      (∀ i r, (proj tr)[i]? = some (.received r) → needsAck a ((proj tr).take i) r = true →
        r.t + ackDelayMs ≤ t →
        (∃ k tx, i < k ∧ k < (proj tr).length ∧ (proj tr)[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx a ((proj tr).take i) r tx = true) ∨ D r) →
      ∃ rsts : List (Entry Message),
        (∀ e ∈ rsts, ValidFinishEntry net p t e) ∧
        EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ rsts) reopened ∧
        NoPendingEndpointObligations cfg a (tr ++ rsts) reopened ∧
        AckDeadlinesOkWith D a (proj (tr ++ rsts)) ∧
        ended (proj (tr ++ rsts)) = false ∧
        awaitingRstClose (proj (tr ++ rsts)) = false ∧
        pendingAbort a (proj (tr ++ rsts)) = true ∧
        lastAck a (proj (tr ++ rsts)) = false ∧
        timeWait a (proj (tr ++ rsts)) = false ∧
        (∀ y ∈ tr ++ rsts, y.time ≤ t) ∧
        (∀ y ∈ tr ++ rsts,
          (∀ s m, y = Entry.sent s m → m.localAddress = p.localSocket.address) ∧
          (∀ x m, y = Entry.received x m → m.localAddress = p.localSocket.address)) ∧
        (∃ j < (tr ++ rsts).length, ∃ t', (tr ++ rsts)[j]? = some (Entry.reclaimed t') ∧
          ∀ i ti ic, (tr ++ rsts)[i]? = some (Entry.icmp ti ic) → i < j) ∧
        (∀ i r, (proj (tr ++ rsts))[i]? = some (.received r) →
          needsAck a ((proj (tr ++ rsts)).take i) r = true →
          r.t + ackDelayMs ≤ t →
          (∃ k tx, i < k ∧ k < (proj (tr ++ rsts)).length ∧
            (proj (tr ++ rsts))[k]? = some (.sent tx) ∧
            tx.t < r.t + ackDelayMs ∧ acksRx a ((proj (tr ++ rsts)).take i) r tx = true) ∨ D r) := by
  induction n with
  | zero =>
    intro tr hlen htr hnp hdead hend haw hpa hab htime hports hloc hrec hfresh
    have howed_nil : owedReplies a (proj tr) = [] := List.eq_nil_of_length_eq_zero (by omega)
    let tx := abortRstTx net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t
    let more := abortRstMore cfg p.localSocket.address tr
    have hseg := abortRstTx_seg net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t
    change tx.seg.header.flags = _ ∧ tx.seg.options = [] ∧ tx.seg.data = [] ∧
      tx.seg.header.window = 0 ∧ tx.seg.header.srcPort = p.localSocket.port ∧
      tx.seg.header.dstPort = p.remoteSocket.port ∧
      tx.seg.header.seq = (sndState a (proj tr)).nxt ∧ tx.seg.header.ack = 0 at hseg
    obtain ⟨hf, _, _, _, hsp, hdp, _, _⟩ := hseg
    have hrst : tx.seg.header.flags.rst = true := by rw [hf]
    have hsyn : tx.seg.isSyn = false := by simp [Segment.isSyn, hf]
    have hproj1 : proj (tr ++ [.sent tx more]) = proj tr ++ [.sent tx] := by
      rw [proj_append]; rfl
    have htime_p : ∀ last, (proj tr).getLast? = some last → last.time ≤ t := by
      intro last hl
      have hmem := List.mem_of_getLast? hl
      obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp hmem
      have hle := htime ent hent
      cases ent with
      | wire _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | sent _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | received _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | user _ c =>
        cases c with
        | close => simp [Entry.event?] at hev; subst hev; exact hle
        | _ => simp [Entry.event?] at hev
      | _ => simp [Entry.event?] at hev
    have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [.sent tx more])) := by
      rw [hproj1]
      exact validTraceUntimed_snoc_abortRst htr.2.2.2.2.1 hend haw hpa hab hports htime_p
    have hsync : synced a (proj tr) = true := by
      unfold abortMayRst at hab; simp only [Bool.and_eq_true] at hab; exact hab.1.1.1
    have htr' : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.sent tx more]) reopened :=
      endpointTraceUntimed_snoc_reclaimStep (Or.inr (Or.inl rfl)) htr hnp hend htime hvalid'
        hloc (fun i t0 c l hi hl _ => open_loc_of_synced htr hloc hsync i t0 c l hi hl)
        (fun _ => hrec) (fun _ => hrst)
    have hnp' : NoPendingEndpointObligations cfg a (tr ++ [.sent tx more]) reopened :=
      noPending_snoc_nonClosed hnp rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
    have hdead' : AckDeadlinesOkWith D a (proj (tr ++ [.sent tx more])) := by
      rw [hproj1]; exact ackDeadlinesOkWith_snoc_noRx (e := .sent tx) rfl a (proj tr) hdead hfresh
    have hab_parts : lastAck a (proj tr) = false ∧ timeWait a (proj tr) = false := by
      unfold abortMayRst at hab; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hab
      exact ⟨hab.1.2, hab.2⟩
    refine ⟨[.sent tx more], ?_, htr', hnp', hdead', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; simp only [List.mem_singleton] at he; subst he
      exact ⟨rfl, rfl, rfl, trivial, (fun x m hx => by cases hx; exact ⟨hsp, hdp, rfl, hrst, hsyn⟩),
        Or.inr (Or.inl ⟨tx, more, rfl⟩)⟩
    · rw [hproj1, ended_snoc_sent haw]; exact hend
    · rw [hproj1]; exact awaitingRstClose_snoc_sent _ _
    · rw [hproj1]; unfold pendingAbort
      simp [hrst, howed_nil]
    · rw [hproj1, lastAck_snoc_rst hrst]; exact hab_parts.1
    · rw [hproj1, timeWait_snoc_rst hrst]; exact hab_parts.2
    · intro y hy; rcases List.mem_append.mp hy with hy | hy
      · exact htime y hy
      · simp only [List.mem_singleton] at hy; subst hy; exact Nat.le_refl _
    · intro y hy; rcases List.mem_append.mp hy with hy | hy
      · exact hloc y hy
      · simp only [List.mem_singleton] at hy; subst hy
        exact ⟨(fun s m h => by cases h; rfl), (fun x m h => by cases h)⟩
    · obtain ⟨j, hjl, t', hj, hij⟩ := hrec
      refine ⟨j, by simp; omega, t', by rw [getElem?_snoc_lt hjl]; exact hj, fun i ti ic hi => ?_⟩
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
      exact hij i ti ic hi'
    · intro i r hi hn hle
      rw [hproj1] at hi hn ⊢
      have hlti : i < (proj tr).length := by
        have h1 := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at h1
        by_contra hge
        have heq : i = (proj tr).length := by omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi
      rw [List.getElem?_append_left hlti] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hn ⊢
      rcases hfresh i r hi hn hle with ⟨k, tx0, hik, hkl, hk, htk, hacks⟩ | hd
      · exact Or.inl ⟨k, tx0, hik, by simp; omega, by rw [List.getElem?_append_left hkl]; exact hk, htk, hacks⟩
      · exact Or.inr hd
  | succ n ih =>
    intro tr hlen htr hnp hdead hend haw hpa hab htime hports hloc hrec hfresh
    let tx := abortRstTx net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t
    let more := abortRstMore cfg p.localSocket.address tr
    have hseg := abortRstTx_seg net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t
    change tx.seg.header.flags = _ ∧ tx.seg.options = [] ∧ tx.seg.data = [] ∧
      tx.seg.header.window = 0 ∧ tx.seg.header.srcPort = p.localSocket.port ∧
      tx.seg.header.dstPort = p.remoteSocket.port ∧
      tx.seg.header.seq = (sndState a (proj tr)).nxt ∧ tx.seg.header.ack = 0 at hseg
    obtain ⟨hf, _, _, _, hsp, hdp, _, _⟩ := hseg
    have hrst : tx.seg.header.flags.rst = true := by rw [hf]
    have hsyn : tx.seg.isSyn = false := by simp [Segment.isSyn, hf]
    have hproj1 : proj (tr ++ [.sent tx more]) = proj tr ++ [.sent tx] := by
      rw [proj_append]; rfl
    have htime_p : ∀ last, (proj tr).getLast? = some last → last.time ≤ t := by
      intro last hl
      have hmem := List.mem_of_getLast? hl
      obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp hmem
      have hle := htime ent hent
      cases ent with
      | wire _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | sent _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | received _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | user _ c =>
        cases c with
        | close => simp [Entry.event?] at hev; subst hev; exact hle
        | _ => simp [Entry.event?] at hev
      | _ => simp [Entry.event?] at hev
    have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [.sent tx more])) := by
      rw [hproj1]
      exact validTraceUntimed_snoc_abortRst htr.2.2.2.2.1 hend haw hpa hab hports htime_p
    have hsync : synced a (proj tr) = true := by
      unfold abortMayRst at hab; simp only [Bool.and_eq_true] at hab; exact hab.1.1.1
    have htr1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.sent tx more]) reopened :=
      endpointTraceUntimed_snoc_reclaimStep (Or.inr (Or.inl rfl)) htr hnp hend htime hvalid'
        hloc (fun i t0 c l hi hl _ => open_loc_of_synced htr hloc hsync i t0 c l hi hl)
        (fun _ => hrec) (fun _ => hrst)
    have hnp1 : NoPendingEndpointObligations cfg a (tr ++ [.sent tx more]) reopened :=
      noPending_snoc_nonClosed hnp rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
    have hdead1 : AckDeadlinesOkWith D a (proj (tr ++ [.sent tx more])) := by
      rw [hproj1]; exact ackDeadlinesOkWith_snoc_noRx (e := .sent tx) rfl a (proj tr) hdead hfresh
    have hend1 : ended (proj (tr ++ [.sent tx more])) = false := by
      rw [hproj1, ended_snoc_sent haw]; exact hend
    have haw1 : awaitingRstClose (proj (tr ++ [.sent tx more])) = false := by
      rw [hproj1]; exact awaitingRstClose_snoc_sent _ _
    have hab1 : abortMayRst a (proj (tr ++ [.sent tx more])) = true := by
      rw [hproj1, abortMayRst_snoc_rst hrst hsyn]; exact hab
    have htime1 : ∀ y ∈ tr ++ [Entry.sent tx more], y.time ≤ t := by
      intro y hy; rcases List.mem_append.mp hy with hy | hy
      · exact htime y hy
      · simp only [List.mem_singleton] at hy; subst hy; exact Nat.le_refl _
    have hports1 : ∀ ep ∈ (proj (tr ++ [.sent tx more])).filterMap (fun e => match e with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
        | _ => none), ep = (p.localSocket.port, p.remoteSocket.port) := by
      intro ep hep
      rw [hproj1, List.filterMap_append] at hep
      rcases List.mem_append.mp hep with hep | hep
      · exact hports ep hep
      · simp only [List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hep
        rw [hep, hsp, hdp]
    have hloc1 : ∀ y ∈ tr ++ [Entry.sent tx more],
        (∀ s m, y = Entry.sent s m → m.localAddress = p.localSocket.address) ∧
        (∀ x m, y = Entry.received x m → m.localAddress = p.localSocket.address) := by
      intro y hy; rcases List.mem_append.mp hy with hy | hy
      · exact hloc y hy
      · simp only [List.mem_singleton] at hy; subst hy
        exact ⟨(fun s m h => by cases h; rfl), (fun x m h => by cases h)⟩
    have hrec1 : ∃ j < (tr ++ [Entry.sent tx more]).length, ∃ t',
        (tr ++ [Entry.sent tx more])[j]? = some (Entry.reclaimed t') ∧
        ∀ i ti ic, (tr ++ [Entry.sent tx more])[i]? = some (Entry.icmp ti ic) → i < j := by
      obtain ⟨j, hjl, t', hj, hij⟩ := hrec
      refine ⟨j, by simp; omega, t', by rw [getElem?_snoc_lt hjl]; exact hj, fun i ti ic hi => ?_⟩
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
      exact hij i ti ic hi'
    have hfresh1 : ∀ i r, (proj (tr ++ [.sent tx more]))[i]? = some (.received r) →
        needsAck a ((proj (tr ++ [.sent tx more])).take i) r = true →
        r.t + ackDelayMs ≤ t →
        (∃ k tx0, i < k ∧ k < (proj (tr ++ [.sent tx more])).length ∧
          (proj (tr ++ [.sent tx more]))[k]? = some (.sent tx0) ∧
          tx0.t < r.t + ackDelayMs ∧ acksRx a ((proj (tr ++ [.sent tx more])).take i) r tx0 = true) ∨ D r := by
      intro i r hi hn hle
      rw [hproj1] at hi hn ⊢
      have hlti : i < (proj tr).length := by
        have h1 := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at h1
        by_contra hge
        have heq : i = (proj tr).length := by omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi
      rw [List.getElem?_append_left hlti] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hn ⊢
      rcases hfresh i r hi hn hle with ⟨k, tx0, hik, hkl, hk, htk, hacks⟩ | hd
      · exact Or.inl ⟨k, tx0, hik, by simp; omega, by rw [List.getElem?_append_left hkl]; exact hk, htk, hacks⟩
      · exact Or.inr hd
    have hvfe1 : ValidFinishEntry (Message := Message) net p t (.sent tx more) :=
      ⟨rfl, rfl, rfl, trivial, (fun x m hx => by cases hx; exact ⟨hsp, hdp, rfl, hrst, hsyn⟩),
        Or.inr (Or.inl ⟨tx, more, rfl⟩)⟩
    by_cases hpa1 : pendingAbort a (proj (tr ++ [.sent tx more])) = true
    · have hab_parts : lastAck a (proj (tr ++ [.sent tx more])) = false ∧
          timeWait a (proj (tr ++ [.sent tx more])) = false := by
        unfold abortMayRst at hab1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hab1
        exact ⟨hab1.1.2, hab1.2⟩
      exact ⟨[.sent tx more], fun e he => by simp at he; subst he; exact hvfe1,
        htr1, hnp1, hdead1, hend1, haw1, hpa1, hab_parts.1, hab_parts.2,
        htime1, hloc1, hrec1, hfresh1⟩
    · have hpa1_f : pendingAbort a (proj (tr ++ [.sent tx more])) = false :=
        Bool.eq_false_iff.mpr hpa1
      have hlen1 : (owedReplies a (proj (tr ++ [.sent tx more]))).length ≤ n := by
        rw [hproj1] at hpa1_f ⊢
        unfold pendingAbort at hpa1_f
        have hdl : (proj tr ++ [Event.sent tx]).dropLast = proj tr := by simp
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton, hdl] at hpa1_f
        simp only [hrst, Bool.true_and, Bool.not_eq_false'] at hpa1_f
        unfold owedReplies at hlen hpa1_f ⊢
        rw [withPrefix_append, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, owedStep]
        cases how : (withPrefix (proj tr)).foldl (owedStep a) [] with
        | nil => rw [how] at hpa1_f; cases hpa1_f
        | cons r rest =>
          rw [how] at hlen
          have hrem_len : ∀ (xs o' : List Reply), removeAnsweredRst tx.seg xs = some o' →
              o'.length + 1 = xs.length := by
            intro xs
            induction xs with
            | nil => intro o' h; cases h
            | cons hd tl ih_r =>
              intro o' h
              cases hd with
              | rst orig =>
                unfold removeAnsweredRst at h
                split at h
                · cases h; rfl
                · cases h1 : removeAnsweredRst tx.seg tl with
                  | none => rw [h1] at h; cases h
                  | some tl' =>
                    rw [h1] at h; cases h; simp [ih_r tl' h1]
              | ack _ | ackData | synAck =>
                unfold removeAnsweredRst at h
                cases h1 : removeAnsweredRst tx.seg tl with
                | none => rw [h1] at h; cases h
                | some tl' =>
                  rw [h1] at h; cases h; simp [ih_r tl' h1]
          have hfl : (rest.filter (fun q => !q.isAck)).length ≤ rest.length := List.length_filter_le _ _
          cases hr : r.isAck <;> simp only [hr, hrst, Bool.false_eq_true, ↓reduceIte] <;>
            cases hrm : removeAnsweredRst tx.seg (r :: rest) with
            | none => dsimp only; simp only [List.length_cons] at hlen; omega
            | some o' =>
              dsimp only
              have ho' := hrem_len (r :: rest) o' hrm
              simp only [List.length_cons] at hlen ho'; omega
      obtain ⟨rsts2, hvf2, htr2, hnp2, hdead2, hend2, haw2, hpa2, hla2, htw2,
              htime2, hloc2, hrec2, hfresh2⟩ :=
        ih (tr ++ [Entry.sent tx more]) hlen1 htr1 hnp1 hdead1 hend1 haw1 hpa1_f hab1
          htime1 hports1 hloc1 hrec1 hfresh1
      refine ⟨.sent tx more :: rsts2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he; rcases List.mem_cons.mp he with rfl | hmem
        · exact hvfe1
        · exact hvf2 e hmem
      · simpa [List.append_assoc] using htr2
      · simpa [List.append_assoc] using hnp2
      · simpa [List.append_assoc] using hdead2
      · simpa [List.append_assoc] using hend2
      · simpa [List.append_assoc] using haw2
      · simpa [List.append_assoc] using hpa2
      · simpa [List.append_assoc] using hla2
      · simpa [List.append_assoc] using htw2
      · simpa [List.append_assoc] using htime2
      · simpa [List.append_assoc] using hloc2
      · simpa [List.append_assoc] using hrec2
      · simpa [List.append_assoc] using hfresh2

/-! ## Master endpoint finish theorem (`endpoint_reclaim_finish_with`) -/

/-- Helper: finish via `.wire (.closed t c)` + `.report t .closedNormally` for
`c ∈ {.finished, .timeWaitDone}`. -/
private theorem finish_closed_normal {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {p : Lookup.Pair Address}
    {D : Rx → Prop} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool} {t : Nat} {c : CloseCause}
    (hc : c = .finished ∨ c = .timeWaitDone)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (hdead : AckDeadlinesOkWith D a (proj tr))
    (hend : ended (proj tr) = false)
    (haw : awaitingRstClose (proj tr) = false)
    (hpa : pendingAbort a (proj tr) = false)
    (hla : lastAck a (proj tr) = true → ourFinAcked a (proj tr) = true → c = .finished)
    (htw : timeWait a (proj tr) = true → twAnchor a (proj tr) + 2 * mslMs ≤ t → c = .timeWaitDone)
    (hclose : CloseOk a (proj tr) t c)
    (hab_call : tr.any Entry.abortCall = false)
    (htime : ∀ y ∈ tr, y.time ≤ t)
    (hloc : ∀ y ∈ tr,
      (∀ s m, y = Entry.sent s m → m.localAddress = p.localSocket.address) ∧
      (∀ x m, y = Entry.received x m → m.localAddress = p.localSocket.address))
    (hfresh : ∀ i r, (proj tr)[i]? = some (.received r) → needsAck a ((proj tr).take i) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, i < k ∧ k < (proj tr).length ∧ (proj tr)[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a ((proj tr).take i) r tx = true) ∨ D r) :
    ∃ suf : List (Entry Message),
      (∀ e ∈ suf, ValidFinishEntry net p t e) ∧
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ suf) reopened ∧
      AckDeadlinesOkWith D a (proj (tr ++ suf)) ∧
      owedReplies a (proj (tr ++ suf)) = [] ∧
      pendingAbort a (proj (tr ++ suf)) = false ∧
      FinishedAckOkWith D a (proj (tr ++ suf)) ∧
      NoPendingEndpointObligations cfg a (tr ++ suf) reopened ∧
      ended (proj (tr ++ suf)) = true ∧
      (proj (tr ++ suf)).getLast? = some (.closed t c) := by
  have hproj1 : proj (tr ++ [.wire (.closed t c)]) = proj tr ++ [.closed t c] := by
    rw [proj_append]; rfl
  have hproj2 : proj (tr ++ [.wire (.closed t c), .report t .closedNormally]) = proj tr ++ [.closed t c] := by
    rw [proj_append]; rfl
  have htime_p : ∀ last, (proj tr).getLast? = some last → last.time ≤ t := by
    intro last hl
    obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp (List.mem_of_getLast? hl)
    have hle := htime ent hent
    cases ent with
    | wire _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
    | sent _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
    | received _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
    | user _ c =>
      cases c with
      | close => simp [Entry.event?] at hev; subst hev; exact hle
      | _ => simp [Entry.event?] at hev
    | _ => simp [Entry.event?] at hev
  have hvalid1 : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [.wire (.closed t c)])) := by
    rw [hproj1]
    exact validTraceUntimed_snoc_closed htr.2.2.2.2.1 hend haw
      (fun h => by rw [hpa] at h; cases h) hla htw hclose htime_p
  have htr1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.wire (.closed t c)]) reopened :=
    endpointTraceUntimed_snoc_reclaimStep
      (Or.inr (Or.inr ⟨c, rfl, by rcases hc with rfl | rfl <;> simp⟩))
      htr hnp hend htime hvalid1 hloc
      (fun _ _ _ _ _ _ h => by rcases h with ⟨_, _, h⟩; cases h)
      (fun h => by
        rcases h with ⟨_, _, h⟩ | h
        · cases h
        · cases h; rcases hc with hc | hc <;> cases hc)
      (fun h => by rw [hab_call] at h; cases h)
  have htr2 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      ((tr ++ [.wire (.closed t c)]) ++ [.report t .closedNormally]) reopened := by
    apply endpointTraceUntimed_snoc_nonWireReact (Or.inr (Or.inr ⟨t, .closedNormally, rfl⟩)) htr1
    · intro y hy; rcases List.mem_append.mp hy with hy | hy
      · exact htime y hy
      · simp only [List.mem_singleton] at hy; subst hy; exact Nat.le_refl _
    · intro i hi_eq
      have heqi : i = tr.length := by simp at hi_eq; omega
      subst heqi
      refine ⟨fun x m hi _ => by simp at hi, fun t0 c0 hi _ => ⟨t, rfl⟩⟩
    · intro i t0 ic hi_eq hi; have heqi : i = tr.length := by simp at hi_eq; omega
      subst heqi; simp at hi
    · intro i t0 hi_eq hi; have heqi : i = tr.length := by simp at hi_eq; omega
      subst heqi; simp at hi
    · intro i t0 hi hlive hph
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hlive hph ⊢
      obtain ⟨ha, hb⟩ := hnp.2.2.2.2.1 i t0 hi' hlive hph
      exact ⟨by simp; omega, fun hq => by have := hb hq; simp; omega⟩
    · intro i t0 hi hexp
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      have := hnp.2.2.2.2.2.2.2.2.2.2.1 i t0 hi' hexp; simp; omega
    · intro i t0 hi_eq hi; have heqi : i = tr.length := by simp at hi_eq; omega
      subst heqi; simp at hi; rcases hc with rfl | rfl <;> cases hi.2
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ _ _ h; cases h
    · intro t0 rep h; cases h
      refine ⟨tr.length, t, c, ?_, by simp, hc⟩
      have hlen : (tr ++ [Entry.wire (Event.closed t c)]).length = tr.length + 1 := by simp
      rw [hlen]
      exact inResponse_next _ _
  have htr2' : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.wire (.closed t c), .report t .closedNormally]) reopened := by
    simpa [List.append_assoc] using htr2
  have hdead2 : AckDeadlinesOkWith D a (proj (tr ++ [.wire (.closed t c), .report t .closedNormally])) := by
    rw [hproj2]; exact ackDeadlinesOkWith_snoc_noRx (e := .closed t c) rfl a (proj tr) hdead hfresh
  have hfinAck2 : FinishedAckOkWith D a (proj (tr ++ [.wire (.closed t c), .report t .closedNormally])) := by
    rw [hproj2]; exact finishedAckOkWith_snoc_closed a (proj tr) t c hfresh
  have hend2 : ended (proj (tr ++ [.wire (.closed t c), .report t .closedNormally])) = true := by
    rw [hproj2, ended_append]; simp
  refine ⟨[.wire (.closed t c), .report t .closedNormally], ?_, htr2', hdead2,
    by rw [hproj2, owedReplies_append]; rfl, by rw [hproj2]; simp [pendingAbort],
    hfinAck2, noPending_snoc_closed_normal hc hnp, hend2, by rw [hproj2]; simp⟩
  intro e he; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨rfl, rfl, rfl, trivial, (fun _ _ h => by cases h), Or.inr (Or.inr (Or.inl ⟨t, c, rfl⟩))⟩
  · exact ⟨rfl, rfl, rfl, trivial, (fun _ _ h => by cases h), Or.inr (Or.inr (Or.inr ⟨t, .closedNormally, rfl⟩))⟩

theorem endpoint_reclaim_finish_with {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {p : Lookup.Pair Address}
    {D : Rx → Prop} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool} {t : Nat}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (hdead : AckDeadlinesOkWith D a (proj tr))
    (hend : ended (proj tr) = false)
    (haw : awaitingRstClose (proj tr) = false)
    (hpa : pendingAbort a (proj tr) = false)
    (hab_compat : tr.any Entry.abortCall = true →
      ¬ (lastAck a (proj tr) = true ∧ ourFinAcked a (proj tr) = true) ∧
      ¬ (timeWait a (proj tr) = true ∧ twAnchor a (proj tr) + 2 * mslMs ≤ t))
    (htime : ∀ y ∈ tr, y.time ≤ t)
    (hports : ∀ ep ∈ (proj tr).filterMap (fun e => match e with
      | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), ep = (p.localSocket.port, p.remoteSocket.port))
    (hloc : ∀ y ∈ tr,
      (∀ s m, y = Entry.sent s m → m.localAddress = p.localSocket.address) ∧
      (∀ x m, y = Entry.received x m → m.localAddress = p.localSocket.address))
    (hfresh : ∀ i r, (proj tr)[i]? = some (.received r) → needsAck a ((proj tr).take i) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, i < k ∧ k < (proj tr).length ∧ (proj tr)[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a ((proj tr).take i) r tx = true) ∨ D r) :
    ∃ suf : List (Entry Message), ∃ c : CloseCause,
      c ≠ .toListenTimeout ∧
      (∀ e ∈ suf, ValidFinishEntry net p t e) ∧
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ suf) reopened ∧
      AckDeadlinesOkWith D a (proj (tr ++ suf)) ∧
      owedReplies a (proj (tr ++ suf)) = [] ∧
      pendingAbort a (proj (tr ++ suf)) = false ∧
      FinishedAckOkWith D a (proj (tr ++ suf)) ∧
      NoPendingEndpointObligations cfg a (tr ++ suf) reopened ∧
      ended (proj (tr ++ suf)) = true ∧
      (proj (tr ++ suf)).getLast? = some (.closed t c) := by
  by_cases h1 : lastAck a (proj tr) = true ∧ ourFinAcked a (proj tr) = true
  · obtain ⟨suf, hvf, htr', hdead', how', hpa', hfinAck', hnp', hend', hlast⟩ :=
      finish_closed_normal (c := .finished) (Or.inl rfl) htr hnp hdead hend haw hpa
        (fun _ _ => rfl)
        (fun htw _ => by
          unfold lastAck at h1; unfold timeWait at htw
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 htw
          rw [htw.1.1] at h1; cases h1.1.1.1)
        h1 (Bool.eq_false_iff.mpr fun ha => (hab_compat ha).1 h1) htime hloc hfresh
    exact ⟨suf, .finished, by decide, hvf, htr', hdead', how', hpa', hfinAck', hnp', hend', hlast⟩
  · by_cases h2 : timeWait a (proj tr) = true ∧ twAnchor a (proj tr) + 2 * mslMs ≤ t
    · obtain ⟨suf, hvf, htr', hdead', how', hpa', hfinAck', hnp', hend', hlast⟩ :=
        finish_closed_normal (c := .timeWaitDone) (Or.inr rfl) htr hnp hdead hend haw hpa
          (fun hla hoa => absurd ⟨hla, hoa⟩ h1)
          (fun _ _ => rfl)
          h2 (Bool.eq_false_iff.mpr fun ha => (hab_compat ha).2 h2) htime hloc hfresh
      exact ⟨suf, .timeWaitDone, by decide, hvf, htr', hdead', how', hpa', hfinAck', hnp', hend', hlast⟩
    · have hproj_rec : proj (tr ++ [Entry.reclaimed t]) = proj tr := by
        rw [proj_append]; simp [proj, Entry.event?]
      have htr_rec : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [Entry.reclaimed t]) reopened :=
        endpointTraceUntimed_snoc_reclaimStep (Or.inl rfl) htr hnp hend htime
          (by rw [hproj_rec]; exact htr.2.2.2.2.1) hloc
          (fun _ _ _ _ _ _ h => by rcases h with ⟨_, _, h⟩; cases h)
          (fun h => by rcases h with ⟨_, _, h⟩ | h <;> cases h)
          (fun _ => trivial)
      have hnp_rec : NoPendingEndpointObligations cfg a (tr ++ [Entry.reclaimed t]) reopened :=
        noPending_snoc_nonClosed hnp rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
      have htime_rec : ∀ y ∈ tr ++ [Entry.reclaimed t], y.time ≤ t := by
        intro y hy; rcases List.mem_append.mp hy with hy | hy
        · exact htime y hy
        · simp only [List.mem_singleton] at hy; subst hy; exact Nat.le_refl _
      have hloc_rec : ∀ y ∈ tr ++ [Entry.reclaimed t],
          (∀ s m, y = Entry.sent s m → m.localAddress = p.localSocket.address) ∧
          (∀ x m, y = Entry.received x m → m.localAddress = p.localSocket.address) := by
        intro y hy; rcases List.mem_append.mp hy with hy | hy
        · exact hloc y hy
        · simp only [List.mem_singleton] at hy; subst hy
          exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      have hrec_after : ∃ j < (tr ++ [Entry.reclaimed t]).length, ∃ t',
          (tr ++ [Entry.reclaimed t])[j]? = some (Entry.reclaimed t') ∧
          ∀ i ti ic, (tr ++ [Entry.reclaimed t])[i]? = some (Entry.icmp ti ic) → i < j := by
        refine ⟨tr.length, by simp, t, by simp, fun i ti ic hi => ?_⟩
        exact (lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)).1
      cases hab : abortMayRst a (proj tr) with
      | false =>
        let tr1 := tr ++ [Entry.reclaimed t]
        have hproj_cl : proj (tr1 ++ [.wire (.closed t .abort)]) = proj tr ++ [.closed t .abort] := by
          rw [proj_append, hproj_rec]; rfl
        have htime_p : ∀ last, (proj tr).getLast? = some last → last.time ≤ t := by
          intro last hl
          obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp (List.mem_of_getLast? hl)
          have hle := htime ent hent
          cases ent with
      | wire _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | sent _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | received _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | user _ c =>
        cases c with
        | close => simp [Entry.event?] at hev; subst hev; exact hle
        | _ => simp [Entry.event?] at hev
      | _ => simp [Entry.event?] at hev
        have hvalid_cl : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr1 ++ [.wire (.closed t .abort)])) := by
          rw [hproj_cl]
          exact validTraceUntimed_snoc_closed htr.2.2.2.2.1 hend haw
            (fun _ => rfl)
            (fun hla hoa => absurd ⟨hla, hoa⟩ h1)
            (fun htw hle => absurd ⟨htw, hle⟩ h2)
            (fun h => by rw [hab] at h; cases h) htime_p
        have htr_cl : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
            (tr1 ++ [.wire (.closed t .abort)]) reopened :=
          endpointTraceUntimed_snoc_reclaimStep (Or.inr (Or.inr ⟨.abort, rfl, Or.inl rfl⟩))
            htr_rec hnp_rec (by rw [hproj_rec]; exact hend) htime_rec hvalid_cl hloc_rec
            (fun _ _ _ _ _ _ h => by rcases h with ⟨_, _, h⟩; cases h)
            (fun _ => hrec_after)
            (fun _ => rfl)
        have htr_cl' : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
            (tr ++ [.reclaimed t, .wire (.closed t .abort)]) reopened := by
          simpa [tr1, List.append_assoc] using htr_cl
        have hproj_cl' : proj (tr ++ [.reclaimed t, .wire (.closed t .abort)]) = proj tr ++ [.closed t .abort] := by
          simpa [tr1, List.append_assoc] using hproj_cl
        have hend' : ended (proj (tr ++ [.reclaimed t, .wire (.closed t .abort)])) = true := by
          rw [hproj_cl', ended_append]; simp
        have hnp' : NoPendingEndpointObligations cfg a (tr ++ [.reclaimed t, .wire (.closed t .abort)]) reopened := by
          simpa [tr1, List.append_assoc] using noPending_snoc_closed_abort (t := t) hnp_rec
        refine ⟨[.reclaimed t, .wire (.closed t .abort)], .abort, by decide, ?_, htr_cl',
          by rw [hproj_cl']; exact ackDeadlinesOkWith_snoc_noRx (e := .closed t .abort) rfl a (proj tr) hdead hfresh,
          by rw [hproj_cl', owedReplies_append]; rfl,
          by rw [hproj_cl']; simp [pendingAbort],
          by rw [hproj_cl']; exact finishedAckOkWith_snoc_closed a (proj tr) t .abort hfresh,
          hnp', hend', by rw [hproj_cl']; simp⟩
        intro e he; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨rfl, rfl, rfl, trivial, (fun _ _ h => by cases h), Or.inl ⟨t, rfl⟩⟩
        · exact ⟨rfl, rfl, rfl, trivial, (fun _ _ h => by cases h), Or.inr (Or.inr (Or.inl ⟨t, .abort, rfl⟩))⟩
      | true =>
        let tr1 := tr ++ [Entry.reclaimed t]
        obtain ⟨rsts, hvf_r, htr_r, hnp_r, hdead_r, hend_r, haw_r, hpa_r, hla_r, htw_r,
                htime_r, hloc_r, hrec_r, hfresh_r⟩ :=
          abortRst_drain_owed (D := D) (owedReplies a (proj tr)).length tr1
            (by rw [hproj_rec])
            htr_rec hnp_rec (by rw [hproj_rec]; exact hdead)
            (by rw [hproj_rec]; exact hend) (by rw [hproj_rec]; exact haw)
            (by rw [hproj_rec]; exact hpa) (by rw [hproj_rec]; exact hab)
            htime_rec (by rw [hproj_rec]; exact hports) hloc_rec hrec_after
            (by rw [hproj_rec]; exact hfresh)
        let tr2 := tr1 ++ rsts
        have hproj_cl : proj (tr2 ++ [.wire (.closed t .abort)]) = proj tr2 ++ [.closed t .abort] := by
          rw [proj_append]; rfl
        have htime_p2 : ∀ last, (proj tr2).getLast? = some last → last.time ≤ t := by
          intro last hl
          obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp (List.mem_of_getLast? hl)
          have hle := htime_r ent hent
          cases ent with
      | wire _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | sent _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | received _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | user _ c =>
        cases c with
        | close => simp [Entry.event?] at hev; subst hev; exact hle
        | _ => simp [Entry.event?] at hev
      | _ => simp [Entry.event?] at hev
        have hvalid_cl : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr2 ++ [.wire (.closed t .abort)])) := by
          rw [hproj_cl]
          exact validTraceUntimed_snoc_closed htr_r.2.2.2.2.1 hend_r haw_r
            (fun _ => rfl) (fun h _ => by rw [hla_r] at h; cases h)
            (fun h _ => by rw [htw_r] at h; cases h) (fun _ => hpa_r) htime_p2
        have htr_cl : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
            (tr2 ++ [.wire (.closed t .abort)]) reopened :=
          endpointTraceUntimed_snoc_reclaimStep (Or.inr (Or.inr ⟨.abort, rfl, Or.inl rfl⟩))
            htr_r hnp_r hend_r htime_r hvalid_cl hloc_r
            (fun _ _ _ _ _ _ h => by rcases h with ⟨_, _, h⟩; cases h)
            (fun _ => hrec_r)
            (fun _ => rfl)
        let suf : List (Entry Message) := [.reclaimed t] ++ rsts ++ [.wire (.closed t .abort)]
        have heq_tr : tr ++ suf = tr2 ++ [.wire (.closed t .abort)] := by
          simp [suf, tr2, tr1, List.append_assoc]
        have hproj_cl' : proj (tr ++ suf) = proj tr2 ++ [.closed t .abort] := by
          rw [heq_tr, hproj_cl]
        have hend' : ended (proj (tr ++ suf)) = true := by
          rw [hproj_cl', ended_append]; simp
        have hnp' : NoPendingEndpointObligations cfg a (tr ++ suf) reopened := by
          rw [heq_tr]; exact noPending_snoc_closed_abort hnp_r
        refine ⟨suf, .abort, by decide, ?_, by rw [heq_tr]; exact htr_cl,
          by rw [hproj_cl']; exact ackDeadlinesOkWith_snoc_noRx (e := .closed t .abort) rfl a (proj tr2) hdead_r hfresh_r,
          by rw [hproj_cl', owedReplies_append]; rfl,
          by rw [hproj_cl']; simp [pendingAbort],
          by rw [hproj_cl']; exact finishedAckOkWith_snoc_closed a (proj tr2) t .abort hfresh_r,
          hnp', hend', by rw [hproj_cl']; simp⟩
        intro e he
        simp only [suf, List.mem_append, List.mem_singleton] at he
        rcases he with (rfl | hmem) | rfl
        · exact ⟨rfl, rfl, rfl, trivial, (fun _ _ h => by cases h), Or.inl ⟨t, rfl⟩⟩
        · exact hvf_r e hmem
        · exact ⟨rfl, rfl, rfl, trivial, (fun _ _ h => by cases h), Or.inr (Or.inr (Or.inl ⟨t, .abort, rfl⟩))⟩

#print axioms noPending_snoc_closed_abort
#print axioms noPending_snoc_closed_normal
#print axioms endpoint_reclaim_finish_with

end TcpLayerTopDataEndpointFinish
