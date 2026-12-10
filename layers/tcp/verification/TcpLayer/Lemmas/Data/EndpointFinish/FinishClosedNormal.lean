import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.EndpointFinish.ValidFinishEntry
import TcpLayer.Lemmas.Data.Reclaim.Core.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Data.Reclaim.EndpointTraceUntimedSnocReclaimStep
import TcpLayer.Lemmas.Data.Reclaim.NoPendingSnocNonClosed
import TcpLayer.Lemmas.Data.Rfc.React.Trace.EndpointTraceUntimedSnocNonWireReact
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Cookie.NoRebuilt

open TcpProtoSpec TcpProtoSpec.Progress TcpProtoSpec.ResetProgress TcpProtoSpec.WireRoundTrip
open TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataReclaimCore TcpLayerTopDataReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataEndpointFinish

variable {Message : Type}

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

theorem abortMayRst_snoc_rst {a : Agreed} {p : List Event} {tx : Tx}
    (hrst : tx.seg.header.flags.rst = true) (hsyn : tx.seg.isSyn = false) :
    abortMayRst a (p ++ [.sent tx]) = abortMayRst a p := by
  unfold abortMayRst synced closing lastAck timeWait ourFinAcked
  rw [phase_snoc_rst hrst hsyn, activeClose_snoc_rst hrst, peerFinSeq_snoc_sent,
    ourFinSeq_snoc_rst hrst, sndState_rst hrst]

theorem lastAck_snoc_rst {a : Agreed} {p : List Event} {tx : Tx}
    (hrst : tx.seg.header.flags.rst = true) :
    lastAck a (p ++ [.sent tx]) = lastAck a p := by
  unfold lastAck
  rw [activeClose_snoc_rst hrst, ourFinSeq_snoc_rst hrst, peerFinSeq_snoc_sent]

theorem timeWait_snoc_rst {a : Agreed} {p : List Event} {tx : Tx}
    (hrst : tx.seg.header.flags.rst = true) :
    timeWait a (p ++ [.sent tx]) = timeWait a p := by
  unfold timeWait ourFinAcked
  rw [activeClose_snoc_rst hrst, ourFinSeq_snoc_rst hrst, sndState_rst hrst, peerFinSeq_snoc_sent]

theorem awaitingRstClose_snoc_sent (p : List Event) (tx : Tx) :
    awaitingRstClose (p ++ [.sent tx]) = false := by
  unfold awaitingRstClose lastRxTx
  simp [List.filter_append]

theorem ended_snoc_sent {p : List Event} (haw : awaitingRstClose p = false) (tx : Tx) :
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

theorem open_loc_of_synced {cookie : Bool} {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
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
  have h1 := ((htr.open_ok.1 i t0 c hi).1 l hl).2.2 x m hmem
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

theorem noPending_snoc_closed_abort {cookie : Bool} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat}
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie)) :
    NoPendingEndpointObligations cfg a (tr ++ [.wire (.closed t .abort)]) reopened (cookie := cookie) := by
  have hnr : (Entry.wire (Event.closed t .abort) : Entry Message).isReaction = false := rfl
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x m hi hact
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
    have := h1 i x m hi' hact; simp; omega
  · intro i t0 c hi hc
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by
      intro h; cases h; rcases hc with hc | hc | hc <;> cases hc)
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
  · intro i j s n x m hij hi hj hck hss hso hocc hsampling
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (by intro h; cases h)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso
    have hsamp := (rttSamplingPossible_append a tr [.wire (.closed t .abort)] i j hltj).mp hsampling
    obtain ⟨k, hik, hkre, t', r, hk⟩ := h10 i j s n x m hij hi hj' hck hss hso hocc hsamp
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

theorem noPending_snoc_closed_normal {cookie : Bool} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat} {c : CloseCause}
    (hc : c = .finished ∨ c = .timeWaitDone)
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie)) :
    NoPendingEndpointObligations cfg a
      (tr ++ [.wire (.closed t c), .report t .closedNormally]) reopened (cookie := cookie) := by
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
  · intro i j s n x m hij hi hj hck hss hso hocc hsampling
    obtain ⟨hltj, hj'⟩ := hne_suf j _ hj (by intro h; cases h) (by intro h; cases h)
    have hlti : i < tr.length := by omega
    rw [List.getElem?_append_left hlti] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hss
    rw [List.take_append_of_le_length (Nat.le_of_lt hltj),
      List.take_append_of_le_length (by omega)] at hocc
    rw [List.take_append_of_le_length (Nat.le_of_lt hltj)] at hso
    have hsamp := (rttSamplingPossible_append a tr suf i j hltj).mp hsampling
    obtain ⟨k, hik, hkre, t', r, hk⟩ := h10 i j s n x m hij hi hj' hck hss hso hocc hsamp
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

/-! ## Master endpoint finish theorem (`endpoint_reclaim_finish_with`) -/

/-- Helper: finish via `.wire (.closed t c)` + `.report t .closedNormally` for
`c ∈ {.finished, .timeWaitDone}`. -/
theorem finish_closed_normal {cookie : Bool} {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {p : Lookup.Pair Address}
    {D : Rx → Prop} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool} {t : Nat} {c : CloseCause}
    (hc : c = .finished ∨ c = .timeWaitDone)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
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
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ suf) reopened (cookie := cookie) ∧
      AckDeadlinesOkWith D a (proj (tr ++ suf)) ∧
      owedReplies a (proj (tr ++ suf)) = [] ∧
      pendingAbort a (proj (tr ++ suf)) = false ∧
      FinishedAckOkWith D a (proj (tr ++ suf)) ∧
      NoPendingEndpointObligations cfg a (tr ++ suf) reopened (cookie := cookie) ∧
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
  have htr1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.wire (.closed t c)]) reopened (cookie := cookie) :=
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
      ((tr ++ [.wire (.closed t c)]) ++ [.report t .closedNormally]) reopened (cookie := cookie) := by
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
      refine ⟨tr.length, t, c, ?_, by simp, hc.imp id Or.inl⟩
      have hlen : (tr ++ [Entry.wire (Event.closed t c)]).length = tr.length + 1 := by simp
      rw [hlen]
      exact inResponse_next _ _
  have htr2' : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.wire (.closed t c), .report t .closedNormally]) reopened (cookie := cookie) := by
    simpa [List.append_assoc] using htr2
  have hdead2 : AckDeadlinesOkWith D a (proj (tr ++ [.wire (.closed t c), .report t .closedNormally])) := by
    rw [hproj2]; exact ackDeadlinesOkWith_snoc_noRx (e := .closed t c) rfl a (proj tr) hdead hfresh
  have hfinAck2 : FinishedAckOkWith D a (proj (tr ++ [.wire (.closed t c), .report t .closedNormally])) := by
    rw [hproj2]; exact finishedAckOkWith_snoc_closed a (proj tr) t c hfresh
  have hend2 : ended (proj (tr ++ [.wire (.closed t c), .report t .closedNormally])) = true := by
    rw [hproj2, ended_append]; simp
  refine ⟨[.wire (.closed t c), .report t .closedNormally], ?_, (by exact_flag htr2'), hdead2,
    by rw [hproj2, owedReplies_append]; rfl, by rw [hproj2]; simp [pendingAbort],
    hfinAck2, noPending_snoc_closed_normal hc hnp, hend2, by rw [hproj2]; simp⟩
  intro e he; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨rfl, rfl, rfl, trivial, (fun _ _ h => by cases h), Or.inr (Or.inr (Or.inl ⟨t, c, rfl⟩))⟩
  · exact ⟨rfl, rfl, rfl, trivial, (fun _ _ h => by cases h), Or.inr (Or.inr (Or.inr ⟨t, .closedNormally, rfl⟩))⟩

#print axioms noPending_snoc_closed_abort
#print axioms noPending_snoc_closed_normal
end TcpLayerTopDataEndpointFinish
