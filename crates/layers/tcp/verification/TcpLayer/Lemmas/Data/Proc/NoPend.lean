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
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

/-! # Composable `NoPendingEndpointObligations` burst theorems (`TcpLayerTopDataProcNoPend`)

Pure `TcpProtoSpec` theorems restoring all 12 conjuncts of
`NoPendingEndpointObligations` after any Phase 2 arrival or tick burst:
* `noPendingEndpointObligations_snoc_process_react`:
  `tr ++ [.received x m] ++ rs` where `x.d.action = .process` and every entry in
  `rs` has `isReaction = true` (e.g. `.rtt`, `.wire (.cwndReduced)`,
  `.congestion`, `.report _ (.urgent _)`).
* `noPendingEndpointObligations_snoc_lossDetected_react`:
  `tr ++ [.lossDetected t y] ++ rs` where every entry in `rs` has
  `isReaction = true`.
* `noPendingEndpointObligations_snoc_timerExpired_nonClose`:
  `tr ++ [.timerExpired t] ++ rs` for a non-closing timeout (`retransmit_timeout`
  below R2 or idle ECN timer hold) where every entry in `rs` is a reaction entry
  or `.negativeAdvice _`.

Together with `noPendingEndpointObligations_snoc_closed_timeout_report` (in
`TcpLayerTopDataRfcTickClose`), these discharge `NoPendingEndpointObligations` in
1–2 lines for EVERY open-row `.process` arrival and EVERY open-row `tick` branch!
-/

open TcpProtoSpec
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcNoPend

variable {Message : Type}

/-! ## General `reactionEnd` / `inResponse` helpers for `tr ++ [head] ++ rs` -/

private theorem reactionEnd_append_of_lt {tr : List (Entry Message)} {head : Entry Message}
    {rs : List (Entry Message)} {i : Nat}
    (hi : i < tr.length) (hnr : head.isReaction = false) :
    reactionEnd (tr ++ head :: rs) i = reactionEnd tr i := by
  unfold reactionEnd
  have hdrop : (tr ++ head :: rs).drop (i + 1) = tr.drop (i + 1) ++ (head :: rs) :=
    List.drop_append_of_le_length (by omega)
  rw [hdrop]
  suffices ∀ (xs : List (Entry Message)),
      (xs ++ head :: rs).takeWhile Entry.isReaction = xs.takeWhile Entry.isReaction by
    dsimp only
    rw [this]
  intro xs
  induction xs with
  | nil => simp [List.takeWhile, hnr]
  | cons a t ih =>
    simp only [List.cons_append, List.takeWhile]
    cases ha : a.isReaction <;> simp [ha, ih]

theorem reactionEnd_at_head_of_all_react {tr : List (Entry Message)} {head : Entry Message}
    {rs : List (Entry Message)} (hreact : ∀ e ∈ rs, e.isReaction = true) :
    reactionEnd (tr ++ head :: rs) tr.length = tr.length + 1 + rs.length := by
  have htw : rs.takeWhile Entry.isReaction = rs := by
    induction rs with
    | nil => rfl
    | cons a t ih =>
      simp only [List.takeWhile, hreact a List.mem_cons_self, ↓reduceIte]
      rw [ih (fun e he => hreact e (List.mem_cons_of_mem _ he))]
  unfold reactionEnd
  have hdrop : (tr ++ head :: rs).drop (tr.length + 1) = rs := by
    rw [show tr ++ head :: rs = (tr ++ [head]) ++ rs by simp]
    have hlen : (tr ++ [head]).length = tr.length + 1 := by simp
    rw [← hlen, List.drop_left]
  rw [hdrop]
  dsimp only
  rw [htw]

private theorem inResponse_append_of_lt {tr ext : List (Entry Message)} {i k : Nat}
    (hk : k < tr.length) :
    inResponse (tr ++ ext) i k = inResponse tr i k := by
  unfold inResponse
  apply congrArg (decide (i < k) && ·)
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h j hj; have := h j hj; rwa [List.getElem?_append_left (by omega)] at this
  · intro h j hj; rw [List.getElem?_append_left (by omega)]; exact h j hj

private theorem getElem?_append_tail {tr : List (Entry Message)} {head : Entry Message}
    {rs : List (Entry Message)} {k' : Nat} :
    (tr ++ head :: rs)[tr.length + 1 + k']? = rs[k']? := by
  rw [show tr ++ head :: rs = (tr ++ [head]) ++ rs by simp]
  have hlen : (tr ++ [head]).length = tr.length + 1 := by simp
  rw [List.getElem?_append_right (by omega), hlen]
  have : tr.length + 1 + k' - (tr.length + 1) = k' := by omega
  rw [this]

private theorem lt_tr_of_not_head_not_rs {tr : List (Entry Message)} {head : Entry Message}
    {rs : List (Entry Message)} {k : Nat} {e0 : Entry Message}
    (hk : (tr ++ head :: rs)[k]? = some e0)
    (hne_head : e0 ≠ head) (hne_rs : ∀ e ∈ rs, e0 ≠ e) :
    k < tr.length := by
  have hlen := (List.getElem?_eq_some_iff.mp hk).1
  simp only [List.length_append, List.length_cons] at hlen
  by_contra hge
  have hk_ge : tr.length ≤ k := Nat.le_of_not_lt hge
  rw [List.getElem?_append_right hk_ge] at hk
  cases hd : k - tr.length with
  | zero =>
    rw [hd] at hk; simp at hk; exact hne_head hk.symm
  | succ m =>
    rw [hd] at hk
    simp only [List.getElem?_cons_succ] at hk
    exact hne_rs e0 (List.mem_of_getElem? hk) rfl

private theorem isReaction_ne_received {e : Entry Message} (h : e.isReaction = true) (x : Rx) (m : RecvMore) :
    Entry.received x m ≠ e := by intro heq; rw [← heq] at h; cases h
private theorem isReaction_ne_closed {e : Entry Message} (h : e.isReaction = true) (t : Nat) (c : CloseCause) :
    Entry.wire (.closed t c) ≠ e := by intro heq; rw [← heq] at h; cases h
private theorem isReaction_ne_icmp {e : Entry Message} (h : e.isReaction = true) (t : Nat) (ic : IcmpError Message) :
    Entry.icmp t ic ≠ e := by intro heq; rw [← heq] at h; cases h
private theorem isReaction_ne_user {e : Entry Message} (h : e.isReaction = true) (t : Nat) (c : UserCall) :
    Entry.user t c ≠ e := by intro heq; rw [← heq] at h; cases h
private theorem isReaction_ne_timer {e : Entry Message} (h : e.isReaction = true) (t : Nat) :
    Entry.timerExpired t ≠ e := by intro heq; rw [← heq] at h; cases h
private theorem isReaction_ne_loss {e : Entry Message} (h : e.isReaction = true) (t : Nat) (y : UInt32) :
    Entry.lossDetected t y ≠ e := by intro heq; rw [← heq] at h; cases h

/-! ## Theorem 1: `tr ++ [.received x m] ++ rs` (`.process` + reaction entries) -/

/-- `PendingRttSamplesOk` after appending `[.received x m] ++ rs` (every entry
in `rs` a reaction), given the RTT obligation of `x` itself (`hrtt_new`). -/
private theorem pendingRtt_snoc_process_react {cookie : Bool}
    {a : Agreed} {tr : List (Entry Message)} {x : Rx} {m : RecvMore} {rs : List (Entry Message)}
    (hreact : ∀ e ∈ rs, e.isReaction = true)
    (h10 : PendingRttSamplesOkWith cookie a tr)
    (hrtt_new : ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
      (cookie = false ∨ s.seg.header.flags.syn = false) →
      streamSend a (proj (tr.take i)) s.seg = true → sentOnce a tr i s →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
        lt32 y (sndState a (proj tr ++ [.received x])).una = true) →
      RttSamplingPossible a (tr ++ [.received x m]) i tr.length →
      (∃ k t' r, i < k ∧ k < tr.length ∧ tr[k]? = some (.rtt t' r)) ∨
      ∃ k' t' r, k' < rs.length ∧ rs[k']? = some (.rtt t' r)) :
    PendingRttSamplesOkWith cookie a (tr ++ (.received x m :: rs)) := by
  have hnr : (Entry.received x m : Entry Message).isReaction = false := rfl
  have hget_lt : ∀ {k}, k < tr.length → (tr ++ Entry.received x m :: rs)[k]? = tr[k]? :=
    fun hk => List.getElem?_append_left hk
  have htake_le : ∀ {k}, k ≤ tr.length → (tr ++ Entry.received x m :: rs).take k = tr.take k :=
    fun hk => List.take_append_of_le_length hk
  intro i j s n x' m' hij hi hj hck hss hso hocc sampling
  by_cases hltj : j < tr.length
  · have hlti : i < tr.length := by omega
    rw [hget_lt hlti] at hi; rw [hget_lt hltj] at hj
    rw [htake_le (Nat.le_of_lt hlti)] at hss
    rw [htake_le (Nat.le_of_lt hltj)] at hso
    rw [htake_le (Nat.le_of_lt hltj), htake_le (by omega)] at hocc
    have oldSampling :=
      (rttSamplingPossible_append a tr (Entry.received x m :: rs) i j hltj).mp sampling
    obtain ⟨k, hik, hkre, t', r, hk⟩ := h10 i j s n x' m' hij hi hj hck hss hso hocc oldSampling
    have hre_le := reactionEnd_le_length tr j hltj
    exact ⟨k, hik, by rw [reactionEnd_append_of_lt hltj hnr]; exact hkre, t', r,
      by rw [hget_lt (by omega)]; exact hk⟩
  · have heqj : j = tr.length := by
      by_contra hne
      have hlen := (List.getElem?_eq_some_iff.mp hj).1; simp at hlen
      rw [List.getElem?_append_right (by omega)] at hj
      cases hd : j - tr.length with
      | zero => omega
      | succ m0 =>
        rw [hd, List.getElem?_cons_succ] at hj
        exact isReaction_ne_received (hreact _ (List.mem_of_getElem? hj)) x' m' rfl
    subst heqj
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hj
    obtain ⟨rfl, rfl⟩ := Entry.received.inj (Option.some.inj hj)
    rw [hget_lt hij] at hi
    rw [htake_le (Nat.le_of_lt hij)] at hss
    rw [htake_le (Nat.le_refl _), List.take_length] at hso
    have htk1 : (tr ++ Entry.received x m :: rs).take (tr.length + 1) = tr ++ [.received x m] := by
      rw [show tr ++ Entry.received x m :: rs = (tr ++ [.received x m]) ++ rs by simp]
      rw [List.take_append_of_le_length (by simp)]
      have hlen : (tr ++ [Entry.received x m]).length = tr.length + 1 := by simp
      rw [← hlen, List.take_length]
    rw [htake_le (Nat.le_refl _), List.take_length, htk1, proj_snoc_received] at hocc
    have currentSampling : RttSamplingPossible a (tr ++ [Entry.received x m]) i tr.length := by
      have hlen : tr.length < (tr ++ [Entry.received x m]).length := by
        rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _
      have hiff : RttSamplingPossible a ((tr ++ [Entry.received x m]) ++ rs) i tr.length ↔
          RttSamplingPossible a (tr ++ [Entry.received x m]) i tr.length :=
        rttSamplingPossible_append a (tr ++ [Entry.received x m]) rs i tr.length hlen
      have split : (tr ++ [Entry.received x m]) ++ rs = tr ++ Entry.received x m :: rs := by
        rw [List.append_assoc, List.singleton_append]
      rw [split] at hiff
      exact hiff.mp sampling
    rcases hrtt_new i s n hij hi hck hss hso hocc currentSampling with ⟨k, t', r, hik, hklt, hk⟩ | ⟨k', t', r, hk'lt, hk'⟩
    · refine ⟨k, hik, ?_, t', r, ?_⟩
      · rw [reactionEnd_at_head_of_all_react hreact]; omega
      · rw [hget_lt hklt]; exact hk
    · refine ⟨tr.length + 1 + k', by omega, ?_, t', r, ?_⟩
      · rw [reactionEnd_at_head_of_all_react hreact]; omega
      · rw [getElem?_append_tail]; exact hk'

/-- Restores all 12 conjuncts of `NoPendingEndpointObligations` after appending
`[.received x m] ++ rs` (`x.d.action = .process`, every entry in `rs` has
`isReaction = true`), parameterized ONLY by the 3 potential reaction obligations
of `x` itself (`hurg_new`, `hrep_new`, `hrtt_new`). -/
theorem noPendingEndpointObligations_snoc_process_react
{cookie : Bool}    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {x : Rx} {m : RecvMore} {rs : List (Entry Message)}
    (hact : x.d.action = .process)
    (hreact : ∀ e ∈ rs, e.isReaction = true)
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hurg_new :
      let p := proj tr
      phase a (p ++ [.received x]) = .synchronized → (peerFinSeq a p).isNone = true →
      ∀ uOff, rxUrgentOffset a p x = some uOff → (receivedStream tr).length < uOff →
      (match rcvUpOffset a p with
       | none => true
       | some v => decide (v ≤ (receivedStream tr).length) || decide (v < uOff)) = true →
      ∃ k' t' n, k' < rs.length ∧ rs[k']? = some (.report t' (.urgent n)) ∧
        n = uOff - (receivedStream tr).length)
    (hrep_new : repairs a tr x = true →
      ∃ k' t' c, k' < rs.length ∧ rs[k']? = some (.congestion t' c) ∧ c.cwnd ≤ c.ssthresh)
    (hrtt_new : ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
      (cookie = false ∨ s.seg.header.flags.syn = false) →
      streamSend a (proj (tr.take i)) s.seg = true → sentOnce a tr i s →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
        lt32 y (sndState a (proj tr ++ [.received x])).una = true) →
      RttSamplingPossible a (tr ++ [.received x m]) i tr.length →
      (∃ k t' r, i < k ∧ k < tr.length ∧ tr[k]? = some (.rtt t' r)) ∨
      ∃ k' t' r, k' < rs.length ∧ rs[k']? = some (.rtt t' r)) :
    NoPendingEndpointObligations cfg a (tr ++ (.received x m :: rs)) reopened (cookie := cookie) := by
  have hnr : (Entry.received x m : Entry Message).isReaction = false := rfl
  have hne_rst : x.d.action ≠ .reset := by rw [hact]; decide
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have hget_lt : ∀ {k}, k < tr.length → (tr ++ Entry.received x m :: rs)[k]? = tr[k]? :=
    fun hk => List.getElem?_append_left hk
  have htake_le : ∀ {k}, k ≤ tr.length → (tr ++ Entry.received x m :: rs).take k = tr.take k :=
    fun hk => List.take_append_of_le_length hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. received .reset
    intro i x' m' hi hrst
    have hlt : i < tr.length := lt_tr_of_not_head_not_rs hi
      (fun h => by cases h; exact hne_rst hrst)
      (fun e he => isReaction_ne_received (hreact e he) x' m')
    rw [hget_lt hlt] at hi; have := h1 i x' m' hi hrst; simp; omega
  · -- 2. closed finished/twDone
    intro i t0 c hi hc
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_closed (hreact e he) t0 c)
    rw [hget_lt hlt] at hi; have := h2 i t0 c hi hc; simp; omega
  · -- 3. received .process urgent report
    intro i x' m' hi hact'; dsimp only; intro hest hfin uOff hu hlt_u hup
    by_cases hlti : i < tr.length
    · rw [hget_lt hlti] at hi
      rw [htake_le (Nat.le_of_lt hlti)] at hest hfin hu hlt_u hup ⊢
      obtain ⟨k, t', n, hik, hkre, hk, hn⟩ := h3 i x' m' hi hact' hest hfin uOff hu hlt_u hup
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', n, hik, by rw [reactionEnd_append_of_lt hlti hnr]; exact hkre,
        by rw [hget_lt (by omega)]; exact hk, hn⟩
    · have heqi : i = tr.length := by
        by_contra hne
        have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
        have hgt : tr.length < i := by omega
        rw [List.getElem?_append_right (by omega)] at hi
        cases hd : i - tr.length with
        | zero => omega
        | succ m0 =>
          rw [hd, List.getElem?_cons_succ] at hi
          exact isReaction_ne_received (hreact _ (List.mem_of_getElem? hi)) x' m' rfl
      subst heqi
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
      obtain ⟨rfl, rfl⟩ := Entry.received.inj (Option.some.inj hi).symm
      rw [htake_le (Nat.le_refl _), List.take_length] at hest hfin hu hlt_u hup ⊢
      obtain ⟨k', t', n, hk'lt, hk', hn⟩ := hurg_new hest hfin uOff hu hlt_u hup
      refine ⟨tr.length + 1 + k', t', n, by omega, ?_, ?_, hn⟩
      · rw [reactionEnd_at_head_of_all_react hreact]; omega
      · rw [getElem?_append_tail]; exact hk'
  · -- 4. icmp soft
    intro i t0 ic hi hsoft hfl hrep
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_icmp (hreact e he) t0 ic)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hfl hrep
    have := h4 i t0 ic hi hsoft hfl hrep; simp; omega
  · -- 5. user close
    intro i t0 hi hlive hph
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_user (hreact e he) t0 .close)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hlive hph ⊢
    obtain ⟨ha, hb⟩ := h5 i t0 hi hlive hph
    exact ⟨by simp; omega, fun hq => by have := hb hq; simp; omega⟩
  · -- 6. timerExpired R2
    intro i t0 hi y hy r2 hr2 hreach hpa
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_timer (hreact e he) t0)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hy hr2 hreach hpa
    have := h6 i t0 hi y hy r2 hr2 hreach hpa; simp; omega
  · -- 7. lossDetected Clause 1
    intro i t0 y hi hep
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_loss (hreact e he) t0 y)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hep ⊢
    obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := h7 i t0 y hi hep
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', c, hik, by rw [reactionEnd_append_of_lt hlt hnr]; exact hkre,
      by rw [hget_lt (by omega)]; exact hk, hc⟩
  · -- 8. received repairs Clause 3
    intro i x' m' hi hrep
    by_cases hlti : i < tr.length
    · rw [hget_lt hlti] at hi; rw [htake_le (Nat.le_of_lt hlti)] at hrep
      obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := h8 i x' m' hi hrep
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', c, hik, by rw [reactionEnd_append_of_lt hlti hnr]; exact hkre,
        by rw [hget_lt (by omega)]; exact hk, hc⟩
    · have heqi : i = tr.length := by
        by_contra hne
        have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
        rw [List.getElem?_append_right (by omega)] at hi
        cases hd : i - tr.length with
        | zero => omega
        | succ m0 =>
          rw [hd, List.getElem?_cons_succ] at hi
          exact isReaction_ne_received (hreact _ (List.mem_of_getElem? hi)) x' m' rfl
      subst heqi
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
      obtain ⟨rfl, rfl⟩ := Entry.received.inj (Option.some.inj hi).symm
      rw [htake_le (Nat.le_refl _), List.take_length] at hrep
      obtain ⟨k', t', c, hk'lt, hk', hc⟩ := hrep_new hrep
      refine ⟨tr.length + 1 + k', t', c, by omega, ?_, ?_, hc⟩
      · rw [reactionEnd_at_head_of_all_react hreact]; omega
      · rw [getElem?_append_tail]; exact hk'
  · -- 9. lossDetected Clause 6
    intro i t0 y hi; dsimp only; intro hcond
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_loss (hreact e he) t0 y)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hcond ⊢
    obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, ha, hb, hc, hd⟩ := h9 i t0 y hi hcond
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', c, pc, hik, by rw [reactionEnd_append_of_lt hlt hnr]; exact hkre,
      by rw [hget_lt (by omega)]; exact hk, hpc, ha, hb, hc, hd⟩
  · -- 10. RttPerRttOk
    exact pendingRtt_snoc_process_react hreact h10 hrtt_new
  · -- 11. timerExpired userTimeout
    intro i t0 hi hexp
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_timer (hreact e he) t0)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hexp
    have := h11 i t0 hi hexp; simp; omega
  · -- 12. closed timeout userTimeout
    intro i t0 hi hexp
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_closed (hreact e he) t0 .timeout)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hexp
    obtain ⟨k, t', hk, hresp⟩ := h12 i t0 hi hexp
    have hltk : k < tr.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
    refine ⟨k, t', by rw [hget_lt hltk]; exact hk, ?_⟩
    rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
    · exact Or.inl (by rw [inResponse_append_of_lt hltk]; exact hri)
    · exact Or.inr ⟨j, te, hji, by rw [hget_lt (by omega)]; exact hj,
        by rw [inResponse_append_of_lt hlt]; exact hr1,
        by rw [inResponse_append_of_lt hltk]; exact hr2⟩

/-! ## Theorem 2: `tr ++ [.lossDetected t y] ++ rs` (`.lossDetected` + reaction entries) -/

/-- Restores all 12 conjuncts of `NoPendingEndpointObligations` after appending
`[.lossDetected t y] ++ rs` (every entry in `rs` has `isReaction = true`),
parameterized ONLY by the 2 `LossRecoveryOk` obligations (Clause 1 & Clause 6)
at `i = tr.length`. -/
theorem noPendingEndpointObligations_snoc_lossDetected_react {cookie : Bool}    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {t : Nat} {y : UInt32} {rs : List (Entry Message)}
    (hreact : ∀ e ∈ rs, e.isReaction = true)
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hloss1_new : (lossEpisode a tr).1 = none →
      ∃ k' t' c, k' < rs.length ∧ rs[k']? = some (.congestion t' c) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn tr) (flightSize a (proj tr)) c.smss)
    (hloss2_new :
      let p := proj tr
      let ep := lossEpisode a tr
      ((ep.1.isSome ∧ 1 < sendCount a p y) ∨
        (ep.1.isNone ∧ ∃ w, ep.2 = some w ∧ le32 w.start y = true ∧ lt32 y w.windowEnd = true)) →
      ∃ k' t' c pc, k' < rs.length ∧ rs[k']? = some (.congestion t' c) ∧
        congestionNow tr = some pc ∧
        (c.cwnd < pc.cwnd ∨ pc.cwnd ≤ c.smss) ∧ (c.ssthresh < pc.ssthresh ∨ pc.ssthresh ≤ 2 * c.smss) ∧
        c.cwnd ≤ (if cubicOn tr then c.ssthresh else max (pc.cwnd / 2) c.smss) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn tr) (flightSize a p) c.smss) :
    NoPendingEndpointObligations cfg a (tr ++ (.lossDetected t y :: rs)) reopened (cookie := cookie) := by
  have hnr : (Entry.lossDetected t y : Entry Message).isReaction = false := rfl
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have hget_lt : ∀ {k}, k < tr.length → (tr ++ Entry.lossDetected t y :: rs)[k]? = tr[k]? :=
    fun hk => List.getElem?_append_left hk
  have htake_le : ∀ {k}, k ≤ tr.length → (tr ++ Entry.lossDetected t y :: rs).take k = tr.take k :=
    fun hk => List.take_append_of_le_length hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x' m' hi hrst
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_received (hreact e he) x' m')
    rw [hget_lt hlt] at hi; have := h1 i x' m' hi hrst; simp; omega
  · intro i t0 c hi hc
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_closed (hreact e he) t0 c)
    rw [hget_lt hlt] at hi; have := h2 i t0 c hi hc; simp; omega
  · intro i x' m' hi hact'; dsimp only; intro hest hfin uOff hu hlt_u hup
    have hlti := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_received (hreact e he) x' m')
    rw [hget_lt hlti] at hi
    rw [htake_le (Nat.le_of_lt hlti)] at hest hfin hu hlt_u hup ⊢
    obtain ⟨k, t', n, hik, hkre, hk, hn⟩ := h3 i x' m' hi hact' hest hfin uOff hu hlt_u hup
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t', n, hik, by rw [reactionEnd_append_of_lt hlti hnr]; exact hkre,
      by rw [hget_lt (by omega)]; exact hk, hn⟩
  · intro i t0 ic hi hsoft hfl hrep
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_icmp (hreact e he) t0 ic)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hfl hrep
    have := h4 i t0 ic hi hsoft hfl hrep; simp; omega
  · intro i t0 hi hlive hph
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_user (hreact e he) t0 .close)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hlive hph ⊢
    obtain ⟨ha, hb⟩ := h5 i t0 hi hlive hph
    exact ⟨by simp; omega, fun hq => by have := hb hq; simp; omega⟩
  · intro i t0 hi y0 hy r2 hr2 hreach hpa
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_timer (hreact e he) t0)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hy hr2 hreach hpa
    have := h6 i t0 hi y0 hy r2 hr2 hreach hpa; simp; omega
  · -- 7. lossDetected Clause 1
    intro i t0 y0 hi hep
    by_cases hlti : i < tr.length
    · rw [hget_lt hlti] at hi; rw [htake_le (Nat.le_of_lt hlti)] at hep ⊢
      obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := h7 i t0 y0 hi hep
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', c, hik, by rw [reactionEnd_append_of_lt hlti hnr]; exact hkre,
        by rw [hget_lt (by omega)]; exact hk, hc⟩
    · have heqi : i = tr.length := by
        by_contra hne
        have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
        rw [List.getElem?_append_right (by omega)] at hi
        cases hd : i - tr.length with
        | zero => omega
        | succ m0 =>
          rw [hd, List.getElem?_cons_succ] at hi
          exact isReaction_ne_loss (hreact _ (List.mem_of_getElem? hi)) t0 y0 rfl
      subst heqi
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
      obtain ⟨rfl, rfl⟩ := Entry.lossDetected.inj (Option.some.inj hi).symm
      rw [htake_le (Nat.le_refl _), List.take_length] at hep ⊢
      obtain ⟨k', t', c, hk'lt, hk', hc⟩ := hloss1_new hep
      refine ⟨tr.length + 1 + k', t', c, by omega, ?_, ?_, hc⟩
      · rw [reactionEnd_at_head_of_all_react hreact]; omega
      · rw [getElem?_append_tail]; exact hk'
  · -- 8. received repairs
    intro i x' m' hi hrep
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_received (hreact e he) x' m')
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hrep
    obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := h8 i x' m' hi hrep
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', c, hik, by rw [reactionEnd_append_of_lt hlt hnr]; exact hkre,
      by rw [hget_lt (by omega)]; exact hk, hc⟩
  · -- 9. lossDetected Clause 6
    intro i t0 y0 hi; dsimp only; intro hcond
    by_cases hlti : i < tr.length
    · rw [hget_lt hlti] at hi; rw [htake_le (Nat.le_of_lt hlti)] at hcond ⊢
      obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, ha, hb, hc, hd⟩ := h9 i t0 y0 hi hcond
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', c, pc, hik, by rw [reactionEnd_append_of_lt hlti hnr]; exact hkre,
        by rw [hget_lt (by omega)]; exact hk, hpc, ha, hb, hc, hd⟩
    · have heqi : i = tr.length := by
        by_contra hne
        have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
        rw [List.getElem?_append_right (by omega)] at hi
        cases hd : i - tr.length with
        | zero => omega
        | succ m0 =>
          rw [hd, List.getElem?_cons_succ] at hi
          exact isReaction_ne_loss (hreact _ (List.mem_of_getElem? hi)) t0 y0 rfl
      subst heqi
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
      obtain ⟨rfl, rfl⟩ := Entry.lossDetected.inj (Option.some.inj hi).symm
      rw [htake_le (Nat.le_refl _), List.take_length] at hcond ⊢
      obtain ⟨k', t', c, pc, hk'lt, hk', hpc, ha, hb, hc, hd⟩ := hloss2_new hcond
      refine ⟨tr.length + 1 + k', t', c, pc, by omega, ?_, ?_, hpc, ha, hb, hc, hd⟩
      · rw [reactionEnd_at_head_of_all_react hreact]; omega
      · rw [getElem?_append_tail]; exact hk'
  · -- 10. RttPerRttOk
    intro i j s n x' m' hij hi hj hck hss hso hocc sampling
    have hltj := lt_tr_of_not_head_not_rs hj (by intro h; cases h)
      (fun e he => isReaction_ne_received (hreact e he) x' m')
    have hlti : i < tr.length := by omega
    rw [hget_lt hlti] at hi; rw [hget_lt hltj] at hj
    rw [htake_le (Nat.le_of_lt hlti)] at hss
    rw [htake_le (Nat.le_of_lt hltj)] at hso
    rw [htake_le (Nat.le_of_lt hltj), htake_le (by omega)] at hocc
    have oldSampling := (rttSamplingPossible_append a tr (Entry.lossDetected t y :: rs) i j hltj).mp sampling
    obtain ⟨k, hik, hkre, t', r, hk⟩ := h10 i j s n x' m' hij hi hj hck hss hso hocc oldSampling
    have hre_le := reactionEnd_le_length tr j hltj
    exact ⟨k, hik, by rw [reactionEnd_append_of_lt hltj hnr]; exact hkre, t', r,
      by rw [hget_lt (by omega)]; exact hk⟩
  · -- 11. timerExpired userTimeout
    intro i t0 hi hexp
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_timer (hreact e he) t0)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hexp
    have := h11 i t0 hi hexp; simp; omega
  · -- 12. closed timeout userTimeout
    intro i t0 hi hexp
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h)
      (fun e he => isReaction_ne_closed (hreact e he) t0 .timeout)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hexp
    obtain ⟨k, t', hk, hresp⟩ := h12 i t0 hi hexp
    have hltk : k < tr.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
    refine ⟨k, t', by rw [hget_lt hltk]; exact hk, ?_⟩
    rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
    · exact Or.inl (by rw [inResponse_append_of_lt hltk]; exact hri)
    · exact Or.inr ⟨j, te, hji, by rw [hget_lt (by omega)]; exact hj,
        by rw [inResponse_append_of_lt hlt]; exact hr1,
        by rw [inResponse_append_of_lt hltk]; exact hr2⟩

/-! ## Theorem 3: `tr ++ [.timerExpired t] ++ rs` (non-closing timeout burst) -/

/-- Restores all 12 conjuncts of `NoPendingEndpointObligations` after a
non-closing timeout burst `tr ++ [.timerExpired t] ++ rs`, where every entry in
`rs` is a reaction entry or `.negativeAdvice _` (and neither R2 nor userTimeout
triggered at `t`). -/
theorem noPendingEndpointObligations_snoc_timerExpired_nonClose {cookie : Bool}    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {t : Nat} {rs : List (Entry Message)}
    (hrs : ∀ e ∈ rs, e.isReaction = true ∨ ∃ t', e = .negativeAdvice t')
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hno_r2 : ∀ y, earliestRtoPosition a tr = some y →
      ∀ r2, (thresholds cfg a tr y).2 = some r2 → r2ReachedAtTimeout a tr y t r2 = true →
      probesAnswered a (proj tr) = false → False)
    (hno_ut : userTimeoutExpiredAt a tr t = false) :
    NoPendingEndpointObligations cfg a (tr ++ (.timerExpired t :: rs)) reopened (cookie := cookie) := by
  have hnr : (Entry.timerExpired t : Entry Message).isReaction = false := rfl
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have hget_lt : ∀ {k}, k < tr.length → (tr ++ Entry.timerExpired t :: rs)[k]? = tr[k]? :=
    fun hk => List.getElem?_append_left hk
  have htake_le : ∀ {k}, k ≤ tr.length → (tr ++ Entry.timerExpired t :: rs).take k = tr.take k :=
    fun hk => List.take_append_of_le_length hk
  have hrs_ne_rx : ∀ e ∈ rs, ∀ x m, Entry.received x m ≠ e := fun e he x m => by
    rcases hrs e he with hr | ⟨_, rfl⟩
    · exact isReaction_ne_received hr x m
    · intro h; cases h
  have hrs_ne_cl : ∀ e ∈ rs, ∀ t0 c, Entry.wire (.closed t0 c) ≠ e := fun e he t0 c => by
    rcases hrs e he with hr | ⟨_, rfl⟩
    · exact isReaction_ne_closed hr t0 c
    · intro h; cases h
  have hrs_ne_icmp : ∀ e ∈ rs, ∀ t0 ic, Entry.icmp t0 ic ≠ e := fun e he t0 ic => by
    rcases hrs e he with hr | ⟨_, rfl⟩
    · exact isReaction_ne_icmp hr t0 ic
    · intro h; cases h
  have hrs_ne_usr : ∀ e ∈ rs, ∀ t0 c, Entry.user t0 c ≠ e := fun e he t0 c => by
    rcases hrs e he with hr | ⟨_, rfl⟩
    · exact isReaction_ne_user hr t0 c
    · intro h; cases h
  have hrs_ne_tm : ∀ e ∈ rs, ∀ t0, Entry.timerExpired t0 ≠ e := fun e he t0 => by
    rcases hrs e he with hr | ⟨_, rfl⟩
    · exact isReaction_ne_timer hr t0
    · intro h; cases h
  have hrs_ne_ls : ∀ e ∈ rs, ∀ t0 y, Entry.lossDetected t0 y ≠ e := fun e he t0 y => by
    rcases hrs e he with hr | ⟨_, rfl⟩
    · exact isReaction_ne_loss hr t0 y
    · intro h; cases h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x' m' hi hrst
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h) (fun e he => hrs_ne_rx e he x' m')
    rw [hget_lt hlt] at hi; have := h1 i x' m' hi hrst; simp; omega
  · intro i t0 c hi hc
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h) (fun e he => hrs_ne_cl e he t0 c)
    rw [hget_lt hlt] at hi; have := h2 i t0 c hi hc; simp; omega
  · intro i x' m' hi hact'; dsimp only; intro hest hfin uOff hu hlt_u hup
    have hlti := lt_tr_of_not_head_not_rs hi (by intro h; cases h) (fun e he => hrs_ne_rx e he x' m')
    rw [hget_lt hlti] at hi
    rw [htake_le (Nat.le_of_lt hlti)] at hest hfin hu hlt_u hup ⊢
    obtain ⟨k, t', n, hik, hkre, hk, hn⟩ := h3 i x' m' hi hact' hest hfin uOff hu hlt_u hup
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t', n, hik, by rw [reactionEnd_append_of_lt hlti hnr]; exact hkre,
      by rw [hget_lt (by omega)]; exact hk, hn⟩
  · intro i t0 ic hi hsoft hfl hrep
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h) (fun e he => hrs_ne_icmp e he t0 ic)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hfl hrep
    have := h4 i t0 ic hi hsoft hfl hrep; simp; omega
  · intro i t0 hi hlive hph
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h) (fun e he => hrs_ne_usr e he t0 .close)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hlive hph ⊢
    obtain ⟨ha, hb⟩ := h5 i t0 hi hlive hph
    exact ⟨by simp; omega, fun hq => by have := hb hq; simp; omega⟩
  · -- 6. timerExpired R2 (contradicts hno_r2 at i = tr.length!)
    intro i t0 hi y hy r2 hr2 hreach hpa
    by_cases hlti : i < tr.length
    · rw [hget_lt hlti] at hi; rw [htake_le (Nat.le_of_lt hlti)] at hy hr2 hreach hpa
      have := h6 i t0 hi y hy r2 hr2 hreach hpa; simp; omega
    · have heqi : i = tr.length := by
        by_contra hne
        have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
        rw [List.getElem?_append_right (by omega)] at hi
        cases hd : i - tr.length with
        | zero => omega
        | succ m0 =>
          rw [hd, List.getElem?_cons_succ] at hi
          exact hrs_ne_tm _ (List.mem_of_getElem? hi) t0 rfl
      subst heqi
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
      obtain rfl := Entry.timerExpired.inj (Option.some.inj hi).symm
      rw [htake_le (Nat.le_refl _), List.take_length] at hy hr2 hreach hpa
      exact False.elim (hno_r2 y hy r2 hr2 hreach hpa)
  · intro i t0 y hi hep
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h) (fun e he => hrs_ne_ls e he t0 y)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hep ⊢
    obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := h7 i t0 y hi hep
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', c, hik, by rw [reactionEnd_append_of_lt hlt hnr]; exact hkre,
      by rw [hget_lt (by omega)]; exact hk, hc⟩
  · intro i x' m' hi hrep
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h) (fun e he => hrs_ne_rx e he x' m')
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hrep
    obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := h8 i x' m' hi hrep
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', c, hik, by rw [reactionEnd_append_of_lt hlt hnr]; exact hkre,
      by rw [hget_lt (by omega)]; exact hk, hc⟩
  · intro i t0 y hi; dsimp only; intro hcond
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h) (fun e he => hrs_ne_ls e he t0 y)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hcond ⊢
    obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, ha, hb, hc, hd⟩ := h9 i t0 y hi hcond
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', c, pc, hik, by rw [reactionEnd_append_of_lt hlt hnr]; exact hkre,
      by rw [hget_lt (by omega)]; exact hk, hpc, ha, hb, hc, hd⟩
  · intro i j s n x' m' hij hi hj hck hss hso hocc sampling
    have hltj := lt_tr_of_not_head_not_rs hj (by intro h; cases h) (fun e he => hrs_ne_rx e he x' m')
    have hlti : i < tr.length := by omega
    rw [hget_lt hlti] at hi; rw [hget_lt hltj] at hj
    rw [htake_le (Nat.le_of_lt hlti)] at hss
    rw [htake_le (Nat.le_of_lt hltj)] at hso
    rw [htake_le (Nat.le_of_lt hltj), htake_le (by omega)] at hocc
    have oldSampling := (rttSamplingPossible_append a tr (Entry.timerExpired t :: rs) i j hltj).mp sampling
    obtain ⟨k, hik, hkre, t', r, hk⟩ := h10 i j s n x' m' hij hi hj hck hss hso hocc oldSampling
    have hre_le := reactionEnd_le_length tr j hltj
    exact ⟨k, hik, by rw [reactionEnd_append_of_lt hltj hnr]; exact hkre, t', r,
      by rw [hget_lt (by omega)]; exact hk⟩
  · -- 11. timerExpired userTimeout (contradicts hno_ut at i = tr.length!)
    intro i t0 hi hexp
    by_cases hlti : i < tr.length
    · rw [hget_lt hlti] at hi; rw [htake_le (Nat.le_of_lt hlti)] at hexp
      have := h11 i t0 hi hexp; simp; omega
    · have heqi : i = tr.length := by
        by_contra hne
        have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
        rw [List.getElem?_append_right (by omega)] at hi
        cases hd : i - tr.length with
        | zero => omega
        | succ m0 =>
          rw [hd, List.getElem?_cons_succ] at hi
          exact hrs_ne_tm _ (List.mem_of_getElem? hi) t0 rfl
      subst heqi
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
      obtain rfl := Entry.timerExpired.inj (Option.some.inj hi).symm
      rw [htake_le (Nat.le_refl _), List.take_length, hno_ut] at hexp
      cases hexp
  · intro i t0 hi hexp
    have hlt := lt_tr_of_not_head_not_rs hi (by intro h; cases h) (fun e he => hrs_ne_cl e he t0 .timeout)
    rw [hget_lt hlt] at hi; rw [htake_le (Nat.le_of_lt hlt)] at hexp
    obtain ⟨k, t', hk, hresp⟩ := h12 i t0 hi hexp
    have hltk : k < tr.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
    refine ⟨k, t', by rw [hget_lt hltk]; exact hk, ?_⟩
    rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
    · exact Or.inl (by rw [inResponse_append_of_lt hltk]; exact hri)
    · exact Or.inr ⟨j, te, hji, by rw [hget_lt (by omega)]; exact hj,
        by rw [inResponse_append_of_lt hlt]; exact hr1,
        by rw [inResponse_append_of_lt hltk]; exact hr2⟩

#print axioms noPendingEndpointObligations_snoc_process_react
#print axioms noPendingEndpointObligations_snoc_lossDetected_react
#print axioms noPendingEndpointObligations_snoc_timerExpired_nonClose

end TcpLayerTopDataProcNoPend
