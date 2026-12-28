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
import TcpLayer.Lemmas.Log.ProbeTimedOut

/-! # Pure `TcpProtoSpec` burst-tail, `lastTrigger`, and `CongestionStepOk` helpers (`TcpLayerTopDataProcTail`)

Eliminates repetitive tail-obligation and `CongestionStepOk` boilerplate for
every reaction entry (`.rtt`, `.wire (.cwndReduced)`, `.congestion`, `.report`)
emitted inside an open-row `.process`, `.lossDetected`, or non-closing
`.timerExpired` burst `tr ++ head :: rs`:
* `lastTrigger_append_head_react`, `inResponse_append_head_react`
* `burst_tail_obligations` preserves settled obligations across the appended reactions.
* The congestion lemmas handle advancing ACKs, loss detection, and timer expiry.
-/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcTail

variable {Message : Type}

/-! ## `lastTrigger`, `drop`, `take`, and `inResponse` for `tr ++ head :: rs` -/

theorem takeWhile_append_of_all_true_head_false {α : Type} (p : α → Bool)
    (xs ys : List α) (h : α) (hxs : ∀ a ∈ xs, p a = true) (hh : p h = false) :
    (xs ++ h :: ys).takeWhile p = xs := by
  induction xs with
  | nil => simp [List.takeWhile, hh]
  | cons a t ih =>
    simp only [List.cons_append, List.takeWhile, hxs a List.mem_cons_self, ↓reduceIte]
    rw [ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb))]

theorem lastTrigger_append_head_react (tr : List (Entry Message)) (head : Entry Message)
    (rs : List (Entry Message)) (hnr : head.isReaction = false)
    (hreact : ∀ e ∈ rs, e.isReaction = true) :
    lastTrigger (tr ++ head :: rs) = some (tr.length, head) := by
  unfold lastTrigger
  have hrev : (tr ++ head :: rs).reverse = rs.reverse ++ head :: tr.reverse := by
    simp [List.reverse_append, List.reverse_cons]
  have hrev_all : ∀ e ∈ rs.reverse, e.isReaction = true := fun e he =>
    hreact e (List.mem_reverse.mp he)
  rw [hrev, takeWhile_append_of_all_true_head_false Entry.isReaction rs.reverse tr.reverse head hrev_all hnr]
  have hlen_tot : (tr ++ head :: rs).length = tr.length + 1 + rs.length := by simp; omega
  have hlt : rs.length < tr.length + 1 + rs.length := by omega
  simp only [List.length_reverse, hlen_tot, hlt, ↓reduceIte]
  have hj : tr.length + 1 + rs.length - 1 - rs.length = tr.length := by omega
  rw [hj, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  rfl

theorem drop_append_head_react (tr : List (Entry Message)) (head : Entry Message)
    (rs : List (Entry Message)) :
    (tr ++ head :: rs).drop (tr.length + 1) = rs := by
  rw [show tr ++ head :: rs = (tr ++ [head]) ++ rs by simp]
  have hlen : (tr ++ [head]).length = tr.length + 1 := by simp
  rw [← hlen, List.drop_left]

theorem take_append_head_react (tr : List (Entry Message)) (head : Entry Message)
    (rs : List (Entry Message)) :
    (tr ++ head :: rs).take tr.length = tr := by
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]

theorem inResponse_append_head_react (tr : List (Entry Message)) (head : Entry Message)
    (rs : List (Entry Message)) (e : Entry Message)
    (hreact : ∀ r ∈ rs, r.isReaction = true) :
    inResponse (tr ++ head :: rs ++ [e]) tr.length (tr.length + 1 + rs.length) = true := by
  unfold inResponse
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  refine ⟨by omega, fun j hj => ?_⟩
  by_cases hle : j ≤ tr.length
  · exact Or.inl hle
  · right
    have hgt : tr.length < j := by omega
    have hj_lt : j - (tr.length + 1) < rs.length := by omega
    rw [List.append_assoc, List.getElem?_append_right (by omega)]
    have hsub : j - tr.length = (j - (tr.length + 1)) + 1 := by omega
    rw [hsub, List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left hj_lt]
    rw [List.getElem?_eq_getElem hj_lt]
    have hr := hreact rs[j - (tr.length + 1)] (List.getElem_mem hj_lt)
    cases h_r : rs[j - (tr.length + 1)] with
    | wire w =>
      rw [h_r] at hr
      cases w <;> simp [Entry.isReaction] at hr; simp [Entry.input]
    | rtt _ _ | congestion _ _ | idleRestart _ _ | report _ _ =>
      simp [Entry.input]
    | _ =>
      rw [h_r] at hr; simp [Entry.isReaction] at hr

/-! ## Universal 6-conjunct burst-tail obligations for reaction steps -/

private theorem react_ne_received {e : Entry Message} (hr : e.isReaction = true) (x : Rx) (m : RecvMore) :
    e ≠ .received x m := by intro h; subst h; simp [Entry.isReaction] at hr
private theorem react_ne_closed {e : Entry Message} (hr : e.isReaction = true) (t : Nat) (c : CloseCause) :
    e ≠ .wire (.closed t c) := by intro h; subst h; simp [Entry.isReaction] at hr
private theorem react_ne_icmp {e : Entry Message} (hr : e.isReaction = true) (t : Nat) (ic : IcmpError Message) :
    e ≠ .icmp t ic := by intro h; subst h; simp [Entry.isReaction] at hr
private theorem react_ne_timer {e : Entry Message} (hr : e.isReaction = true) (t : Nat) :
    e ≠ .timerExpired t := by intro h; subst h; simp [Entry.isReaction] at hr
private theorem react_ne_user {e : Entry Message} (hr : e.isReaction = true) (t : Nat) (c : UserCall) :
    e ≠ .user t c := by intro h; subst h; simp [Entry.isReaction] at hr
private theorem react_ne_probe {e : Entry Message} (hr : e.isReaction = true) (t : Nat) :
    e ≠ .probeExpired t := by intro h; subst h; simp [Entry.isReaction] at hr

private theorem index_lt_tr_of_ne_head_not_react {tr : List (Entry Message)} {head : Entry Message}
    {rs : List (Entry Message)} {i : Nat} {e0 : Entry Message}
    (hi : (tr ++ head :: rs)[i]? = some e0)
    (hne_head : e0 ≠ head) (hne_rs : ∀ r ∈ rs, e0 ≠ r) :
    i < tr.length := by
  have hlen := (List.getElem?_eq_some_iff.mp hi).1
  simp at hlen
  by_contra hge
  rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
  cases hd : i - tr.length with
  | zero =>
    rw [hd, List.getElem?_cons_zero] at hi
    exact hne_head (Option.some.inj hi).symm
  | succ k =>
    rw [hd, List.getElem?_cons_succ] at hi
    exact hne_rs e0 (List.mem_of_getElem? hi) rfl

/-- All 7 tail-obligation hypotheses needed by `endpointTraceUntimed_snoc_nonWireReact`
and `endpointTraceUntimed_snoc_cwndReduced` hold automatically on `tr ++ head :: rs`
when `tr` has `NoPendingEndpointObligations`, every entry in `rs` is a reaction,
and `head` creates no pending close/ICMP/R2/userTimeout-close obligation and is no
expiry of the probes' timer. -/
theorem burst_tail_obligations {cookie : Bool} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool}
    {head : Entry Message} {rs : List (Entry Message)}
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hreact : ∀ e ∈ rs, e.isReaction = true)
    (hhead_no_reset : ∀ x m, head = .received x m → x.d.action ≠ .reset)
    (hhead_no_closed : ∀ t c, head ≠ .wire (.closed t c))
    (hhead_no_icmp : ∀ t ic, head ≠ .icmp t ic)
    (hhead_no_user : ∀ t c, head ≠ .user t c)
    (hhead_no_r2 : ∀ t, head = .timerExpired t →
      ∀ y, earliestRtoPosition a tr = some y →
      ∀ r2, (thresholds cfg a tr y).2 = some r2 →
      r2ReachedAtTimeout a tr y t r2 = true → probesAnswered a (proj tr) = false → False)
    (hhead_no_ut : ∀ t, head = .timerExpired t → userTimeoutExpiredAt a tr t = false)
    (hhead_no_probe : ∀ t, ¬ probeTimedOut a (tr ++ [head]) tr.length t := by simp [probeTimedOut])
    (hhead_no_expiry : ∀ t, head ≠ .probeExpired t := by exact nofun) :
    let tr1 := tr ++ head :: rs
    (∀ i, i + 1 = tr1.length →
      (∀ x m, tr1[i]? = some (.received x m) → x.d.action = .reset → False) ∧
      (∀ t0 c, tr1[i]? = some (.wire (.closed t0 c)) → (c = .finished ∨ c = .timeWaitDone ∨ c = .handOff) → False)) ∧
    (∀ i t0 ic, i + 1 = tr1.length → tr1[i]? = some (.icmp t0 ic) →
      ic.soft = true → ic.seqInFlight a (proj (tr1.take i)) = true →
      reportsOn cfg (tr1.take i) = true → False) ∧
    (∀ i t0, i + 1 = tr1.length → tr1[i]? = some (.timerExpired t0) →
      ∀ y, earliestRtoPosition a (tr1.take i) = some y →
      ∀ r2, (thresholds cfg a (tr1.take i) y).2 = some r2 →
      r2ReachedAtTimeout a (tr1.take i) y t0 r2 = true → probesAnswered a (proj (tr1.take i)) = false → False) ∧
    (∀ i t0, i + 1 = tr1.length → probeTimedOut a tr1 i t0 →
      ∀ r2, (windowThresholds cfg (tr1.take i)).2 = some r2 →
      windowProbesReached a (tr1.take (i + 1)) t0 r2 = true → windowProbesAnswered a (tr1.take i) = false → False) ∧
    (∀ i t0, tr1[i]? = some (.user t0 .close) →
      connectionLive a (tr1.take i) reopened = true →
      (phase a (proj (tr1.take i)) = .start ∨ phase a (proj (tr1.take i)) = .synSent) →
      i + 1 < tr1.length ∧ (0 < queued a (tr1.take i) → i + 2 < tr1.length)) ∧
    (∀ i t0, (tr1[i]? = some (.timerExpired t0) ∨ tr1[i]? = some (.probeExpired t0)) →
      userTimeoutExpiredAt a (tr1.take i) t0 = true → i + 2 < tr1.length) ∧
    (∀ i t0, i + 1 = tr1.length → tr1[i]? = some (.wire (.closed t0 .timeout)) →
      userTimeoutExpiredAt a (tr1.take i) t0 = true → False) := by
  dsimp only
  rcases hnp with ⟨h1, h2, _, h4, h5, h6, _, _, _, _, _, h12, _⟩
  have hlen1 : (tr ++ head :: rs).length = tr.length + 1 + rs.length := by simp; omega
  have hget_lt : ∀ {i}, i < tr.length → (tr ++ head :: rs)[i]? = tr[i]? :=
    fun hi => List.getElem?_append_left hi
  have htake_le : ∀ {i}, i ≤ tr.length → (tr ++ head :: rs).take i = tr.take i :=
    fun hi => List.take_append_of_le_length hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi_end
    refine ⟨?_, ?_⟩
    · intro x m hi hact
      have hlt : i < tr.length := index_lt_tr_of_ne_head_not_react hi
        (fun h => hhead_no_reset x m h.symm hact)
        (fun r hr => (react_ne_received (hreact r hr) x m).symm)
      omega
    · intro t0 c hi _
      have hlt : i < tr.length := index_lt_tr_of_ne_head_not_react hi
        (fun h => hhead_no_closed t0 c h.symm)
        (fun r hr => (react_ne_closed (hreact r hr) t0 c).symm)
      omega
  · intro i t0 ic hi_end hi _ _ _
    have hlt : i < tr.length := index_lt_tr_of_ne_head_not_react hi
      (fun h => hhead_no_icmp t0 ic h.symm)
      (fun r hr => (react_ne_icmp (hreact r hr) t0 ic).symm)
    omega
  · intro i t0 hi_end hi y heo r2 hr2 hreach hpa
    by_cases hlt : i < tr.length
    · omega
    · have heq : i = tr.length := by
        by_contra hne
        rw [List.getElem?_append_right (by omega)] at hi
        cases hd : i - tr.length with
        | zero => omega
        | succ k =>
          rw [hd, List.getElem?_cons_succ] at hi
          exact react_ne_timer (hreact _ (List.mem_of_getElem? hi)) t0 rfl
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
      have hhead : head = .timerExpired t0 := Option.some.inj hi
      rw [htake_le (Nat.le_refl _), List.take_length] at heo hr2 hreach hpa
      exact hhead_no_r2 t0 hhead y heo r2 hr2 hreach hpa
  · intro i t0 hi_end hi _ _ _ _
    by_cases hlt : i < tr.length
    · omega
    obtain rfl : i = tr.length := by
      by_contra hne
      have past : (tr ++ head :: rs)[i]? = rs[i - (tr.length + 1)]? := by
        rw [List.getElem?_append_right (by omega), show i - tr.length = i - (tr.length + 1) + 1 by omega,
          List.getElem?_cons_succ]
      rcases hi.expired with hi | hi <;> rw [past] at hi
      · exact react_ne_timer (hreact _ (List.mem_of_getElem? hi)) t0 rfl
      · exact react_ne_probe (hreact _ (List.mem_of_getElem? hi)) t0 rfl
    refine hhead_no_probe t0 (probeTimedOut_of_take_eq ?_ hi)
    simp [List.take_append]
  · intro i t0 hi hlive hph
    have hlt : i < tr.length := index_lt_tr_of_ne_head_not_react hi
      (fun h => hhead_no_user t0 .close h.symm)
      (fun r hr => (react_ne_user (hreact r hr) t0 .close).symm)
    rw [hget_lt hlt] at hi
    rw [htake_le (Nat.le_of_lt hlt)] at hlive hph ⊢
    obtain ⟨ha, hb⟩ := h5 i t0 hi hlive hph
    exact ⟨by omega, fun hq => by have := hb hq; omega⟩
  · intro i t0 hi hexp
    by_cases hlt : i < tr.length
    · rw [hget_lt hlt] at hi
      rw [htake_le (Nat.le_of_lt hlt)] at hexp
      have := h12 i t0 hi hexp
      omega
    · rcases hi with hi | hi
      swap
      · exact absurd (index_lt_tr_of_ne_head_not_react hi (fun h => hhead_no_expiry t0 h.symm)
          (fun r hr => (react_ne_probe (hreact r hr) t0).symm)) hlt
      have heq : i = tr.length := by
        by_contra hne
        have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
        rw [List.getElem?_append_right (by omega)] at hi
        cases hd : i - tr.length with
        | zero => omega
        | succ k =>
          rw [hd, List.getElem?_cons_succ] at hi
          exact react_ne_timer (hreact _ (List.mem_of_getElem? hi)) t0 rfl
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
      have hhead : head = .timerExpired t0 := Option.some.inj hi
      rw [htake_le (Nat.le_refl _), List.take_length] at hexp
      rw [hhead_no_ut t0 hhead] at hexp; cases hexp
  · intro i t0 hi_end hi _
    have hlt : i < tr.length := index_lt_tr_of_ne_head_not_react hi
      (fun h => hhead_no_closed t0 .timeout h.symm)
      (fun r hr => (react_ne_closed (hreact r hr) t0 .timeout).symm)
    omega

/-! ## `CongestionStepOk` single-step discharge lemmas on `tr ++ head :: rs` -/

theorem congestionStepOk_of_open_ack {a : Agreed} {tr : List (Entry Message)}
    {x : Rx} {m : RecvMore} {rs : List (Entry Message)} {pc c : CongestionVars}
    (hreact : ∀ e ∈ rs, e.isReaction = true)
    (hno_cong : rs.any Entry.isCongestion = false)
    (han : acksNew a (proj tr) x = true)
    (hno_ep : (lossEpisode a tr).1 = none)
    (hno_rec : inRecovery a tr = false)
    (hss : c.ssthresh ≤ pc.ssthresh)
    (hcw : c.cwnd ≤ pc.cwnd + c.smss ∨ (cubicOn tr = true ∧ pc.ssthresh < pc.cwnd ∧
      c.cwnd ≤ (cubicCaBounds a (tr ++ Entry.received x m :: rs)).2))
    (hcubic : cubicOn tr = true → pc.ssthresh < pc.cwnd →
      c.cwnd ≤ (cubicCaBounds a (tr ++ Entry.received x m :: rs)).1) :
    CongestionStepOk a (tr ++ Entry.received x m :: rs) (some pc) c := by
  unfold CongestionStepOk
  rw [lastTrigger_append_head_react tr (.received x m) rs rfl hreact]
  dsimp only
  rw [drop_append_head_react, take_append_head_react]
  refine ⟨Or.inl hss, ?_⟩
  simp only [hno_cong, Bool.false_eq_true, ↓reduceIte, han, hno_ep, Option.isSome_none, hno_rec]
  cases hcub : cubicOn tr with
  | false =>
    rcases hcw with hcw | ⟨hon, -, -⟩
    · simpa only [Bool.false_eq_true, ↓reduceIte] using hcw
    · rw [hcub] at hon; cases hon
  | true =>
    simp only [↓reduceIte]
    split
    · rcases hcw with hcw | ⟨-, hlt, -⟩
      · exact hcw
      · omega
    · exact ⟨hcw.imp_right (fun h => h.2.2), hcubic hcub (by omega)⟩

/-- The record after an ACK of new data in a loss recovery episode (RFC 5681
section 3.2 step 6, RFC 6582 section 3.2 step 3, RFC 6675): at most ssthresh
on the repairing ACK, else with SACK at most SMSS above the record before,
and without SACK deflated by the octets acknowledged, SMSS added back when
they are at least SMSS. -/
theorem congestionStepOk_of_fast_ack {a : Agreed} {tr : List (Entry Message)}
    {x : Rx} {m : RecvMore} {rs : List (Entry Message)} {pc c : CongestionVars}
    (hreact : ∀ e ∈ rs, e.isReaction = true)
    (hno_cong : rs.any Entry.isCongestion = false)
    (han : acksNew a (proj tr) x = true)
    (hep : (lossEpisode a tr).1.isSome = true)
    (hss : c.ssthresh ≤ pc.ssthresh)
    (hcw : if repairs a tr x = true then c.cwnd ≤ c.ssthresh
      else if sackAgreed (proj tr) = true then c.cwnd ≤ pc.cwnd + c.smss
      else c.cwnd ≤ pc.cwnd -
          ((sndState a (proj tr ++ [.received x])).una - (sndState a (proj tr)).una).toNat +
        (if c.smss ≤
            ((sndState a (proj tr ++ [.received x])).una - (sndState a (proj tr)).una).toNat
          then c.smss else 0)) :
    CongestionStepOk a (tr ++ Entry.received x m :: rs) (some pc) c := by
  unfold CongestionStepOk
  rw [lastTrigger_append_head_react tr (.received x m) rs rfl hreact]
  dsimp only
  rw [drop_append_head_react, take_append_head_react]
  refine ⟨Or.inl hss, ?_⟩
  simp only [hno_cong, Bool.false_eq_true, ↓reduceIte, han, hep]
  exact hcw

theorem congestionStepOk_of_lossDetected {a : Agreed} {tr : List (Entry Message)}
    {t : Nat} {y : UInt32} {rs : List (Entry Message)} {pc c : CongestionVars}
    (hreact : ∀ e ∈ rs, e.isReaction = true)
    (hno_cong : rs.any Entry.isCongestion = false)
    (hbound : if fastRetransmitLoss a tr t y then
      c.ssthresh ≤ lossThresholdFor (cubicOn tr) (flightSize a (proj tr) - limitedSent a tr) c.smss ∧
        c.cwnd ≤ c.ssthresh + 3 * c.smss
      else c.ssthresh ≤ lossThresholdFor (cubicOn tr) (flightSize a (proj tr)) c.smss ∧
        (c.cwnd ≤ pc.cwnd ∨ c.cwnd ≤ c.ssthresh + 3 * c.smss)) :
    CongestionStepOk a (tr ++ Entry.lossDetected t y :: rs) (some pc) c := by
  unfold CongestionStepOk
  rw [lastTrigger_append_head_react tr (.lossDetected t y) rs rfl hreact]
  dsimp only
  rw [drop_append_head_react, take_append_head_react]
  refine ⟨Or.inr ⟨by simp [hno_cong], trivial⟩, ?_⟩
  simp only [hno_cong, Bool.false_eq_true, ↓reduceIte]
  exact hbound

theorem congestionStepOk_of_timerExpired {a : Agreed} {tr : List (Entry Message)}
    {t : Nat} {rs : List (Entry Message)} {pc c : CongestionVars}
    (hreact : ∀ e ∈ rs, e.isReaction = true)
    (hno_cong : rs.any Entry.isCongestion = false)
    (hout : earliestOutstanding a (proj tr) ≠ none)
    (hcw : c.cwnd ≤ c.smss)
    (hss : if resentByTimer a tr then c.ssthresh = pc.ssthresh
           else c.ssthresh ≤ lossThresholdFor (cubicOn tr) (flightSize a (proj tr)) c.smss) :
    CongestionStepOk a (tr ++ Entry.timerExpired t :: rs) (some pc) c := by
  unfold CongestionStepOk
  rw [lastTrigger_append_head_react tr (.timerExpired t) rs rfl hreact]
  dsimp only
  rw [drop_append_head_react, take_append_head_react]
  refine ⟨Or.inr ⟨by simp [hno_cong], hout⟩, ?_⟩
  simp only [hno_cong, Bool.false_eq_true, ↓reduceIte]
  have hne : ¬ (earliestOutstanding a (proj tr) = none) := hout
  simp only [hne, ↓reduceIte]
  exact ⟨hcw, hss⟩

#print axioms lastTrigger_append_head_react
#print axioms drop_append_head_react
#print axioms take_append_head_react
#print axioms inResponse_append_head_react
#print axioms burst_tail_obligations
#print axioms congestionStepOk_of_open_ack
#print axioms congestionStepOk_of_lossDetected
#print axioms congestionStepOk_of_timerExpired

end TcpLayerTopDataProcTail
