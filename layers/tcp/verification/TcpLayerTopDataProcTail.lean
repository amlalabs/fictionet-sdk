import TcpLayerTopDataProcNoPend
import TcpLayerTopDataProcBurstObs

/-! # Pure `TcpProtoSpec` burst-tail, `lastTrigger`, and `CongestionStepOk` helpers (`TcpLayerTopDataProcTail`)

Eliminates repetitive tail-obligation and `CongestionStepOk` boilerplate for
every reaction entry (`.rtt`, `.wire (.cwndReduced)`, `.congestion`, `.report`)
emitted inside an open-row `.process`, `.lossDetected`, or non-closing
`.timerExpired` burst `tr ++ head :: rs`:
* `lastTrigger_append_head_react`, `inResponse_append_head_react`
* `burst_tail_obligations_process`, `burst_tail_obligations_lossDetected`,
  `burst_tail_obligations_timerExpired_nonClose`
* `congestionStepOk_of_second_in_burst`, `congestionStepOk_of_open_ack`,
  `congestionStepOk_of_recovery_ack`, `congestionStepOk_of_dup_ack_in_rec`,
  `congestionStepOk_of_dup_ack_reduce`, `congestionStepOk_of_non_dup_reduce`,
  `congestionStepOk_of_lossDetected`, `congestionStepOk_of_timerExpired`
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact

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

theorem take_succ_append_head_react (tr : List (Entry Message)) (head : Entry Message)
    (rs : List (Entry Message)) :
    (tr ++ head :: rs).take (tr.length + 1) = tr ++ [head] := by
  rw [show tr ++ head :: rs = (tr ++ [head]) ++ rs by simp]
  rw [List.take_append_of_le_length (by simp)]
  have hlen : (tr ++ [head]).length = tr.length + 1 := by simp
  rw [← hlen, List.take_length]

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
    | rtt _ _ | congestion _ _ | report _ _ =>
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

/-- All 6 tail-obligation hypotheses needed by `endpointTraceUntimed_snoc_nonWireReact`
and `endpointTraceUntimed_snoc_cwndReduced` hold automatically on `tr ++ head :: rs`
when `tr` has `NoPendingEndpointObligations`, every entry in `rs` is a reaction,
and `head` creates no pending close/ICMP/R2/userTimeout-close obligation. -/
theorem burst_tail_obligations {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool}
    {head : Entry Message} {rs : List (Entry Message)}
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (hreact : ∀ e ∈ rs, e.isReaction = true)
    (hhead_no_reset : ∀ x m, head = .received x m → x.d.action ≠ .reset)
    (hhead_no_closed : ∀ t c, head ≠ .wire (.closed t c))
    (hhead_no_icmp : ∀ t ic, head ≠ .icmp t ic)
    (hhead_no_user : ∀ t c, head ≠ .user t c)
    (hhead_no_r2 : ∀ t, head = .timerExpired t →
      ∀ y, earliestOutstanding a (proj tr) = some y →
      ∀ r2, (thresholds cfg a tr y).2 = some r2 →
      reached a tr y t r2 = true → probesAnswered a (proj tr) = false → False)
    (hhead_no_ut : ∀ t, head = .timerExpired t → userTimeoutExpiredAt a tr t = false) :
    let tr1 := tr ++ head :: rs
    (∀ i, i + 1 = tr1.length →
      (∀ x m, tr1[i]? = some (.received x m) → x.d.action = .reset → False) ∧
      (∀ t0 c, tr1[i]? = some (.wire (.closed t0 c)) → (c = .finished ∨ c = .timeWaitDone) → False)) ∧
    (∀ i t0 ic, i + 1 = tr1.length → tr1[i]? = some (.icmp t0 ic) →
      ic.soft = true → ic.seqInFlight a (proj (tr1.take i)) = true →
      reportsOn cfg (tr1.take i) = true → False) ∧
    (∀ i t0, i + 1 = tr1.length → tr1[i]? = some (.timerExpired t0) →
      ∀ y, earliestOutstanding a (proj (tr1.take i)) = some y →
      ∀ r2, (thresholds cfg a (tr1.take i) y).2 = some r2 →
      reached a (tr1.take i) y t0 r2 = true → probesAnswered a (proj (tr1.take i)) = false → False) ∧
    (∀ i t0, tr1[i]? = some (.user t0 .close) →
      connectionLive a (tr1.take i) reopened = true →
      (phase a (proj (tr1.take i)) = .start ∨ phase a (proj (tr1.take i)) = .synSent) →
      i + 1 < tr1.length ∧ (0 < queued a (tr1.take i) → i + 2 < tr1.length)) ∧
    (∀ i t0, tr1[i]? = some (.timerExpired t0) →
      userTimeoutExpiredAt a (tr1.take i) t0 = true → i + 2 < tr1.length) ∧
    (∀ i t0, i + 1 = tr1.length → tr1[i]? = some (.wire (.closed t0 .timeout)) →
      userTimeoutExpiredAt a (tr1.take i) t0 = true → False) := by
  dsimp only
  rcases hnp with ⟨h1, h2, _, h4, h5, h6, _, _, _, _, h11, _⟩
  have hlen1 : (tr ++ head :: rs).length = tr.length + 1 + rs.length := by simp; omega
  have hget_lt : ∀ {i}, i < tr.length → (tr ++ head :: rs)[i]? = tr[i]? :=
    fun hi => List.getElem?_append_left hi
  have htake_le : ∀ {i}, i ≤ tr.length → (tr ++ head :: rs).take i = tr.take i :=
    fun hi => List.take_append_of_le_length hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
      have := h11 i t0 hi hexp
      omega
    · have heq : i = tr.length := by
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

theorem congestionStepOk_of_second_in_burst {a : Agreed} {tr : List (Entry Message)}
    {head : Entry Message} {rs : List (Entry Message)} {pc c : CongestionVars}
    (hnr : head.isReaction = false)
    (hreact : ∀ e ∈ rs, e.isReaction = true)
    (hhas_cong : rs.any Entry.isCongestion = true)
    (hcw : c.cwnd ≤ pc.cwnd) (hss : c.ssthresh ≤ pc.ssthresh) :
    CongestionStepOk a (tr ++ head :: rs) (some pc) c := by
  unfold CongestionStepOk
  rw [lastTrigger_append_head_react tr head rs hnr hreact]
  dsimp only
  rw [drop_append_head_react]
  exact ⟨Or.inl hss, by simp [hhas_cong, hcw, hss]⟩

theorem congestionStepOk_of_open_ack {a : Agreed} {tr : List (Entry Message)}
    {x : Rx} {m : RecvMore} {rs : List (Entry Message)} {pc c : CongestionVars}
    (hreact : ∀ e ∈ rs, e.isReaction = true)
    (hno_cong : rs.any Entry.isCongestion = false)
    (han : acksNew a (proj tr) x = true)
    (hno_ep : (lossEpisode a tr).1 = none)
    (hno_rec : inRecovery a tr = false)
    (hss : c.ssthresh ≤ pc.ssthresh)
    (hcw : (cubicOn tr = false → c.cwnd ≤ pc.cwnd + c.smss) ∧
           (cubicOn tr = true → pc.cwnd ≤ pc.ssthresh → c.cwnd ≤ pc.cwnd + c.smss)) :
    CongestionStepOk a (tr ++ Entry.received x m :: rs) (some pc) c := by
  unfold CongestionStepOk
  rw [lastTrigger_append_head_react tr (.received x m) rs rfl hreact]
  dsimp only
  rw [drop_append_head_react, take_append_head_react]
  refine ⟨Or.inl hss, ?_⟩
  simp only [hno_cong, Bool.false_eq_true, ↓reduceIte, han, hno_ep, Option.isSome_none, hno_rec]
  cases hcub : cubicOn tr with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hcw.1 hcub
  | true => simp only [↓reduceIte]; exact hcw.2 hcub

theorem congestionStepOk_of_recovery_ack {a : Agreed} {tr : List (Entry Message)}
    {x : Rx} {m : RecvMore} {rs : List (Entry Message)} {pc c : CongestionVars}
    (hreact : ∀ e ∈ rs, e.isReaction = true)
    (hno_cong : rs.any Entry.isCongestion = false)
    (han : acksNew a (proj tr) x = true)
    (hss : c.ssthresh ≤ pc.ssthresh)
    (hbranch :
      ((lossEpisode a tr).1.isSome = true → repairs a tr x = true → c.cwnd ≤ c.ssthresh) ∧
      ((lossEpisode a tr).1.isSome = true → repairs a tr x = false →
        (cubicOn tr = false → c.cwnd ≤ pc.cwnd + c.smss) ∧
        (cubicOn tr = true → pc.cwnd ≤ pc.ssthresh → c.cwnd ≤ pc.cwnd + c.smss)) ∧
      ((lossEpisode a tr).1 = none → inRecovery a tr = true → c.cwnd ≤ pc.ssthresh) ∧
      ((lossEpisode a tr).1 = none → inRecovery a tr = false →
        (cubicOn tr = false → c.cwnd ≤ pc.cwnd + c.smss) ∧
        (cubicOn tr = true → pc.cwnd ≤ pc.ssthresh → c.cwnd ≤ pc.cwnd + c.smss))) :
    CongestionStepOk a (tr ++ Entry.received x m :: rs) (some pc) c := by
  unfold CongestionStepOk
  rw [lastTrigger_append_head_react tr (.received x m) rs rfl hreact]
  dsimp only
  rw [drop_append_head_react, take_append_head_react]
  refine ⟨Or.inl hss, ?_⟩
  simp only [hno_cong, Bool.false_eq_true, ↓reduceIte, han]
  cases hep : (lossEpisode a tr).1 with
  | some ep =>
    simp only [Option.isSome_some, ↓reduceIte]
    cases hrep : repairs a tr x with
    | true => simp only [↓reduceIte]; exact hbranch.1 (by simp [hep]) hrep
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h2 := hbranch.2.1 (by simp [hep]) hrep
      cases hcub : cubicOn tr with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact h2.1 hcub
      | true => simp only [↓reduceIte]; exact h2.2 hcub
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    cases hrec : inRecovery a tr with
    | true => simp only [↓reduceIte]; exact hbranch.2.2.1 hep hrec
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h4 := hbranch.2.2.2 hep hrec
      cases hcub : cubicOn tr with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact h4.1 hcub
      | true => simp only [↓reduceIte]; exact h4.2 hcub

theorem congestionStepOk_of_dup_ack_in_rec {a : Agreed} {tr : List (Entry Message)}
    {x : Rx} {m : RecvMore} {rs : List (Entry Message)} {pc c : CongestionVars}
    (hreact : ∀ e ∈ rs, e.isReaction = true)
    (hno_cong : rs.any Entry.isCongestion = false)
    (hno_new : acksNew a (proj tr) x = false)
    (hdup : isDuplicateAck a (proj tr) x = true)
    (hrec : inRecovery a tr = true ∨ (lossEpisode a tr).1.isSome = true)
    (hcw : c.cwnd ≤ pc.cwnd + c.smss) (hss : c.ssthresh ≤ pc.ssthresh) :
    CongestionStepOk a (tr ++ Entry.received x m :: rs) (some pc) c := by
  unfold CongestionStepOk
  rw [lastTrigger_append_head_react tr (.received x m) rs rfl hreact]
  dsimp only
  rw [drop_append_head_react, take_append_head_react]
  refine ⟨Or.inl hss, ?_⟩
  simp only [hno_cong, Bool.false_eq_true, ↓reduceIte, hno_new, hdup]
  have hnot_out : ¬ (inRecovery a tr = false ∧ (lossEpisode a tr).1 = none) := by
    rintro ⟨h1, h2⟩
    rcases hrec with h | h
    · rw [h1] at h; cases h
    · rw [h2] at h; simp at h
  have h1 : ¬ (dupAcks a ((tr ++ Entry.received x m :: rs).take (tr.length + 1)) ≤ 2 ∧
      inRecovery a tr = false ∧ (lossEpisode a tr).1 = none) := fun h => hnot_out h.2
  have h2 : ¬ (dupAcks a ((tr ++ Entry.received x m :: rs).take (tr.length + 1)) = 3 ∧
      inRecovery a tr = false ∧ (lossEpisode a tr).1 = none) := fun h => hnot_out h.2
  simp only [h1, h2, hrec, ↓reduceIte]
  exact ⟨hcw, hss⟩

theorem congestionStepOk_of_non_dup_reduce {a : Agreed} {tr : List (Entry Message)}
    {x : Rx} {m : RecvMore} {rs : List (Entry Message)} {pc c : CongestionVars}
    (hreact : ∀ e ∈ rs, e.isReaction = true)
    (hno_cong : rs.any Entry.isCongestion = false)
    (hno_new : acksNew a (proj tr) x = false)
    (hno_dup3 : ¬ (isDuplicateAck a (proj tr) x = true ∧
      dupAcks a (tr ++ [.received x m]) = 3 ∧
      inRecovery a tr = false ∧ (lossEpisode a tr).1 = none))
    (hcw : c.cwnd ≤ pc.cwnd) (hss : c.ssthresh ≤ pc.ssthresh) :
    CongestionStepOk a (tr ++ Entry.received x m :: rs) (some pc) c := by
  unfold CongestionStepOk
  rw [lastTrigger_append_head_react tr (.received x m) rs rfl hreact]
  dsimp only
  rw [drop_append_head_react, take_append_head_react, take_succ_append_head_react]
  refine ⟨Or.inl hss, ?_⟩
  simp only [hno_cong, Bool.false_eq_true, ↓reduceIte, hno_new]
  cases hdup : isDuplicateAck a (proj tr) x with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hcw, hss⟩
  | true =>
    simp only [↓reduceIte]
    split
    · exact hcw
    · split
      · exfalso; exact hno_dup3 ⟨hdup, ‹_›⟩
      · split
        · exact ⟨by omega, hss⟩
        · exact ⟨hcw, hss⟩

theorem congestionStepOk_of_lossDetected {a : Agreed} {tr : List (Entry Message)}
    {t : Nat} {y : UInt32} {rs : List (Entry Message)} {pc c : CongestionVars}
    (hreact : ∀ e ∈ rs, e.isReaction = true)
    (hno_cong : rs.any Entry.isCongestion = false)
    (hss : c.ssthresh ≤ lossThresholdFor (cubicOn tr) (flightSize a (proj tr)) c.smss)
    (hcw : c.cwnd ≤ pc.cwnd ∨ c.cwnd ≤ c.ssthresh + 3 * c.smss) :
    CongestionStepOk a (tr ++ Entry.lossDetected t y :: rs) (some pc) c := by
  unfold CongestionStepOk
  rw [lastTrigger_append_head_react tr (.lossDetected t y) rs rfl hreact]
  dsimp only
  rw [drop_append_head_react, take_append_head_react]
  refine ⟨Or.inr ⟨by simp [hno_cong], trivial⟩, ?_⟩
  simp only [hno_cong, Bool.false_eq_true, ↓reduceIte]
  exact ⟨hss, hcw⟩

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
#print axioms take_succ_append_head_react
#print axioms inResponse_append_head_react
#print axioms burst_tail_obligations
#print axioms congestionStepOk_of_second_in_burst
#print axioms congestionStepOk_of_open_ack
#print axioms congestionStepOk_of_recovery_ack
#print axioms congestionStepOk_of_dup_ack_in_rec
#print axioms congestionStepOk_of_non_dup_reduce
#print axioms congestionStepOk_of_lossDetected
#print axioms congestionStepOk_of_timerExpired

end TcpLayerTopDataProcTail
