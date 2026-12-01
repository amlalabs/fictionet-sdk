import TcpProtoSpec.Endpoint

/-! # TcpLayerTopLossRec7OfRound: `LossRecoveryOk` clause 7 from `RecoveryRoundOk`

The minimum-RTT window from a stream send with octets `i` (`minRttWindowCount`) lies inside
the recovery round from `i` (`recoveryRoundBound`): both count the stream sends with octets of
`i`'s episode from `i` on; the window ends at the first ACK covering a send from `i` on, which
also ends the round, or earlier; a round that ends by time instead (SACK, one smoothed RTT
after `i`) ends at a received entry no earlier than `i`'s time plus the least RTT sample, when
the smoothed RTT is at least that sample, so every send after it is past the window. -/

namespace TcpLayerTopLossRec7OfRound

open TcpProtoSpec

/-- A filter over `range A` is the filter over a longer `range N` that also asks `k < A`. -/
theorem range_filter_of_le {A N : Nat} (h : A ≤ N) (P : Nat → Bool) :
    (List.range A).filter P = (List.range N).filter (fun k => decide (k < A) && P k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.filter_append]
  have h2 : ((List.range d).map (A + ·)).filter (fun k => decide (k < A) && P k) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hk
    simp
  rw [h2, List.append_nil]
  apply List.filter_congr
  intro k hk
  simp [List.mem_range.mp hk]

/-- Counting over `range A` with `P` is at most counting over `range E` with `Q` when every
`k < A` that `P` takes is below `E` and taken by `Q`. -/
theorem count_le_of_imp {N A E : Nat} {P Q : Nat → Bool} (hA : A ≤ N) (hE : E ≤ N)
    (h : ∀ k, k < N → k < A → P k = true → k < E ∧ Q k = true) :
    ((List.range A).filter P).length ≤ ((List.range E).filter Q).length := by
  rw [range_filter_of_le hA, range_filter_of_le hE]
  have hsub : (List.range N).filter (fun k => decide (k < A) && P k) =
      ((List.range N).filter (fun k => decide (k < E) && Q k)).filter
        (fun k => decide (k < A) && P k) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro k hk
    cases hp : (decide (k < A) && P k) with
    | false => simp
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨h1, h2⟩ := h k (List.mem_range.mp hk) hp.1 hp.2
      simp [h1, h2]
  rw [hsub]
  exact List.length_filter_le _ _

/-- The first position of `range N` that `f` takes is at most any position `f` takes. -/
theorem find_getD_le {N j : Nat} {f : Nat → Bool} (hj : j < N) (hf : f j = true) :
    ((List.range N).find? f).getD N ≤ j := by
  cases h : (List.range N).find? f with
  | none =>
    exact absurd hf (by simpa using List.find?_eq_none.mp h j (List.mem_range.mpr hj))
  | some j' =>
    obtain ⟨-, -, hbefore⟩ := List.find?_range_eq_some.mp h
    simp only [Option.getD_some]
    by_contra hlt
    have := hbefore j (Nat.lt_of_not_le hlt)
    simp [hf] at this

theorem find_getD_le_length {N : Nat} {f : Nat → Bool} : ((List.range N).find? f).getD N ≤ N := by
  cases h : (List.range N).find? f with
  | none => simp
  | some j =>
    obtain ⟨-, hj, -⟩ := List.find?_range_eq_some.mp h
    exact Nat.le_of_lt (List.mem_range.mp hj)

/-- Below `N`, a position at or past the first one `f` takes has one `f` takes at or before it. -/
theorem find_getD_hit {N k : Nat} {f : Nat → Bool} (hk : k < N)
    (hle : ((List.range N).find? f).getD N ≤ k) : ∃ j, j ≤ k ∧ j < N ∧ f j = true := by
  cases h : (List.range N).find? f with
  | none => rw [h] at hle; simp at hle; omega
  | some j =>
    rw [h] at hle
    obtain ⟨hfj, hj, -⟩ := List.find?_range_eq_some.mp h
    exact ⟨j, by simpa using hle, List.mem_range.mp hj, hfj⟩

theorem recoveryAckEnd_le {a : Agreed} {tr : List (Entry Message)} {i : Nat} :
    recoveryAckEnd a tr i ≤ tr.length := by
  unfold recoveryAckEnd
  exact find_getD_le_length


/-! ## The smoothed RTT is at least the least RTT sample -/

theorem prefixes_snoc' {α : Type} (xs : List α) (e : α) :
    prefixes (xs ++ [e]) = prefixes xs ++ [(xs, e)] := by
  unfold prefixes
  have h : ∀ (acc l : List α),
      prefixesAux acc (l ++ [e]) = prefixesAux acc l ++ [(acc ++ l, e)] := by
    intro acc l
    induction l generalizing acc with
    | nil => simp [prefixesAux]
    | cons a t ih =>
      simp only [List.cons_append, prefixesAux]
      rw [ih (acc ++ [a])]
      simp [List.append_assoc]
  simpa using h [] xs

theorem minRttSample_snoc (tr : List (Entry Message)) (e : Entry Message) :
    minRttSample (tr ++ [e]) = (match e with
      | .rtt _ v => some (match minRttSample tr with | none => v | some m => min m v)
      | _ => minRttSample tr) := by
  unfold minRttSample
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e <;> rfl

theorem rtoStep_estimate (p : RtoProfile) (a : Agreed) (st : RtoState)
    (pre : List (Entry Message)) (e : Entry Message) :
    (rtoStep p a st (pre, e)).estimate = (match e with
      | .rtt _ r => some (match st.estimate with
          | none => ((r : Rat), (r : Rat) / 2)
          | some (s0, v0) => ((1 - p.alpha) * s0 + p.alpha * (r : Rat),
              (1 - p.beta) * v0 + p.beta * max (s0 - (r : Rat)) ((r : Rat) - s0)))
      | .rttCleared _ => none
      | _ => st.estimate) := by
  unfold rtoStep
  cases e with
  | rtt t r =>
    dsimp only
    cases st.estimate with
    | none => split <;> rfl
    | some sv => obtain ⟨s0, v0⟩ := sv; split <;> rfl
  | rttCleared t => dsimp only; split <;> rfl
  | timerExpired _ =>
    dsimp only
    split <;> (try split) <;> (try split) <;> rfl
  | _ => dsimp only; split <;> rfl

/-- Before the first RTT sample there is no estimate. -/
theorem estimate_none_of_minRttSample_none {p : RtoProfile} {a : Agreed} :
    ∀ tr : List (Entry Message), minRttSample tr = none → (rtoAfter p a tr).estimate = none := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton tr e ih =>
    intro hr
    have hrto : rtoAfter p a (tr ++ [e]) = rtoStep p a (rtoAfter p a tr) (tr, e) := by
      unfold rtoAfter
      rw [prefixes_snoc', List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [minRttSample_snoc] at hr
    rw [hrto, rtoStep_estimate]
    cases e with
    | rtt t v => cases hr
    | rttCleared t => rfl
    | _ => exact ih hr

/-- With no `.rttCleared` entry and `0 ≤ alpha ≤ 1`, once an RTT sample is logged the RFC 6298
estimate exists and its SRTT is at least the least sample: SRTT is a weighted mean of the
samples. -/
theorem srtt_ge_minRttSample {p : RtoProfile} {a : Agreed} (h0 : 0 ≤ p.alpha) (h1 : p.alpha ≤ 1) :
    ∀ tr : List (Entry Message), (∀ e ∈ tr, ∀ t, e ≠ .rttCleared t) →
      ∀ r, minRttSample tr = some r →
        ∃ s v, (rtoAfter p a tr).estimate = some (s, v) ∧ (r : Rat) ≤ s := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil => intro _ r h; simp [minRttSample] at h
  | append_singleton tr e ih =>
    intro hnc r hr
    have hnc' : ∀ e ∈ tr, ∀ t, e ≠ .rttCleared t :=
      fun e' he' => hnc e' (List.mem_append_left _ he')
    have hrto : rtoAfter p a (tr ++ [e]) = rtoStep p a (rtoAfter p a tr) (tr, e) := by
      unfold rtoAfter
      rw [prefixes_snoc', List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [minRttSample_snoc] at hr
    rw [hrto, rtoStep_estimate]
    cases e with
    | rtt t v =>
      simp only [Option.some.injEq] at hr
      cases hm : minRttSample tr with
      | none =>
        rw [hm] at hr; subst hr
        rw [estimate_none_of_minRttSample_none tr hm]
        exact ⟨_, _, rfl, le_refl _⟩
      | some m =>
        rw [hm] at hr; subst hr
        obtain ⟨s0, v0, he, hms⟩ := ih hnc' m hm
        rw [he]
        refine ⟨_, _, rfl, ?_⟩
        have hmin1 : ((min m v : Nat) : Rat) ≤ (m : Rat) := by exact_mod_cast Nat.min_le_left m v
        have hmin2 : ((min m v : Nat) : Rat) ≤ (v : Rat) := by exact_mod_cast Nat.min_le_right m v
        nlinarith
    | rttCleared t => exact absurd rfl (hnc _ (List.mem_append_right _ (List.mem_singleton_self _)) t)
    | _ =>
      obtain ⟨s0, v0, he, hms⟩ := ih hnc' r hr
      exact ⟨s0, v0, he, hms⟩

/-- **`LossRecoveryOk` clause 7 from the recovery rounds.** Every minimum-RTT window from a
stream send with octets counts no more than the round from it, given that log times do not
decrease and the smoothed RTT the round reads is at least the least RTT sample. -/
theorem lossRec7_of_recoveryRoundOk {a : Agreed} {tr : List (Entry Message)} {rto : RtoProfile}
    (hround : RecoveryRoundOk a tr rto)
    (htime : tr.Pairwise (fun x z => x.time ≤ z.time))
    (hrt : ∀ i r, minRttSample (tr.take i) = some r →
      (r : Rat) ≤ max 1 (((rtoAfter rto a (tr.take i)).estimate.map Prod.fst).getD rto.initial)) :
    ∀ i s n e r, tr[i]? = some (.sent s n) →
      streamSend a (proj (tr.take i)) s.seg = true → (lossEpisode a (tr.take i)).1 = some e →
      minRttSample (tr.take i) = some r → 0 < s.seg.segLen →
      minRttWindowCount a tr i s.t r ≤ max (e.segments / 2) 1 := by
  intro i s n e r hi hss he hmin hlen
  have hiN : i < tr.length := (List.getElem?_eq_some_iff.mp hi).1
  have hb : recoveryRoundBound a tr i rto = true := by
    unfold RecoveryRoundOk at hround
    rw [List.all_eq_true] at hround
    exact hround i (List.mem_range.mpr hiN)
  have hr := hrt i r hmin
  unfold recoveryRoundBound at hb
  rw [hi, he] at hb
  dsimp only at hb
  simp only [hss, decide_eq_true hlen, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    ite_false] at hb
  refine Nat.le_trans ?_ (of_decide_eq_true hb)
  unfold minRttWindowCount
  refine count_le_of_imp (N := tr.length) recoveryAckEnd_le find_getD_le_length ?_
  intro k hkN hkA hP
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨hik, hP⟩ := hP
  cases htk : tr[k]? with
  | none => rw [htk] at hP; cases hP
  | some ek =>
    rw [htk] at hP
    cases ek with
    | sent z nz =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
      obtain ⟨⟨⟨hzt, hzs⟩, hzl⟩, hzm⟩ := hP
      refine ⟨?_, ?_⟩
      · by_contra hcon
        obtain ⟨j, hjk, hjN, hfj⟩ := find_getD_hit hkN (Nat.le_of_not_lt hcon)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfj
        obtain ⟨hij, hfj⟩ := hfj
        cases htj : tr[j]? with
        | none => rw [htj] at hfj; cases hfj
        | some ej =>
          rw [htj] at hfj
          cases ej with
          | received y my =>
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hfj
            rcases hfj with hack | ⟨-, hel⟩
            · have hend : recoveryAckEndAt a tr i j = true := by
                simp [recoveryAckEndAt, htj, hij, hack]
              have := find_getD_le (f := recoveryAckEndAt a tr i) hjN hend
              unfold recoveryAckEnd at hkA
              omega
            · have hjne : j ≠ k := by intro h; subst h; rw [htj] at htk; cases htk
              have hjk' : j < k := Nat.lt_of_le_of_ne hjk hjne
              have hmono := List.pairwise_iff_getElem.mp htime j k hjN hkN hjk'
              have hj' := (List.getElem?_eq_some_iff.mp htj).2
              have hk' := (List.getElem?_eq_some_iff.mp htk).2
              rw [hj', hk'] at hmono
              simp only [Entry.time] at hmono
              have h1 : ((z.t : Nat) : Rat) < (s.t : Rat) + (r : Rat) := by exact_mod_cast hzt
              have h2 : ((y.t : Nat) : Rat) ≤ ((z.t : Nat) : Rat) := by exact_mod_cast hmono
              linarith
          | _ => cases hfj
      · simp [hik, hzs, hzl, hzm]
    | _ => cases hP

/-- **Producer of `EmitStreamOblResidual.lossRec7_ok` / `SentEndpointObl.lossRec7_ok`** (and
`LossRecoveryOk` clause 7) from `recovery_round_ok` on the same log: log times do not
decrease (`EntryTimesOk`), the log holds no `.rttCleared` (the layer never clears its estimate), and
`0 ≤ alpha ≤ 1`. -/
theorem lossRec7_of_round_noClear {a : Agreed} {tr : List (Entry Message)} {rto : RtoProfile}
    (h0 : 0 ≤ rto.alpha) (h1 : rto.alpha ≤ 1)
    (hround : RecoveryRoundOk a tr rto) (htimes : EntryTimesOk tr)
    (hnc : ∀ e ∈ tr, ∀ t, e ≠ .rttCleared t) :
    ∀ i s n e r, tr[i]? = some (.sent s n) →
      streamSend a (proj (tr.take i)) s.seg = true → (lossEpisode a (tr.take i)).1 = some e →
      minRttSample (tr.take i) = some r → 0 < s.seg.segLen →
      minRttWindowCount a tr i s.t r ≤ max (e.segments / 2) 1 := by
  have htime : tr.Pairwise (fun x z => x.time ≤ z.time) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    exact htimes i j hij _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
  refine lossRec7_of_recoveryRoundOk hround htime ?_
  intro i r hr
  obtain ⟨sm, v, he, hle⟩ := srtt_ge_minRttSample (a := a) h0 h1 (tr.take i)
    (fun e' he' => hnc e' (List.mem_of_mem_take he')) r hr
  rw [he]
  simp only [Option.map_some, Option.getD_some]
  exact le_trans hle (le_max_right _ _)

end TcpLayerTopLossRec7OfRound
