import TcpLayer.Lemmas.Late.RtoCap

/-! # The timeout only grows while nothing is measured

"The host MUST set RTO <- RTO * 2" (RFC 6298 5.5) at every expiry; only a measurement, or the end of the handshake after a
short timeout of the SYN (5.7), sets it anew. -/

open TcpProtoSpec TcpProtoSpec.HostForm
set_option autoImplicit false

namespace TcpLayerRtoWhole
variable {Message : Type} {p : RtoProfile} {cap : Rat} {a : Agreed}

theorem wholeRto_nonneg (is_ : p.cap = some cap) (start : 0 ≤ p.initial) (capped : p.initial ≤ cap) (floor : 0 ≤ p.floor)
    (tr : List (Entry Message)) : 0 ≤ (rtoAfter p a tr).rto ∧ 0 ≤ wholeRto p a tr := by
  have some_ : 0 ≤ cap := start.trans capped
  have bound (d : Rat) : 0 ≤ p.bound d := by
    rw [RtoProfile.bound, is_]; exact le_min some_ (floor.trans (le_max_left _ _))
  induction tr using List.reverseRecOn with
  | nil => exact ⟨start, start⟩
  | append_singleton pre e ih =>
    obtain ⟨low, whole⟩ := ih
    have twice {d : Rat} (low : 0 ≤ d) : 0 ≤ 2 * d := by linarith
    have exact_ : 0 ≤ (rtoAfter p a (pre ++ [e])).rto := by
      have data : (0 : Rat) ≤ 3000 := by norm_num
      rw [rtoAfter_snoc]
      generalize rtoAfter p a pre = st at low
      unfold rtoStep
      rw [is_]
      cases e <;> dsimp only <;> repeat' split
      all_goals with_reducible first | exact low | exact data | exact bound _ | exact le_min some_ (twice low)
    refine ⟨exact_, ?_⟩
    rw [wholeRto_snoc, is_]
    split
    · exact le_min (twice whole) some_
    split
    · exact bound _
    · split <;> assumption

/-- From the entry `n` on nothing is measured and the handshake does not end: the timeout is not shorter at the end. -/
theorem wholeRto_grows (is_ : p.cap = some cap) (start : 0 ≤ p.initial) (capped : p.initial ≤ cap) (floor : 0 ≤ p.floor)
    (data : 3000 ≤ cap) {tr : List (Entry Message)} {n : Nat} (quiet : ∀ k t r, n ≤ k → tr[k]? ≠ some (.rtt t r))
    (steady : ∀ m, n ≤ m → established a (proj (tr.take (m + 1))) = established a (proj (tr.take m))) :
    wholeRto p a (tr.take n) ≤ wholeRto p a tr := by
  suffices all : ∀ m, n ≤ m → wholeRto p a (tr.take n) ≤ wholeRto p a (tr.take m) by
    have := all (max n tr.length) (le_max_left _ _)
    rwa [List.take_of_length_le (le_max_right n tr.length)] at this
  intro m less
  induction m, less using Nat.le_induction with
  | base => exact le_refl _
  | succ m less ih =>
    refine ih.trans ?_
    by_cases inside : m < tr.length
    · have noSample : tr[m].isRtt = false := by
        cases e : tr[m] with
        | rtt t r => exact absurd (by rw [List.getElem?_eq_getElem inside, e]) (quiet m t r less)
        | _ => rfl
      have same := steady m less
      rw [← List.take_concat_get' _ _ inside] at same ⊢
      rw [wholeRto_snoc]
      split
      · rw [is_]
        refine le_min ?_ (wholeRto_le_cap is_ capped data a _).2
        linarith [(wholeRto_nonneg (a := a) is_ start capped floor (tr.take m)).2]
      · obtain ⟨more, kept⟩ := step_no_sample p a (tr.take m) noSample
        have rto : (rtoAfter p a (tr.take m ++ [tr[m]])).rto = (rtoAfter p a (tr.take m)).rto := by
          refine (kept (by omega)).elim (·.1) fun ⟨was, is⟩ => ?_
          rw [rtoAfter_snoc] at is
          unfold rtoStep at is
          simp only [same, Bool.and_assoc, Bool.and_not_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at is
          split at is <;> simp_all
          split at is <;> simp_all
        split
        · simp_all [Entry.isRtt]
        · rw [ite_eq_left rto]
    · rw [List.take_of_length_le (Nat.not_lt.mp inside), List.take_of_length_le (by omega)]

end TcpLayerRtoWhole
