import FictionetRouter.Groups.order_rotate
import FictionetRouter.Groups.order_lower_bound_loop
import RouterProofs.Effect.Routes.Order

/-! # Block operations for route sorting

Proves functional specifications for `routes::reverse`, `routes::rotate`,
`routes::lower_bound`, and subslice helpers. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Routes

/-- Contiguous subslice `l[lo .. hi)`. -/
def sub {α : Type _} (l : List α) (lo hi : Nat) : List α :=
  (l.drop lo).take (hi - lo)

theorem sub_length {α : Type _} {l : List α} {lo hi : Nat} (_hlo : lo ≤ hi) (hhi : hi ≤ l.length) :
    (sub l lo hi).length = hi - lo := by
  unfold sub; simp; omega

theorem sub_getElem {α : Type _} {l : List α} {lo hi i : Nat}
    (hi_lt : i < (sub l lo hi).length) :
    (sub l lo hi)[i]'hi_lt = l[lo + i]'(by unfold sub at hi_lt; simp at hi_lt; omega) := by
  dsimp only [sub] at hi_lt ⊢
  rw [List.getElem_take, List.getElem_drop]

theorem sub_empty {α : Type _} (l : List α) (lo : Nat) : sub l lo lo = [] := by
  unfold sub; simp

theorem sub_all {α : Type _} (l : List α) : sub l 0 l.length = l := by
  unfold sub; simp

theorem list_split_sub {α : Type _} (l : List α) {lo hi : Nat}
    (hlo : lo ≤ hi) (_hhi : hi ≤ l.length) :
    l = l.take lo ++ sub l lo hi ++ l.drop hi := by
  unfold sub
  have h1 : l.drop lo = (l.drop lo).take (hi - lo) ++ (l.drop lo).drop (hi - lo) :=
    (List.take_append_drop (hi - lo) (l.drop lo)).symm
  have h2 : (l.drop lo).drop (hi - lo) = l.drop hi := by
    rw [List.drop_drop]; congr 1; omega
  rw [h2] at h1
  conv_lhs => rw [← List.take_append_drop lo l, h1]
  rw [List.append_assoc]

theorem sub_append_sub {α : Type _} (l : List α) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ l.length) :
    sub l a b ++ sub l b c = sub l a c := by
  apply List.ext_getElem
  · rw [List.length_append, sub_length hab (by omega), sub_length hbc hc, sub_length (by omega) hc]
    omega
  · intro i hi1 hi2
    rw [sub_getElem hi2]
    by_cases hlt : i < (sub l a b).length
    · rw [List.getElem_append_left hlt, sub_getElem hlt]
    · rw [List.getElem_append_right (Nat.not_lt.mp hlt), sub_getElem]
      have hlen : (sub l a b).length = b - a := sub_length hab (by omega)
      congr 1; omega

private theorem swap_slice {α : Type} (s : Slice α) (a b : Usize)
    (ha : a.val < s.length) (hb : b.val < s.length) :
    ∃ s', core.slice.Slice.swap s a b = ok s' ∧ s'.length = s.length ∧
      ∀ (k : Nat) (hk : k < s.length) (hk' : k < s'.length),
        s'.val[k]'hk' =
          if k = a.val then s.val[b.val]'(by show b.val < s.length; exact hb)
          else if k = b.val then s.val[a.val]'(by show a.val < s.length; exact ha)
          else s.val[k]'(by show k < s.length; exact hk) := by
  obtain ⟨av, hreadA, hav⟩ := Library.ok_of_spec (Slice.index_usize_spec s a ha)
  obtain ⟨bv, hreadB, hbv⟩ := Library.ok_of_spec (Slice.index_usize_spec s b hb)
  obtain ⟨one, hwA, hone⟩ := Library.ok_of_spec (Slice.update_spec s a bv ha)
  obtain ⟨two, hwB, htwo⟩ := Library.ok_of_spec
    (Slice.update_spec one b av (by rw [hone, Slice.set_length]; exact hb))
  have hlen : two.length = s.length := by rw [htwo, hone]; simp
  refine ⟨two, by simp only [core.slice.Slice.swap, hreadA, hreadB, hwA, hwB, bind_tc_ok],
    hlen, fun k hk hk' => ?_⟩
  subst two; subst one
  simp only [Slice.set_val_eq]
  by_cases hkb : k = b.val
  · subst hkb
    by_cases hab : b.val = a.val
    · rw [List.getElem_set_self, hav]; simp only [hab, ↓reduceIte]
    · rw [List.getElem_set_self, hav]; simp only [hab, ↓reduceIte]
  · rw [List.getElem_set_ne (Ne.symm hkb)]
    by_cases hka : k = a.val
    · subst hka
      rw [List.getElem_set_self, hbv]; simp only [↓reduceIte]
    · rw [List.getElem_set_ne (Ne.symm hka)]; simp only [hka, hkb, ↓reduceIte]

/-- `routes::reverse_loop` reverses `routes[lo .. hi)` in place. -/
theorem reverse_loop_spec
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (lo hi : Usize)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ routes.length) :
    ∃ routes', order.reverse_loop routes lo hi = ok routes' ∧
      routes'.length = routes.length ∧
      routes'.val = routes.val.take lo.val ++ (sub routes.val lo.val hi.val).reverse ++
        routes.val.drop hi.val := by
  generalize hk : hi.val - lo.val = k
  induction k using Nat.strong_induction_on generalizing routes lo hi with
  | _ k ih =>
    by_cases hlt : lo.val < hi.val
    · have hlt_u : lo < hi := by scalar_tac
      obtain ⟨hi1, hhi1, hhi1v⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := hi) (y := 1#usize) (by scalar_tac))
      have hhi1_eq : hi1.val = hi.val - 1 := by scalar_tac
      by_cases hlt1 : lo.val < hi1.val
      · have hlt1_u : lo < hi1 := by scalar_tac
        obtain ⟨routes1, hswap, hlen1, hget1⟩ := swap_slice routes lo hi1 (by omega) (by omega)
        have hlo1_lt : lo.val + 1 ≤ Usize.max := by
          have : hi.val ≤ Usize.max := by
            have := hi.hBounds; scalar_tac
          omega
        obtain ⟨lo1, hlo1, hlo1v⟩ := Library.ok_of_spec
          (Usize.add_spec (x := lo) (y := 1#usize) hlo1_lt)
        have hlo1_eq : lo1.val = lo.val + 1 := by scalar_tac
        obtain ⟨routes', hrec, hlen', hval'⟩ :=
          ih (hi1.val - lo1.val) (by omega) routes1 lo1 hi1 (by omega) (by omega) rfl
        refine ⟨routes', ?_, by omega, ?_⟩
        · rw [order.reverse_loop]
          simp only [hlt_u, ↓reduceIte, hhi1, bind_ok, hlt1_u, hswap, hlo1]
          exact hrec
        · have hrl : routes.val.length = routes.length := rfl
          have hrl1 : routes1.val.length = routes1.length := rfl
          have hlen_rhs : (routes.val.take lo.val ++ (sub routes.val lo.val hi.val).reverse ++
              routes.val.drop hi.val).length = routes.length := by
            simp only [List.length_append, List.length_take, List.length_reverse,
              List.length_drop, sub_length hlo hhi, hrl]; omega
          apply List.ext_getElem
          · rw [show routes'.val.length = routes'.length from rfl, hlen', hlen1, hlen_rhs]
          · intro idx hidx1 hidx2
            have hidx : idx < routes.length := by omega
            have hget_rhs : (routes.val.take lo.val ++ (sub routes.val lo.val hi.val).reverse ++
                routes.val.drop hi.val)[idx]'hidx2 =
                if _ : idx < lo.val then routes.val[idx]'(by omega)
                else if _ : idx < hi.val then routes.val[lo.val + (hi.val - 1 - idx)]'(by omega)
                else routes.val[idx]'(by omega) := by
              have htake_len : (routes.val.take lo.val).length = lo.val := by
                simp only [List.length_take, hrl]; omega
              have hsub_len : (sub routes.val lo.val hi.val).length = hi.val - lo.val :=
                sub_length hlo hhi
              have hrev_len : (sub routes.val lo.val hi.val).reverse.length = hi.val - lo.val := by
                rw [List.length_reverse, hsub_len]
              have hab_len : (routes.val.take lo.val ++ (sub routes.val lo.val hi.val).reverse).length =
                  hi.val := by
                rw [List.length_append, htake_len, hrev_len]; omega
              by_cases h2 : idx < hi.val
              · rw [List.getElem_append_left (by omega)]
                by_cases h1 : idx < lo.val
                · rw [List.getElem_append_left (by omega), List.getElem_take, dite_eq_left h1]
                · rw [List.getElem_append_right (by omega), dite_eq_right h1, dite_eq_left h2,
                    List.getElem_reverse, sub_getElem]
                  congr 1; omega
              · have h1 : ¬ idx < lo.val := by omega
                rw [List.getElem_append_right (by omega), dite_eq_right h1, dite_eq_right h2, List.getElem_drop]
                congr 1; omega
            have hget_lhs : routes'.val[idx]'hidx1 =
                if _ : idx < lo1.val then routes1.val[idx]'(by omega)
                else if _ : idx < hi1.val then routes1.val[lo1.val + (hi1.val - 1 - idx)]'(by omega)
                else routes1.val[idx]'(by omega) := by
              have hidx1' : idx < (routes1.val.take lo1.val ++
                  (sub routes1.val lo1.val hi1.val).reverse ++ routes1.val.drop hi1.val).length := by
                rw [← hval']; exact hidx1
              have heq_idx : routes'.val[idx]'hidx1 =
                  (routes1.val.take lo1.val ++ (sub routes1.val lo1.val hi1.val).reverse ++
                    routes1.val.drop hi1.val)[idx]'hidx1' := by
                congr 1
              rw [heq_idx]
              have htake_len : (routes1.val.take lo1.val).length = lo1.val := by
                simp only [List.length_take, hrl1]; omega
              have hsub_len : (sub routes1.val lo1.val hi1.val).length = hi1.val - lo1.val :=
                sub_length (by omega) (by omega)
              have hrev_len : (sub routes1.val lo1.val hi1.val).reverse.length = hi1.val - lo1.val := by
                rw [List.length_reverse, hsub_len]
              have hab_len : (routes1.val.take lo1.val ++ (sub routes1.val lo1.val hi1.val).reverse).length =
                  hi1.val := by
                rw [List.length_append, htake_len, hrev_len]; omega
              by_cases h2 : idx < hi1.val
              · rw [List.getElem_append_left (by omega)]
                by_cases h1 : idx < lo1.val
                · rw [List.getElem_append_left (by omega), List.getElem_take, dite_eq_left h1]
                · rw [List.getElem_append_right (by omega), dite_eq_right h1, dite_eq_left h2,
                    List.getElem_reverse, sub_getElem]
                  congr 1; omega
              · have h1 : ¬ idx < lo1.val := by omega
                rw [List.getElem_append_right (by omega), dite_eq_right h1, dite_eq_right h2, List.getElem_drop]
                congr 1; omega
            rw [hget_lhs, hget_rhs]
            by_cases h1 : idx < lo.val
            · simp only [h1, ↓reduceDIte, show idx < lo1.val by omega]
              rw [hget1 idx hidx (by omega)]; simp [show idx ≠ lo.val by omega, show idx ≠ hi1.val by omega]
            · by_cases h2 : idx = lo.val
              · subst h2
                simp only [Nat.lt_irrefl, ↓reduceDIte, show lo.val < lo1.val by omega, hlt]
                rw [hget1 lo.val hidx (by omega)]; simp only [↓reduceIte]
                congr 1; omega
              · by_cases h3 : idx < hi1.val
                · simp only [h1, show ¬ (idx < lo1.val) by omega, h3, ↓reduceDIte,
                    show idx < hi.val by omega]
                  rw [hget1 (lo1.val + (hi1.val - 1 - idx)) (by omega) (by omega)]
                  simp only [show lo1.val + (hi1.val - 1 - idx) ≠ lo.val by omega,
                    show lo1.val + (hi1.val - 1 - idx) ≠ hi1.val by omega, ↓reduceIte]
                  congr 1; omega
                · by_cases h4 : idx = hi1.val
                  · subst h4
                    simp only [h1, show ¬ (hi1.val < lo1.val) by omega, h3, ↓reduceDIte,
                      show hi1.val < hi.val by omega]
                    rw [hget1 hi1.val hidx (by omega)]
                    simp only [show hi1.val ≠ lo.val by omega, ↓reduceIte]
                    congr 1; omega
                  · simp only [h1, show ¬ (idx < lo1.val) by omega, h3,
                      show ¬ (idx < hi.val) by omega, ↓reduceDIte]
                    rw [hget1 idx hidx (by omega)]
                    simp [show idx ≠ lo.val by omega, show idx ≠ hi1.val by omega]
      · have hhi1_eq' : hi1 = lo := UScalar.eq_of_val_eq (by omega)
        have hlt1_u : ¬ (lo < hi1) := by scalar_tac
        have hlt_base : ¬ (lo < hi1) := hlt1_u
        refine ⟨routes, ?_, rfl, ?_⟩
        · rw [order.reverse_loop]
          simp only [hlt_u, ↓reduceIte, hhi1, bind_ok, hlt1_u]
          rw [order.reverse_loop]
          simp only [hlt_base, ↓reduceIte]
        · have hsub1 : (sub routes.val lo.val hi.val).length = 1 := by
            rw [sub_length hlo hhi]; omega
          have hrev1 : (sub routes.val lo.val hi.val).reverse = sub routes.val lo.val hi.val := by
            cases hsub : sub routes.val lo.val hi.val with
            | nil => simp [hsub] at hsub1
            | cons x xs =>
              cases xs with
              | nil => rfl
              | cons y ys => simp [hsub] at hsub1
          rw [hrev1]
          exact list_split_sub routes.val hlo hhi
    · have heq : hi.val = lo.val := by omega
      have hlt_u : ¬ (lo < hi) := by scalar_tac
      refine ⟨routes, ?_, rfl, ?_⟩
      · rw [order.reverse_loop]; simp only [hlt_u, ↓reduceIte]
      · rw [heq, sub_empty, List.reverse_nil, List.append_nil, List.take_append_drop]

/-- `routes::rotate` swaps adjacent blocks `routes[lo .. mid)` and `routes[mid .. hi)`. -/
theorem rotate_spec
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (lo mid hi : Usize)
    (hlo : lo.val ≤ mid.val) (hmid : mid.val ≤ hi.val) (hhi : hi.val ≤ routes.length) :
    ∃ routes', order.rotate routes lo mid hi = ok routes' ∧
      routes'.length = routes.length ∧
      routes'.val = routes.val.take lo.val ++ sub routes.val mid.val hi.val ++
        sub routes.val lo.val mid.val ++ routes.val.drop hi.val := by
  unfold order.rotate
  by_cases h1 : lo.val < mid.val
  · have h1u : lo < mid := by scalar_tac
    by_cases h2 : mid.val < hi.val
    · have h2u : mid < hi := by scalar_tac
      obtain ⟨r1, hr1, hlen1, hval1⟩ := reverse_loop_spec routes lo mid hlo (by omega)
      obtain ⟨r2, hr2, hlen2, hval2⟩ := reverse_loop_spec r1 mid hi hmid (by omega)
      obtain ⟨r3, hr3, hlen3, hval3⟩ := reverse_loop_spec r2 lo hi (by omega) (by omega)
      have hrl : routes.val.length = routes.length := rfl
      set P := routes.val.take lo.val
      set A := sub routes.val lo.val mid.val
      set B := sub routes.val mid.val hi.val
      set S := routes.val.drop hi.val
      have hP : P.length = lo.val := by simp only [P, List.length_take, hrl]; omega
      have hA : A.length = mid.val - lo.val := sub_length hlo (by omega)
      have hB : B.length = hi.val - mid.val := sub_length hmid hhi
      have hdrop_mid : routes.val.drop mid.val = B ++ S := by
        have h := list_split_sub routes.val hmid hhi
        have htake_drop : routes.val = routes.val.take mid.val ++ routes.val.drop mid.val :=
          (List.take_append_drop mid.val routes.val).symm
        rw [List.append_assoc] at h
        have hlen_t : (routes.val.take mid.val).length = (routes.val.take mid.val).length := rfl
        exact List.append_cancel_left (htake_drop.symm.trans h)
      have hr1_eq : r1.val = P ++ A.reverse ++ B ++ S := by
        rw [hval1, hdrop_mid]; simp [P, A, List.append_assoc]
      have hr1_take : r1.val.take mid.val = P ++ A.reverse := by
        rw [hr1_eq, List.append_assoc, List.append_assoc]
        have hlen_pa : (P ++ A.reverse).length = mid.val := by simp [hP, hA]; omega
        rw [← List.append_assoc P A.reverse, List.take_left' hlen_pa]
      have hr1_sub : sub r1.val mid.val hi.val = B := by
        rw [hr1_eq]
        unfold sub
        have hlen_pa : (P ++ A.reverse).length = mid.val := by simp [hP, hA]; omega
        rw [List.append_assoc (P ++ A.reverse) B S, List.drop_left' hlen_pa,
          List.take_left' hB]
      have hr1_drop : r1.val.drop hi.val = S := by
        rw [hr1_eq]
        have hlen_pab : (P ++ A.reverse ++ B).length = hi.val := by simp [hP, hA, hB]; omega
        rw [List.drop_left' hlen_pab]
      have hr2_eq : r2.val = P ++ A.reverse ++ B.reverse ++ S := by
        rw [hval2, hr1_take, hr1_sub, hr1_drop]
      have hr2_take : r2.val.take lo.val = P := by
        rw [hr2_eq, List.append_assoc, List.append_assoc, List.take_left' hP]
      have hr2_sub : sub r2.val lo.val hi.val = A.reverse ++ B.reverse := by
        rw [hr2_eq]
        unfold sub
        have hlen_ab : (A.reverse ++ B.reverse).length = hi.val - lo.val := by
          simp [hA, hB]; omega
        rw [List.append_assoc P A.reverse, List.append_assoc P (A.reverse ++ B.reverse) S,
          List.drop_left' hP, List.take_left' hlen_ab]
      have hr2_drop : r2.val.drop hi.val = S := by
        rw [hr2_eq]
        have hlen_pab : (P ++ A.reverse ++ B.reverse).length = hi.val := by
          simp [hP, hA, hB]; omega
        rw [List.drop_left' hlen_pab]
      refine ⟨r3, ?_, by omega, ?_⟩
      · simp only [h1u, h2u, ↓reduceIte, order.reverse, hr1, hr2, hr3, bind_ok]
      · rw [hval3, hr2_take, hr2_sub, hr2_drop, List.reverse_append,
          List.reverse_reverse, List.reverse_reverse]
        simp [P, A, B, S, List.append_assoc]
    · have h2u : ¬ (mid < hi) := by scalar_tac
      have heq : mid.val = hi.val := by omega
      refine ⟨routes, by simp only [h1u, h2u, ↓reduceIte], rfl, ?_⟩
      rw [heq, sub_empty, List.append_nil]
      exact list_split_sub routes.val (by omega) hhi
  · have h1u : ¬ (lo < mid) := by scalar_tac
    have heq : lo.val = mid.val := by omega
    refine ⟨routes, by simp only [h1u, ↓reduceIte], rfl, ?_⟩
    rw [heq, sub_empty, List.append_nil]
    exact list_split_sub routes.val hmid hhi

/-- Swapping two blocks whose keys are strictly separated preserves every
key-filtered subsequence. -/
theorem filter_swap_disjoint {α : Type _} (p : α → Bool) (A B : List α)
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, ¬ (p a = true ∧ p b = true)) :
    (B ++ A).filter p = (A ++ B).filter p := by
  rw [List.filter_append, List.filter_append]
  by_cases hA : A.filter p = []
  · rw [hA, List.append_nil, List.nil_append]
  · have hB : B.filter p = [] := by
      cases hBf : B.filter p with
      | nil => rfl
      | cons b _ =>
        cases hAf : A.filter p with
        | nil => exact absurd hAf hA
        | cons a _ =>
          have ha : a ∈ A.filter p := by rw [hAf]; exact List.mem_cons_self ..
          have hb : b ∈ B.filter p := by rw [hBf]; exact List.mem_cons_self ..
          rw [List.mem_filter] at ha hb
          exact absurd ⟨ha.2, hb.2⟩ (hdisj a ha.1 b hb.1)
    rw [hB, List.append_nil, List.nil_append]

private theorem lower_bound_loop_spec
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (lo0 hi0 lo hi : Usize) (pivot : fictionet_net.iface.types.Route)
    (hlo0 : lo0.val ≤ lo.val) (hlo : lo.val ≤ hi.val)
    (hhi : hi.val ≤ hi0.val) (hhi0 : hi0.val ≤ routes.length)
    (hSorted : (sub routes.val lo0.val hi0.val).Pairwise entryKeyLe)
    (hLeft : ∀ (i : Nat) (hi_ : lo0.val ≤ i ∧ i < lo.val),
      routeKeyLt (routes.val[i]'(by show i < routes.length; omega)).2 pivot)
    (hRight : ∀ (i : Nat) (hi_ : hi.val ≤ i ∧ i < hi0.val),
      routeKeyLe pivot (routes.val[i]'(by show i < routes.length; omega)).2) :
    ∃ m2 : Usize, order.lower_bound_loop routes lo hi pivot = ok m2 ∧
      lo0.val ≤ m2.val ∧ m2.val ≤ hi0.val ∧
      (∀ (i : Nat) (_ : lo0.val ≤ i ∧ i < m2.val) (hlt_r : i < routes.length),
        routeKeyLt (routes.val[i]'hlt_r).2 pivot) ∧
      (∀ (i : Nat) (hi_ : m2.val ≤ i ∧ i < hi0.val),
        routeKeyLe pivot (routes.val[i]'(by show i < routes.length; omega)).2) := by
  have hrl : routes.val.length = routes.length := rfl
  generalize hk : hi.val - lo.val = k
  induction k using Nat.strong_induction_on generalizing lo hi with
  | _ k ih =>
    by_cases hlt : lo.val < hi.val
    · have hlt_u : lo < hi := by scalar_tac
      obtain ⟨diff, hdiff, hdiffv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := hi) (y := lo) (by scalar_tac))
      obtain ⟨half, hhalf, hhalfv⟩ := Library.ok_of_spec
        (Usize.div_spec (x := diff) (y := 2#usize) (by decide))
      have hmid_le : lo.val + half.val ≤ Usize.max := by
        have hhi_max : hi.val ≤ Usize.max := by
          have := hi.hBounds; scalar_tac
        have hdiff_eq : diff.val = hi.val - lo.val := by scalar_tac
        have hhalf_eq : half.val = diff.val / 2 := by scalar_tac
        omega
      obtain ⟨mid, hmid, hmidv⟩ := Library.ok_of_spec
        (Usize.add_spec (x := lo) (y := half) hmid_le)
      have hmid_eq : mid.val = lo.val + (hi.val - lo.val) / 2 := by
        have hdiff_eq : diff.val = hi.val - lo.val := by scalar_tac
        have hhalf_eq : half.val = diff.val / 2 := by scalar_tac
        have hmid_eq' : mid.val = lo.val + half.val := by scalar_tac
        omega
      have hmid_lt : mid.val < routes.length := by omega
      obtain ⟨⟨port, r⟩, hidx, hr_eq⟩ := Library.ok_of_spec
        (Slice.index_usize_spec routes mid hmid_lt)
      have hkey := key_lt_spec r pivot
      by_cases hkp : routeKeyLt r pivot
      · have hmid1_le : mid.val + 1 ≤ Usize.max := by
          have hhi_max : hi.val ≤ Usize.max := by
            have := hi.hBounds; scalar_tac
          omega
        obtain ⟨lo1, hlo1, hlo1v⟩ := Library.ok_of_spec
          (Usize.add_spec (x := mid) (y := 1#usize) hmid1_le)
        have hlo1_eq : lo1.val = mid.val + 1 := by scalar_tac
        have hLeft' : ∀ (i : Nat) (hi_ : lo0.val ≤ i ∧ i < lo1.val),
            routeKeyLt (routes.val[i]'(by show i < routes.length; omega)).2 pivot := by
          intro i hi_
          by_cases him : i < mid.val
          · have hpw := List.pairwise_iff_getElem.mp hSorted (i - lo0.val) (mid.val - lo0.val)
              (by rw [sub_length (by omega) hhi0]; omega)
              (by rw [sub_length (by omega) hhi0]; omega) (by omega)
            rw [sub_getElem, sub_getElem] at hpw
            have h1 : routes.val[lo0.val + (i - lo0.val)]'(by omega) = routes.val[i]'(by omega) := by
              congr 1; omega
            have h2 : routes.val[lo0.val + (mid.val - lo0.val)]'(by omega) =
                routes.val[mid.val]'(by omega) := by
              congr 1; omega
            rw [h1, h2, ← hr_eq] at hpw
            exact routeKeyLt_of_le_of_lt hpw hkp
          · have hieq : i = mid.val := by omega
            subst hieq
            simpa [← hr_eq] using hkp
        obtain ⟨m2, hrec, h1, h2, h3, h4⟩ :=
          ih (hi.val - lo1.val) (by omega) lo1 hi (by omega) (by omega) hhi hLeft' hRight rfl
        refine ⟨m2, ?_, h1, h2, h3, h4⟩
        rw [order.lower_bound_loop]
        simp only [hlt_u, ↓reduceIte, hdiff, hhalf, hmid, hidx, bind_ok, uncurry_apply_pair,
          hkey, hkp, decide_true, hlo1]
        exact hrec
      · have hle_p : routeKeyLe pivot r := hkp
        have hRight' : ∀ (i : Nat) (hi_ : mid.val ≤ i ∧ i < hi0.val),
            routeKeyLe pivot (routes.val[i]'(by show i < routes.length; omega)).2 := by
          intro i hi_
          by_cases him : mid.val < i
          · have hpw := List.pairwise_iff_getElem.mp hSorted (mid.val - lo0.val) (i - lo0.val)
              (by rw [sub_length (by omega) hhi0]; omega)
              (by rw [sub_length (by omega) hhi0]; omega) (by omega)
            rw [sub_getElem, sub_getElem] at hpw
            have h1 : routes.val[lo0.val + (mid.val - lo0.val)]'(by omega) =
                routes.val[mid.val]'(by omega) := by
              congr 1; omega
            have h2 : routes.val[lo0.val + (i - lo0.val)]'(by omega) = routes.val[i]'(by omega) := by
              congr 1; omega
            rw [h1, h2, ← hr_eq] at hpw
            exact routeKeyLe_trans hle_p hpw
          · have hieq : i = mid.val := by omega
            subst hieq
            simpa [← hr_eq] using hle_p
        obtain ⟨m2, hrec, h1, h2, h3, h4⟩ :=
          ih (mid.val - lo.val) (by omega) lo mid hlo0 (by omega) (by omega) hLeft hRight' rfl
        refine ⟨m2, ?_, h1, h2, h3, h4⟩
        rw [order.lower_bound_loop]
        simp only [hlt_u, ↓reduceIte, hdiff, hhalf, hmid, hidx, bind_ok, uncurry_apply_pair,
          hkey, hkp, decide_false, Bool.false_eq_true]
        exact hrec
    · have heq : lo.val = hi.val := by omega
      have hlt_u : ¬ (lo < hi) := by scalar_tac
      refine ⟨lo, ?_, hlo0, by omega, fun i hi_ _ => hLeft i hi_, fun i hi_ => hRight i (by omega)⟩
      rw [order.lower_bound_loop]; simp only [hlt_u, ↓reduceIte]

/-- `routes::lower_bound` returns the first index in `[lo, hi)` with key `≥ pivot`. -/
theorem lower_bound_spec
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (lo hi : Usize) (pivot : fictionet_net.iface.types.Route)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ routes.length)
    (hSorted : (sub routes.val lo.val hi.val).Pairwise entryKeyLe) :
    ∃ m2 : Usize, order.lower_bound routes lo hi pivot = ok m2 ∧
      lo.val ≤ m2.val ∧ m2.val ≤ hi.val ∧
      (∀ (i : Nat) (_ : lo.val ≤ i ∧ i < m2.val) (hlt_r : i < routes.length),
        routeKeyLt (routes.val[i]'hlt_r).2 pivot) ∧
      (∀ (i : Nat) (hi_ : m2.val ≤ i ∧ i < hi.val),
        routeKeyLe pivot (routes.val[i]'(by show i < routes.length; omega)).2) :=
  lower_bound_loop_spec routes lo hi lo hi pivot (Nat.le_refl _) hlo (Nat.le_refl _) hhi hSorted
    (fun _ h => by omega) (fun _ h => by omega)

end RouterProofs.Routes
