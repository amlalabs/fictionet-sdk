import FictionetRouterCounted.order_merge_loop
import CoreProofs.Lemmas.CountedBound
import RouterProofs.Work.Common

/-! # Counted work bounds for route merge primitives

Proves step bounds for `routes::reverse`, `routes::rotate`,
`routes::lower_bound`, and `routes::merge`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router

set_option autoImplicit false

namespace RouterProofs.Work

/-- Helper: extract the integer quotient from `x / 2#usize = ok y`. -/
private theorem div2_val {x y : Usize} (h : x / 2#usize = ok y) : y.val = x.val / 2 := by
  obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (Usize.div_spec (x := x) (y := 2#usize) (by decide))
  have heq : z = y := Library.ok_inj (hz.symm.trans h)
  subst heq; simpa using hzv

/-- `order::reverse_loop` takes at most `(hi - lo) / 2 + 1` steps. -/
theorem routes_reverse_loop_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (lo hi : Usize) :
    Bounded (Counted.order.reverse_loop routes lo hi) ((hi.val - lo.val) / 2 + 1) := by
  generalize hk : hi.val - lo.val = k
  induction k using Nat.strong_induction_on generalizing routes lo hi with
  | _ k ih =>
    rw [Counted.order.reverse_loop]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte]
      have hltv : lo.val < hi.val := by scalar_tac
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_lift fun hi1 hhi1 => ?_
      have hhi1v : hi1.val = hi.val - 1 := by
        have := Library.sub_val hhi1; have h1 : (1#usize : Usize).val = 1 := rfl; omega
      by_cases hlt1 : lo < hi1
      · simp only [hlt1, ↓reduceIte]
        have hlt1v : lo.val < hi1.val := by scalar_tac
        refine Bounded.bind_lift fun routes1 _ => ?_
        refine Bounded.bind_lift fun lo1 hlo1 => ?_
        have hlo1v : lo1.val = lo.val + 1 := Library.add_val hlo1
        exact (ih (hi1.val - lo1.val) (by omega) routes1 lo1 hi1 rfl).mono (by omega)
      · simp only [hlt1, ↓reduceIte]
        have hge1 : hi1.val ≤ lo.val := by scalar_tac
        rw [Counted.order.reverse_loop]
        have hnot : ¬ (lo < hi1) := hlt1
        simp only [hnot, ↓reduceIte]
        exact Bounded.pure_le _ _
    · simp only [hlt, ↓reduceIte]
      exact Bounded.pure_le _ _

/-- `routes::reverse` takes at most `(hi - lo) / 2 + 2` steps. -/
theorem routes_reverse_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (lo hi : Usize) :
    Bounded (Counted.order.reverse routes lo hi) ((hi.val - lo.val) / 2 + 2) := by
  unfold Counted.order.reverse
  refine Bounded.bind_tick_sub ?_ (by omega)
  exact (routes_reverse_loop_bounded routes lo hi).mono (by omega)

/-- `routes::rotate` takes at most `(hi - lo) + 7` steps. -/
theorem routes_rotate_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (lo mid hi : Usize) :
    Bounded (Counted.order.rotate routes lo mid hi) ((hi.val - lo.val) + 7) := by
  unfold Counted.order.rotate
  refine Bounded.bind_tick_sub ?_ (by omega)
  by_cases h1 : lo < mid
  · simp only [h1, ↓reduceIte]
    have h1v : lo.val < mid.val := by scalar_tac
    by_cases h2 : mid < hi
    · simp only [h2, ↓reduceIte]
      have h2v : mid.val < hi.val := by scalar_tac
      refine Bounded.bind_sub (routes_reverse_bounded routes lo mid) (fun routes1 _ _ => ?_) (by omega)
      refine Bounded.bind_sub (routes_reverse_bounded routes1 mid hi) (fun routes2 _ _ => ?_) (by omega)
      exact (routes_reverse_bounded routes2 lo hi).mono (by omega)
    · simp only [h2, ↓reduceIte]
      exact Bounded.pure_le _ _
  · simp only [h1, ↓reduceIte]
    exact Bounded.pure_le _ _

theorem log2_half_lt {n : Nat} (hn : 2 ≤ n) :
    Nat.log 2 (n / 2) + 1 = Nat.log 2 n :=
  (Nat.log_of_one_lt_of_le (by decide) hn).symm

/-- Per-round step bound of `routes::lower_bound_loop`. -/
noncomputable abbrev lowerBoundRoundCost : Nat :=
  1 + Counted.order.key_lt.cost

theorem lowerBoundRoundCost_le : lowerBoundRoundCost ≤ 7 := by
  unfold lowerBoundRoundCost; cost_norm; omega

/-- `routes::lower_bound_loop` takes at most `(Nat.log 2 (hi - lo) + 1) * lowerBoundRoundCost` steps. -/
theorem routes_lower_bound_loop_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (lo hi : Usize) (pivot : fictionet_net.iface.types.Route) :
    Bounded (Counted.order.lower_bound_loop routes lo hi pivot)
      ((Nat.log 2 (hi.val - lo.val) + 1) * lowerBoundRoundCost) := by
  generalize hk : hi.val - lo.val = k
  induction k using Nat.strong_induction_on generalizing lo hi with
  | _ k ih =>
    subst hk
    rw [Counted.order.lower_bound_loop]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte]
      have hltv : lo.val < hi.val := by scalar_tac
      have hge1 : 1 + Counted.order.key_lt.cost ≤
          (Nat.log 2 (hi.val - lo.val) + 1) * lowerBoundRoundCost :=
        Nat.le_mul_of_pos_left _ (by omega)
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_lift fun diff hdiff => ?_
      have hdiffv : diff.val = hi.val - lo.val := by
        have := Library.sub_val hdiff; omega
      refine Bounded.bind_lift fun half hhalf => ?_
      have hhalfv : half.val = diff.val / 2 := div2_val hhalf
      refine Bounded.bind_lift fun mid hmid => ?_
      have hmidv : mid.val = lo.val + half.val := Library.add_val hmid
      refine Bounded.bind_lift fun pr _ => ?_
      rcases pr with ⟨_, r⟩
      dsimp only
      refine Bounded.bind_sub (Counted.order.key_lt.bounded r pivot) (fun b _ _ => ?_) (by omega)
      by_cases hb : b
      · simp only [hb, ↓reduceIte]
        refine Bounded.bind_lift fun lo1 hlo1 => ?_
        have hlo1v : lo1.val = mid.val + 1 := Library.add_val hlo1
        by_cases h1 : hi.val - lo.val = 1
        · have hdone : ¬ (lo1 < hi) := by scalar_tac
          rw [Counted.order.lower_bound_loop]
          simp only [hdone, ↓reduceIte]
          exact Bounded.pure_le _ _
        · have hge2 : 2 ≤ hi.val - lo.val := by omega
          have hlog : Nat.log 2 (hi.val - lo1.val) + 1 ≤ Nat.log 2 (hi.val - lo.val) := by
            have hle : hi.val - lo1.val ≤ (hi.val - lo.val) / 2 := by omega
            have := Nat.log_mono_right (b := 2) hle
            have := log2_half_lt hge2
            omega
          exact (ih (hi.val - lo1.val) (by omega) lo1 hi rfl).mono (by
            have hmul : (Nat.log 2 (hi.val - lo1.val) + 1) * lowerBoundRoundCost ≤
                Nat.log 2 (hi.val - lo.val) * lowerBoundRoundCost :=
              Nat.mul_le_mul_right lowerBoundRoundCost hlog
            have hexp : (Nat.log 2 (hi.val - lo.val) + 1) * lowerBoundRoundCost =
                Nat.log 2 (hi.val - lo.val) * lowerBoundRoundCost + (1 + Counted.order.key_lt.cost) := by
              rw [Nat.add_mul, Nat.one_mul]
            omega)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : hi.val - lo.val = 1
        · have hdone : ¬ (lo < mid) := by scalar_tac
          rw [Counted.order.lower_bound_loop]
          simp only [hdone, ↓reduceIte]
          exact Bounded.pure_le _ _
        · have hge2 : 2 ≤ hi.val - lo.val := by omega
          have hlog : Nat.log 2 (mid.val - lo.val) + 1 ≤ Nat.log 2 (hi.val - lo.val) := by
            have hle : mid.val - lo.val ≤ (hi.val - lo.val) / 2 := by omega
            have := Nat.log_mono_right (b := 2) hle
            have := log2_half_lt hge2
            omega
          exact (ih (mid.val - lo.val) (by omega) lo mid rfl).mono (by
            have hmul : (Nat.log 2 (mid.val - lo.val) + 1) * lowerBoundRoundCost ≤
                Nat.log 2 (hi.val - lo.val) * lowerBoundRoundCost :=
              Nat.mul_le_mul_right lowerBoundRoundCost hlog
            have hexp : (Nat.log 2 (hi.val - lo.val) + 1) * lowerBoundRoundCost =
                Nat.log 2 (hi.val - lo.val) * lowerBoundRoundCost + (1 + Counted.order.key_lt.cost) := by
              rw [Nat.add_mul, Nat.one_mul]
            omega)
    · simp only [hlt, ↓reduceIte]
      exact Bounded.pure_le _ _

/-- `routes::lower_bound` takes at most `1 + 7 * (Nat.log 2 (hi - lo) + 1)` steps. -/
theorem routes_lower_bound_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (lo hi : Usize) (pivot : fictionet_net.iface.types.Route) :
    Bounded (Counted.order.lower_bound routes lo hi pivot)
      (1 + 7 * (Nat.log 2 (hi.val - lo.val) + 1)) := by
  unfold Counted.order.lower_bound
  refine Bounded.bind_tick_sub ?_ (by omega)
  exact (routes_lower_bound_loop_bounded routes lo hi pivot).mono (by
    have hmul : (Nat.log 2 (hi.val - lo.val) + 1) * lowerBoundRoundCost ≤
        7 * (Nat.log 2 (hi.val - lo.val) + 1) := by
      calc (Nat.log 2 (hi.val - lo.val) + 1) * lowerBoundRoundCost
          ≤ (Nat.log 2 (hi.val - lo.val) + 1) * 7 := Nat.mul_le_mul_left _ lowerBoundRoundCost_le
        _ = 7 * (Nat.log 2 (hi.val - lo.val) + 1) := Nat.mul_comm _ _
    omega)

/-- Amortized potential of one SymMerge task `(l, m, h)`: two steps for each route at each halving of the left run, and
28 for each route of the left run, which pay for the search and the calls of the round that has it in the middle. -/
private def mergeTaskPot (t : Usize × Usize × Usize) : Nat :=
  if t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val then
    2 * (t.2.2.val - t.1.val) * (Nat.log 2 (t.2.1.val - t.1.val) + 1) + 28 * (t.2.1.val - t.1.val)
  else 0

/-- Sum of potentials of active stack entries `stack[0 .. sp)`. -/
private def mergeStackPot (stack : Array (Usize × Usize × Usize) 64#usize) (sp : Nat) : Nat :=
  ((stack.val.take sp).map mergeTaskPot).sum

private theorem stack_len_64 (stack : Array (Usize × Usize × Usize) 64#usize) :
    stack.val.length = 64 := by
  simp

private theorem mergeStackPot_push (stack : Array (Usize × Usize × Usize) 64#usize)
    (sp : Usize) (item : Usize × Usize × Usize) (hsp : sp.val < 64) :
    mergeStackPot (stack.set sp item) (sp.val + 1) =
      mergeStackPot stack sp.val + mergeTaskPot item := by
  unfold mergeStackPot
  have hlen : stack.val.length = 64 := stack_len_64 stack
  have htake : ((stack.val.set sp.val item).take (sp.val + 1)) =
      stack.val.take sp.val ++ [item] := by
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro i hi1 hi2
      rw [List.getElem_take]
      by_cases hil : i < sp.val
      · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp [hlen]; omega),
          List.getElem_take]
      · have hieq : i = sp.val := by simp [hlen] at hi1; omega
        subst hieq
        rw [List.getElem_set_self, List.getElem_append_right (by simp [hlen])]
        simp [hlen, show sp.val ≤ 64 by omega]
  rw [Array.set_val_eq, htake, List.map_append, List.sum_append]
  simp

private theorem mergeStackPot_pop (stack : Array (Usize × Usize × Usize) 64#usize)
    (sp : Nat) (hsp : 0 < sp) (hsp64 : sp ≤ 64) :
    mergeStackPot stack sp =
      mergeStackPot stack (sp - 1) +
        mergeTaskPot (stack.val[sp - 1]'(by have := stack_len_64 stack; omega)) := by
  unfold mergeStackPot
  have hlen : stack.val.length = 64 := stack_len_64 stack
  have htake : stack.val.take sp =
      stack.val.take (sp - 1) ++ [stack.val[sp - 1]'(by omega)] := by
    have := List.take_succ_eq_append_getElem (l := stack.val) (i := sp - 1) (by omega)
    rw [Nat.sub_add_cancel hsp] at this
    exact this
  rw [htake, List.map_append, List.sum_append]
  simp

private theorem seven_log2_le (n : Nat) : 7 * Nat.log 2 n ≤ n + 13 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases small : n < 14
    · exact (by decide : ∀ n < 14, 7 * Nat.log 2 n ≤ n + 13) n small
    · have := ih (n / 2) (by omega)
      have := log2_half_lt (n := n) (by omega)
      omega

private theorem lower_bound_val_bounds
    {routes : Slice (Usize × fictionet_net.iface.types.Route)}
    {lo hi m2 : Usize} {pivot : fictionet_net.iface.types.Route} {c : Nat}
    (hlo : lo.val ≤ hi.val)
    (hrun : (Counted.order.lower_bound routes lo hi pivot).run = ok (m2, c)) :
    lo.val ≤ m2.val ∧ m2.val ≤ hi.val := by
  have hok : fictionet_router.order.lower_bound routes lo hi pivot = ok m2 :=
    (Counted.order.lower_bound.erase routes lo hi pivot m2).mpr ⟨c, hrun⟩
  unfold fictionet_router.order.lower_bound at hok
  have hloop : ∀ (a b : Usize), a.val ≤ b.val →
      fictionet_router.order.lower_bound_loop routes a b pivot = ok m2 →
      a.val ≤ m2.val ∧ m2.val ≤ b.val := by
    intro a b hab
    generalize hk : b.val - a.val = k
    induction k using Nat.strong_induction_on generalizing a b with
    | _ k ih =>
      intro hres
      rw [fictionet_router.order.lower_bound_loop] at hres
      by_cases hlt : a < b
      · simp only [hlt, ↓reduceIte] at hres
        have hltv : a.val < b.val := by scalar_tac
        obtain ⟨diff, hdiff, hres⟩ := Library.bind_ok_inv hres
        obtain ⟨half, hhalf, hres⟩ := Library.bind_ok_inv hres
        obtain ⟨mid, hmid, hres⟩ := Library.bind_ok_inv hres
        obtain ⟨⟨_, r⟩, _, hres⟩ := Library.bind_ok_inv hres
        obtain ⟨flag, _, hres⟩ := Library.bind_ok_inv hres
        have hdiffv : diff.val = b.val - a.val := by have := Library.sub_val hdiff; omega
        have hhalfv : half.val = diff.val / 2 := div2_val hhalf
        have hmidv : mid.val = a.val + half.val := Library.add_val hmid
        cases flag with
        | true =>
          simp only [↓reduceIte] at hres
          obtain ⟨a1, ha1, hres⟩ := Library.bind_ok_inv hres
          have ha1v : a1.val = mid.val + 1 := Library.add_val ha1
          have ⟨h1, h2⟩ := ih (b.val - a1.val) (by omega) a1 b (by omega) rfl hres
          exact ⟨by omega, h2⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hres
          have ⟨h1, h2⟩ := ih (mid.val - a.val) (by omega) a mid (by omega) rfl hres
          exact ⟨h1, by omega⟩
      · simp only [hlt, ↓reduceIte, ok.injEq] at hres
        subst hres; exact ⟨Nat.le_refl _, hab⟩
  exact hloop lo hi hlo hok

/-- `routes::merge_loop` is bounded by the amortized potential `P`. -/
theorem routes_merge_loop_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (stack : Array (Usize × Usize × Usize) 64#usize)
    (sp l m h : Usize) (hsp : sp.val ≤ 64) :
    Bounded (Counted.order.merge_loop routes stack sp l m h)
      (mergeTaskPot (l, m, h) + mergeStackPot stack sp.val + sp.val + 1) := by
  generalize hpot : mergeTaskPot (l, m, h) + mergeStackPot stack sp.val + sp.val + 1 = pot
  induction pot using Nat.strong_induction_on generalizing routes stack sp l m h with
  | _ pot ih =>
    rw [Counted.order.merge_loop]
    by_cases hlm : l < m
    · simp only [hlm, ↓reduceIte]
      have hlmv : l.val < m.val := by scalar_tac
      refine Bounded.bind_tick_sub ?_ (by omega)
      by_cases hmh : m < h
      · simp only [hmh, ↓reduceIte]
        have hmhv : m.val < h.val := by scalar_tac
        refine Bounded.bind_lift fun diff hdiff => ?_
        have hdiffv : diff.val = m.val - l.val := by have := Library.sub_val hdiff; omega
        refine Bounded.bind_lift fun half hhalf => ?_
        have hhalfv : half.val = diff.val / 2 := div2_val hhalf
        refine Bounded.bind_lift fun m1 hm1 => ?_
        have hm1v : m1.val = l.val + half.val := Library.add_val hm1
        refine Bounded.bind_lift fun pr _ => ?_
        rcases pr with ⟨_, pivot⟩
        dsimp only
        have hcur_pot : mergeTaskPot (l, m, h) =
            2 * (h.val - l.val) * (Nat.log 2 (m.val - l.val) + 1) + 28 * (m.val - l.val) := by
          simp [mergeTaskPot, hlmv, hmhv]
        have hround : 2 * (h.val - l.val) + 28 ≤ mergeTaskPot (l, m, h) := by
          have : 2 * (h.val - l.val) ≤ 2 * (h.val - l.val) * (Nat.log 2 (m.val - l.val) + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          omega
        have hsearch := seven_log2_le (h.val - m.val)
        refine Bounded.bind_sub (routes_lower_bound_bounded routes m h pivot) (fun m2 c1 hrun1 => ?_) (by omega)
        have ⟨hm2_ge, hm2_le⟩ := lower_bound_val_bounds (by omega) hrun1
        refine Bounded.bind_sub ((routes_rotate_bounded routes m1 m m2).mono
          (by omega : m2.val - m1.val + 7 ≤ h.val - m1.val + 7)) (fun routes1 _ _ => ?_) (by omega)
        refine Bounded.bind_lift fun i2 hi2 => ?_
        have hi2v : i2.val = m2.val - m.val := by have := Library.sub_val hi2; omega
        refine Bounded.bind_lift fun p hp => ?_
        have hpv : p.val = m1.val + i2.val := Library.add_val hp
        refine Bounded.bind_lift fun rl hrl => ?_
        have hrlv : rl.val = p.val + 1 := Library.add_val hrl
        -- The two tasks left have a route less, and a halving less.
        have hchild_sum : mergeTaskPot (l, m1, p) + mergeTaskPot (rl, m2, h) +
            2 * (h.val - l.val) + 28 ≤ mergeTaskPot (l, m, h) := by
          by_cases hL1 : m.val - l.val = 1
          · have h1 : mergeTaskPot (l, m1, p) = 0 := by simp [mergeTaskPot]; omega
            have h2 : mergeTaskPot (rl, m2, h) = 0 := by simp [mergeTaskPot]; omega
            omega
          · have hlog_sub := log2_half_lt (n := m.val - l.val) (by omega)
            set d := Nat.log 2 (m.val - l.val)
            have hchild : ∀ a b c : Usize, b.val - a.val ≤ (m.val - l.val) / 2 →
                mergeTaskPot (a, b, c) ≤ 2 * (c.val - a.val) * d + 28 * (b.val - a.val) := by
              intro a b c hle
              unfold mergeTaskPot
              split_ifs
              · have := Nat.log_mono_right (b := 2) hle
                exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by dsimp only; omega)) _
              · exact Nat.zero_le _
            have hp1 := hchild l m1 p (by omega)
            have hp2 := hchild rl m2 h (by omega)
            have hsz : 2 * (p.val - l.val) * d + 2 * (h.val - rl.val) * d ≤ 2 * (h.val - l.val) * d := by
              rw [← Nat.add_mul]; exact Nat.mul_le_mul_right d (by omega)
            rw [hcur_pot, Nat.mul_add, Nat.mul_one]
            omega
        by_cases hpush1 : rl < m2
        · simp only [hpush1, ↓reduceIte]
          by_cases hpush2 : m2 < h
          · simp only [hpush2, ↓reduceIte]
            by_cases hsp64 : sp < 64#usize
            · simp only [hsp64, ↓reduceIte]
              have hsp_lt : sp.val < 64 := by scalar_tac
              have hright : rl.val < m2.val := by scalar_tac
              refine Bounded.bind_lift fun a ha => ?_
              have ha_eq : a = stack.set sp (rl, m2, h) := by
                have hlen_s : stack.length = 64 := stack_len_64 stack
                have ⟨z, hspec, heq⟩ := Library.ok_of_spec
                  (Array.update_spec stack sp (rl, m2, h) (by omega))
                have hza : z = a := Library.ok_inj (hspec.symm.trans ha)
                exact hza ▸ heq
              refine Bounded.bind_lift fun sp1 hsp1 => ?_
              have hsp1v : sp1.val = sp.val + 1 := Library.add_val hsp1
              have hsp_pot : mergeStackPot a sp1.val =
                  mergeStackPot stack sp.val + mergeTaskPot (rl, m2, h) := by
                rw [ha_eq, hsp1v]; exact mergeStackPot_push stack sp (rl, m2, h) hsp_lt
              exact (ih _ (by rw [hsp_pot, hsp1v]; omega) routes1 a sp1 l m1 p
                (by omega) rfl).mono (by rw [hsp_pot, hsp1v]; omega)
            · simp only [hsp64, ↓reduceIte]
              exact (ih _ (by omega) routes1 stack sp l m1 p hsp rfl).mono (by omega)
          · simp only [hpush2, ↓reduceIte]
            exact (ih _ (by omega) routes1 stack sp l m1 p hsp rfl).mono (by omega)
        · simp only [hpush1, ↓reduceIte]
          exact (ih _ (by omega) routes1 stack sp l m1 p hsp rfl).mono (by omega)
      · simp only [hmh, ↓reduceIte]
        have hcur0 : mergeTaskPot (l, m, h) = 0 := by
          have : ¬ (m.val < h.val) := by scalar_tac
          simp [mergeTaskPot, this]
        by_cases hsp0 : sp > 0#usize
        · simp only [hsp0, ↓reduceIte]
          have hsp_pos : 0 < sp.val := by scalar_tac
          refine Bounded.bind_lift fun sp1 hsp1 => ?_
          have hsp1v : sp1.val = sp.val - 1 := by
            have := Library.sub_val hsp1; have h1 : (1#usize : Usize).val = 1 := rfl; omega
          refine Bounded.bind_lift fun top htop => ?_
          rcases top with ⟨l1, m1, h1⟩
          dsimp only
          have hlen_s : stack.val.length = 64 := stack_len_64 stack
          have htop_eq : (l1, m1, h1) = stack.val[sp1.val]'(by omega) := by
            have ⟨z, hspec, heq⟩ := Library.ok_of_spec
              (Array.index_usize_spec stack sp1 (by show sp1.val < stack.val.length; omega))
            have hzt : z = (l1, m1, h1) := Library.ok_inj (hspec.symm.trans htop)
            exact hzt ▸ heq
          have hidx_eq : stack.val[sp.val - 1]'(by omega) = (l1, m1, h1) := by
            rw [htop_eq]; congr 1; omega
          have hpop := mergeStackPot_pop stack sp.val hsp_pos hsp
          rw [hidx_eq, ← hsp1v] at hpop
          exact (ih _ (by omega) routes stack sp1 l1 m1 h1 (by omega) rfl).mono (by omega)
        · simp only [hsp0, ↓reduceIte]
          exact Bounded.pure_le _ _
    · simp only [hlm, ↓reduceIte]
      have hcur0 : mergeTaskPot (l, m, h) = 0 := by
        have : ¬ (l.val < m.val) := by scalar_tac
        simp [mergeTaskPot, this]
      refine Bounded.bind_tick_sub ?_ (by omega)
      by_cases hsp0 : sp > 0#usize
      · simp only [hsp0, ↓reduceIte]
        have hsp_pos : 0 < sp.val := by scalar_tac
        refine Bounded.bind_lift fun sp1 hsp1 => ?_
        have hsp1v : sp1.val = sp.val - 1 := by
          have := Library.sub_val hsp1; have h1 : (1#usize : Usize).val = 1 := rfl; omega
        refine Bounded.bind_lift fun top htop => ?_
        rcases top with ⟨l1, m1, h1⟩
        dsimp only
        have hlen_s : stack.val.length = 64 := stack_len_64 stack
        have htop_eq : (l1, m1, h1) = stack.val[sp1.val]'(by omega) := by
          have ⟨z, hspec, heq⟩ := Library.ok_of_spec
            (Array.index_usize_spec stack sp1 (by show sp1.val < stack.val.length; omega))
          have hzt : z = (l1, m1, h1) := Library.ok_inj (hspec.symm.trans htop)
          exact hzt ▸ heq
        have hidx_eq : stack.val[sp.val - 1]'(by omega) = (l1, m1, h1) := by
          rw [htop_eq]; congr 1; omega
        have hpop := mergeStackPot_pop stack sp.val hsp_pos hsp
        rw [hidx_eq, ← hsp1v] at hpop
        exact (ih _ (by omega) routes stack sp1 l1 m1 h1 (by omega) rfl).mono (by omega)
      · simp only [hsp0, ↓reduceIte]
        exact Bounded.pure_le _ _

/-- `routes::merge` takes at most
`2 + 2 * (hi - lo) * (Nat.log 2 (mid - lo) + 1) + 28 * (mid - lo)` steps. -/
theorem routes_merge_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (lo mid hi : Usize) :
    Bounded (Counted.order.merge routes lo mid hi)
      (2 + (2 * (hi.val - lo.val) * (Nat.log 2 (mid.val - lo.val) + 1) + 28 * (mid.val - lo.val))) := by
  unfold Counted.order.merge
  refine Bounded.bind_tick_sub ?_ (by omega)
  have h0 : (0#usize).val = 0 := by decide
  have hsp : mergeStackPot (Array.repeat 64#usize (0#usize, 0#usize, 0#usize)) (0#usize).val = 0 := by
    simp [mergeStackPot, h0]
  have hpot : mergeTaskPot (lo, mid, hi) ≤
      2 * (hi.val - lo.val) * (Nat.log 2 (mid.val - lo.val) + 1) + 28 * (mid.val - lo.val) := by
    unfold mergeTaskPot; dsimp only; split_ifs <;> omega
  exact (routes_merge_loop_bounded routes _ 0#usize lo mid hi (by omega)).mono (by
    rw [hsp, h0]; omega)

end RouterProofs.Work
