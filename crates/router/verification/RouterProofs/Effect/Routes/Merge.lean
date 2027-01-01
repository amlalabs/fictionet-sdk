import FictionetRouter.Groups.order_merge_loop
import RouterProofs.Effect.Routes.Blocks

/-! # In-place stable merge specification

Proves functional correctness and key-order stability of iterative SymMerge
(`routes::merge`). -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Routes

private def depthBound (len : Nat) : Nat :=
  if len = 0 then 0 else Nat.log 2 len + 1

private theorem depthBound_le_64 {len : Nat} (hlen : len ≤ Usize.max) : depthBound len ≤ 64 := by
  unfold depthBound
  by_cases h0 : len = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hlt : len < 2 ^ 64 := by
      have : Usize.max < 2 ^ 64 := by
        rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
      omega
    have hlog : Nat.log 2 len < 64 := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr hlt
    omega

private theorem depthBound_half {len half : Nat} (hge : 2 ≤ len) (hhalf : half ≤ len / 2) :
    depthBound half + 1 ≤ depthBound len := by
  unfold depthBound
  have hne : len ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  by_cases h0 : half = 0
  · simp only [h0, ↓reduceIte]
    have : 1 ≤ Nat.log 2 len := by
      exact Nat.le_trans (by decide : 1 ≤ Nat.log 2 2) (Nat.log_mono_right hge)
    omega
  · simp only [h0, ↓reduceIte]
    have h1 : Nat.log 2 half ≤ Nat.log 2 (len / 2) := Nat.log_mono_right hhalf
    have h2 : Nat.log 2 len = Nat.log 2 (len / 2) + 1 := Nat.log_of_one_lt_of_le (by decide) hge
    omega

/-- Size of a pending SymMerge task (zero if either half is empty). -/
private def taskSize (t : Usize × Usize × Usize) : Nat :=
  if t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val then t.2.2.val - t.1.val else 0

/-- Sum of sizes of the active stack entries `stack[0 .. sp)`. -/
private def stackSizeSum (stack : Array (Usize × Usize × Usize) 64#usize) (sp : Nat) : Nat :=
  ((stack.val.take sp).map taskSize).sum

private theorem stack_len_64 (stack : Array (Usize × Usize × Usize) 64#usize) :
    stack.val.length = 64 := by
  simp

private theorem stackSizeSum_push (stack : Array (Usize × Usize × Usize) 64#usize)
    (sp : Usize) (item : Usize × Usize × Usize) (hsp : sp.val < 64) :
    stackSizeSum (stack.set sp item) (sp.val + 1) = stackSizeSum stack sp.val + taskSize item := by
  unfold stackSizeSum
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
        rw [List.getElem_set_self, List.getElem_append_right (List.length_take_le ..)]
        simp [hlen, show sp.val ≤ 64 by omega]
  rw [Array.set_val_eq, htake, List.map_append, List.sum_append]
  simp

private theorem stackSizeSum_pop (stack : Array (Usize × Usize × Usize) 64#usize)
    (sp : Nat) (hsp : 0 < sp) (hsp64 : sp ≤ 64) :
    stackSizeSum stack sp =
      stackSizeSum stack (sp - 1) + taskSize (stack.val[sp - 1]'(by have := stack_len_64 stack; omega)) := by
  unfold stackSizeSum
  have hlen : stack.val.length = 64 := stack_len_64 stack
  have htake : stack.val.take sp =
      stack.val.take (sp - 1) ++ [stack.val[sp - 1]'(by omega)] := by
    have := List.take_succ_eq_append_getElem (l := stack.val) (i := sp - 1) (by omega)
    rw [Nat.sub_add_cancel hsp] at this; exact this
  rw [htake, List.map_append, List.sum_append]
  simp

/-- Pair `(i, j)` crosses the midpoint of one of the pending merge tasks. -/
private def InPending (i j : Nat) (tasks : List (Usize × Usize × Usize)) : Prop :=
  ∃ t ∈ tasks, t.1.val ≤ i ∧ i < t.2.1.val ∧ t.2.1.val ≤ j ∧ j < t.2.2.val

/-- Active pending tasks: current `(l, m, h)` plus stack entries `0 .. sp`. -/
private def activeTasks (stack : Array (Usize × Usize × Usize) 64#usize) (sp : Nat)
    (l m h : Usize) : List (Usize × Usize × Usize) :=
  (l, m, h) :: stack.val.take sp

/-- Loop invariant for iterative SymMerge `routes::merge_loop`. -/
private structure MergeInv (orig : Slice (Usize × fictionet_net.iface.types.Route))
    (lo hi : Usize) (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (stack : Array (Usize × Usize × Usize) 64#usize) (sp l m h : Usize) : Prop where
  len_eq : routes.length = orig.length
  hi_le : hi.val ≤ routes.length
  take_eq : routes.val.take lo.val = orig.val.take lo.val
  drop_eq : routes.val.drop hi.val = orig.val.drop hi.val
  stable : ∀ k, (sub routes.val lo.val hi.val).filter (fun e => decide (entryKey e = k)) =
                (sub orig.val lo.val hi.val).filter (fun e => decide (entryKey e = k))
  sp_le : sp.val ≤ 64
  cur_bounds : lo.val ≤ l.val ∧ l.val ≤ m.val ∧ m.val ≤ h.val ∧ h.val ≤ hi.val
  cur_depth : depthBound (m.val - l.val) + sp.val ≤ 64
  stack_ok : ∀ (q : Nat) (hq : q < sp.val),
    let t := stack.val[q]'(by have := stack_len_64 stack; omega)
    lo.val ≤ t.1.val ∧ t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧ t.2.2.val ≤ hi.val ∧
      depthBound (t.2.1.val - t.1.val) + (q + 1) ≤ 64
  disjoint_cur : ∀ (q : Nat) (hq : q < sp.val),
    let t := stack.val[q]'(by have := stack_len_64 stack; omega)
    h.val ≤ t.1.val
  disjoint_stack : ∀ (q1 q2 : Nat) (hq1 : q1 < sp.val) (hq2 : q2 < sp.val),
    q1 < q2 →
      let t1 := stack.val[q1]'(by have := stack_len_64 stack; omega)
      let t2 := stack.val[q2]'(by have := stack_len_64 stack; omega)
      t2.2.2.val ≤ t1.1.val
  almost_sorted : ∀ (i j : Nat) (_ : lo.val ≤ i) (_ : i < j) (_ : j < hi.val),
    ¬ InPending i j (activeTasks stack sp.val l m h) →
    entryKeyLe (routes.val[i]'(by show i < routes.length; omega))
      (routes.val[j]'(by show j < routes.length; omega))

private theorem almost_sorted_sub {orig routes : Slice (Usize × fictionet_net.iface.types.Route)}
    {lo hi l m h : Usize} {stack : Array (Usize × Usize × Usize) 64#usize} {sp : Usize}
    (inv : MergeInv orig lo hi routes stack sp l m h) (a b : Nat)
    (ha : l.val ≤ a) (hab : a ≤ b) (hb : b ≤ h.val)
    (hside : b ≤ m.val ∨ m.val ≤ a) :
    (sub routes.val a b).Pairwise entryKeyLe := by
  have hcur := inv.cur_bounds
  have hhi_r := inv.hi_le
  have hrl : routes.val.length = routes.length := rfl
  rw [List.pairwise_iff_getElem]
  intro i j hi_lt hj_lt hij
  rw [sub_getElem hi_lt, sub_getElem hj_lt]
  have hlen : (sub routes.val a b).length = b - a := sub_length hab (by omega)
  apply inv.almost_sorted (a + i) (a + j) (by omega) (by omega) (by omega)
  rintro ⟨t, ht, h1, h2, h3, h4⟩
  rcases List.mem_cons.mp ht with rfl | ht'
  · dsimp only at h1 h2 h3 h4
    rcases hside with hbm | hma <;> omega
  · rw [List.mem_iff_getElem] at ht'
    obtain ⟨q, hq, hqt⟩ := ht'
    have hsp_le := inv.sp_le
    have hq_sp : q < sp.val := by have := stack_len_64 stack; simp [this] at hq; omega
    have hdisj := inv.disjoint_cur q hq_sp
    have hqt' : stack.val[q]'(by have := stack_len_64 stack; omega) = t := by
      simpa [List.getElem_take] using hqt
    rw [hqt'] at hdisj
    omega

private theorem merge_loop_spec
    (orig : Slice (Usize × fictionet_net.iface.types.Route)) (lo hi : Usize)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ orig.length)
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (stack : Array (Usize × Usize × Usize) 64#usize) (sp l m h : Usize)
    (inv : MergeInv orig lo hi routes stack sp l m h) :
    ∃ routes', order.merge_loop routes stack sp l m h = ok routes' ∧
      routes'.length = orig.length ∧
      routes'.val.take lo.val = orig.val.take lo.val ∧
      routes'.val.drop hi.val = orig.val.drop hi.val ∧
      StableSorted (sub orig.val lo.val hi.val) (sub routes'.val lo.val hi.val) := by
  generalize hmeas : 2 * (taskSize (l, m, h) + stackSizeSum stack sp.val) + sp.val = meas
  induction meas using Nat.strong_induction_on generalizing routes stack sp l m h with
  | _ meas ih =>
    have hcur := inv.cur_bounds
    have hlen_r := inv.len_eq
    by_cases hlm : l.val < m.val ∧ m.val < h.val
    · have hlm1 : l < m := by scalar_tac
      have hlm2 : m < h := by scalar_tac
      obtain ⟨diff, hdiff, hdiffv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := m) (y := l) (by scalar_tac))
      obtain ⟨half, hhalf, hhalfv⟩ := Library.ok_of_spec
        (Usize.div_spec (x := diff) (y := 2#usize) (by decide))
      have hm1_le : l.val + half.val ≤ Usize.max := by
        have hm_max : m.val ≤ Usize.max := by have := m.hBounds; scalar_tac
        have hd : diff.val = m.val - l.val := by scalar_tac
        have hh : half.val = diff.val / 2 := by scalar_tac
        omega
      obtain ⟨m1, hm1, hm1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := l) (y := half) hm1_le)
      have hm1_eq : m1.val = l.val + (m.val - l.val) / 2 := by
        have hd : diff.val = m.val - l.val := by scalar_tac
        have hh : half.val = diff.val / 2 := by scalar_tac
        have hm : m1.val = l.val + half.val := by scalar_tac
        omega
      obtain ⟨⟨pport, pivot⟩, hidx, hpiv_eq⟩ := Library.ok_of_spec
        (Slice.index_usize_spec routes m1 (by omega))
      have hRightSorted : (sub routes.val m.val h.val).Pairwise entryKeyLe :=
        almost_sorted_sub inv m.val h.val (by omega) (by omega) (by omega) (Or.inr (Nat.le_refl _))
      have hLeftSorted : (sub routes.val l.val m.val).Pairwise entryKeyLe :=
        almost_sorted_sub inv l.val m.val (by omega) (by omega) (by omega) (Or.inl (Nat.le_refl _))
      obtain ⟨m2, hm2, hm2_ge, hm2_le, hm2_lt, hm2_gep⟩ :=
        lower_bound_spec routes m h pivot (by omega) (by omega) hRightSorted
      obtain ⟨routes1, hrot, hlen1, hval1⟩ :=
        rotate_spec routes m1 m m2 (by omega) (by omega) (by omega)
      obtain ⟨d2, hd2, hd2v⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := m2) (y := m) (by scalar_tac))
      have hp_le : m1.val + d2.val ≤ Usize.max := by
        have hm2_max : m2.val ≤ Usize.max := by have := m2.hBounds; scalar_tac
        have hd : d2.val = m2.val - m.val := by scalar_tac
        omega
      obtain ⟨p, hp, hpv⟩ := Library.ok_of_spec (Usize.add_spec (x := m1) (y := d2) hp_le)
      have hp_eq : p.val = m1.val + (m2.val - m.val) := by
        have hd : d2.val = m2.val - m.val := by scalar_tac
        have hp' : p.val = m1.val + d2.val := by scalar_tac
        omega
      have hrl_le : p.val + 1 ≤ Usize.max := by
        have hm2_max : m2.val ≤ Usize.max := by have := m2.hBounds; scalar_tac
        omega
      obtain ⟨rl, hrl, hrlv⟩ := Library.ok_of_spec (Usize.add_spec (x := p) (y := 1#usize) hrl_le)
      have hrl_eq : rl.val = p.val + 1 := by scalar_tac
      -- Element-wise description of `routes1` after `rotate(m1, m, m2)`.
      have hrl_r : routes.val.length = routes.length := rfl
      have hrl_r1 : routes1.val.length = routes1.length := rfl
      have hget1 : ∀ (k : Nat) (hk : k < routes.length),
          routes1.val[k]'(by omega) =
            if _ : k < m1.val then routes.val[k]'hk
            else if _ : k < p.val then routes.val[m.val + (k - m1.val)]'(by omega)
            else if _ : k < m2.val then routes.val[m1.val + (k - p.val)]'(by omega)
            else routes.val[k]'hk := by
        intro k hk
        set P := routes.val.take m1.val
        set A := sub routes.val m1.val m.val
        set B := sub routes.val m.val m2.val
        set S := routes.val.drop m2.val
        have hP : P.length = m1.val := by simp only [P, List.length_take, hrl_r]; omega
        have hA : A.length = m.val - m1.val := sub_length (by omega) (by omega)
        have hB : B.length = m2.val - m.val := sub_length (by omega) (by omega)
        have hPB : (P ++ B).length = p.val := by rw [List.length_append, hP, hB]; omega
        have hPBA : (P ++ B ++ A).length = m2.val := by rw [List.length_append, hPB, hA]; omega
        have hk' : k < (P ++ B ++ A ++ S).length := by rw [← hval1]; omega
        have heq : routes1.val[k]'(by omega) = (P ++ B ++ A ++ S)[k]'hk' := by congr 1
        rw [heq]
        by_cases h3 : k < m2.val
        · rw [List.getElem_append_left (by omega)]
          by_cases h2 : k < p.val
          · rw [List.getElem_append_left (by omega)]
            by_cases h1 : k < m1.val
            · rw [List.getElem_append_left (by omega), List.getElem_take, dite_eq_left h1]
            · rw [List.getElem_append_right (by omega), dite_eq_right h1, dite_eq_left h2, sub_getElem]
              congr 1; omega
          · have h1 : ¬ k < m1.val := by omega
            rw [List.getElem_append_right (by omega), dite_eq_right h1, dite_eq_right h2,
              dite_eq_left h3, sub_getElem]
            congr 1; omega
        · have h1 : ¬ k < m1.val := by omega
          have h2 : ¬ k < p.val := by omega
          rw [List.getElem_append_right (by omega), dite_eq_right h1, dite_eq_right h2,
            dite_eq_right h3, List.getElem_drop]
          congr 1; omega
      -- Outer slices and key-filtered stability are preserved by `rotate`.
      have htake1 : routes1.val.take lo.val = orig.val.take lo.val := by
        rw [← inv.take_eq]
        apply List.ext_getElem
        · simp [hlen1]
        · intro k hk1 hk2
          rw [List.getElem_take, List.getElem_take, hget1 k (by simp at hk2; omega)]
          simp [show k < m1.val by simp at hk2; omega]
      have hdrop1 : routes1.val.drop hi.val = orig.val.drop hi.val := by
        rw [← inv.drop_eq]
        apply List.ext_getElem
        · simp [hlen1]
        · intro k hk1 hk2
          rw [List.getElem_drop, List.getElem_drop, hget1 (hi.val + k) (by simp at hk2; omega)]
          simp [show ¬ (hi.val + k < m1.val) by omega,
            show ¬ (hi.val + k < p.val) by omega, show ¬ (hi.val + k < m2.val) by omega]
      have hstable1 : ∀ k, (sub routes1.val lo.val hi.val).filter (fun e => decide (entryKey e = k)) =
          (sub orig.val lo.val hi.val).filter (fun e => decide (entryKey e = k)) := by
        intro k
        rw [← inv.stable k]
        have hsub_eq : sub routes.val lo.val hi.val =
            sub routes.val lo.val m1.val ++
            (sub routes.val m1.val m.val ++ sub routes.val m.val m2.val) ++
            sub routes.val m2.val hi.val := by
          rw [sub_append_sub routes.val (by omega) (by omega) (by omega),
            sub_append_sub routes.val (by omega) (by omega) (by omega),
            sub_append_sub routes.val (by omega) (by omega) (by omega)]
        have hsub1_eq : sub routes1.val lo.val hi.val =
            sub routes.val lo.val m1.val ++
            (sub routes.val m.val m2.val ++ sub routes.val m1.val m.val) ++
            sub routes.val m2.val hi.val := by
          have h1 : sub routes1.val lo.val m1.val = sub routes.val lo.val m1.val := by
            apply List.ext_getElem
            · rw [sub_length (by omega) (by omega), sub_length (by omega) (by omega)]
            · intro i hi1 hi2
              rw [sub_getElem hi1, sub_getElem hi2, hget1 (lo.val + i) (by rw [sub_length (by omega) (by omega)] at hi2; omega)]
              have : lo.val + i < m1.val := by rw [sub_length (by omega) (by omega)] at hi2; omega
              simp [this]
          have h2 : sub routes1.val m1.val p.val = sub routes.val m.val m2.val := by
            apply List.ext_getElem
            · rw [sub_length (by omega) (by omega), sub_length (by omega) (by omega)]; omega
            · intro i hi1 hi2
              have hi_b : i < m2.val - m.val := by rw [sub_length (by omega) (by omega)] at hi2; omega
              rw [sub_getElem hi1, sub_getElem hi2, hget1 (m1.val + i) (by omega)]
              simp only [show ¬ (m1.val + i < m1.val) by omega, show m1.val + i < p.val by omega, ↓reduceDIte]
              congr 1; omega
          have h3 : sub routes1.val p.val m2.val = sub routes.val m1.val m.val := by
            apply List.ext_getElem
            · rw [sub_length (by omega) (by omega), sub_length (by omega) (by omega)]; omega
            · intro i hi1 hi2
              have hi_b : i < m.val - m1.val := by rw [sub_length (by omega) (by omega)] at hi2; omega
              rw [sub_getElem hi1, sub_getElem hi2, hget1 (p.val + i) (by omega)]
              simp only [show ¬ (p.val + i < m1.val) by omega, show ¬ (p.val + i < p.val) by omega,
                show p.val + i < m2.val by omega, ↓reduceDIte]
              congr 1; omega
          have h4 : sub routes1.val m2.val hi.val = sub routes.val m2.val hi.val := by
            apply List.ext_getElem
            · rw [sub_length (by omega) (by omega), sub_length (by omega) (by omega)]
            · intro i hi1 hi2
              have hi_b : i < hi.val - m2.val := by rw [sub_length (by omega) (by omega)] at hi2; omega
              rw [sub_getElem hi1, sub_getElem hi2, hget1 (m2.val + i) (by omega)]
              simp [show ¬ (m2.val + i < m1.val) by omega, show ¬ (m2.val + i < p.val) by omega,
                show ¬ (m2.val + i < m2.val) by omega]
          rw [← h1, ← h2, ← h3, ← h4,
            sub_append_sub routes1.val (by omega) (by omega) (by omega),
            sub_append_sub routes1.val (by omega) (by omega) (by omega),
            sub_append_sub routes1.val (by omega) (by omega) (by omega)]
        rw [hsub1_eq, hsub_eq, List.filter_append, List.filter_append, List.filter_append,
          List.filter_append, List.filter_append, List.filter_append]
        congr 2
        rw [← List.filter_append, ← List.filter_append]
        apply filter_swap_disjoint
        intro a ha b hb hboth
        rw [List.mem_iff_getElem] at ha hb
        obtain ⟨ia, hia, haeq⟩ := ha
        obtain ⟨ib, hib, hbeq⟩ := hb
        have hia' : ia < m.val - m1.val := by rw [sub_length (by omega) (by omega)] at hia; omega
        have hib' : ib < m2.val - m.val := by rw [sub_length (by omega) (by omega)] at hib; omega
        rw [sub_getElem hia] at haeq
        rw [sub_getElem hib] at hbeq
        have hpa : routeKeyLe pivot a.2 := by
          rw [← haeq]
          by_cases hia0 : ia = 0
          · subst hia0; simpa [← hpiv_eq] using routeKeyLe_refl pivot
          · have hpw := List.pairwise_iff_getElem.mp hLeftSorted (m1.val - l.val) (m1.val + ia - l.val)
              (by rw [sub_length (by omega) (by omega)]; omega)
              (by rw [sub_length (by omega) (by omega)]; omega) (by omega)
            rw [sub_getElem, sub_getElem] at hpw
            have h1 : routes.val[l.val + (m1.val - l.val)]'(by omega) = routes.val[m1.val]'(by omega) := by
              congr 1; omega
            have h2 : routes.val[l.val + (m1.val + ia - l.val)]'(by omega) =
                routes.val[m1.val + ia]'(by omega) := by congr 1; omega
            rw [h1, h2, ← hpiv_eq] at hpw; exact hpw
        have hbp : routeKeyLt b.2 pivot := by
          rw [← hbeq]
          exact hm2_lt (m.val + ib) (by omega) (by omega)
        have hlt_ba : routeKeyLt b.2 a.2 := routeKeyLt_of_lt_of_le hbp hpa
        have hne : entryKey b ≠ entryKey a := routeKey_ne_of_lt hlt_ba
        simp only [decide_eq_true_eq] at hboth
        exact hne (hboth.2.trans hboth.1.symm)
      -- Helper: every element of `routes1[l .. h)` came from `routes[l .. h)`,
      -- and key ordering relative to `pivot` holds on each sub-block.
      have hfrom_lh : ∀ (k : Nat) (hk : l.val ≤ k ∧ k < h.val),
          ∃ k0 : Nat, l.val ≤ k0 ∧ ∃ _ : k0 < h.val,
            routes1.val[k]'(by omega) = routes.val[k0]'(by omega) := by
        intro k hk
        have hgk := hget1 k (by omega)
        by_cases h1 : k < m1.val
        · simp only [h1, ↓reduceDIte] at hgk; exact ⟨k, by omega, by omega, hgk⟩
        · by_cases h2 : k < p.val
          · simp only [h1, h2, ↓reduceDIte] at hgk; exact ⟨m.val + (k - m1.val), by omega, by omega, hgk⟩
          · by_cases h3 : k < m2.val
            · simp only [h1, h2, h3, ↓reduceDIte] at hgk; exact ⟨m1.val + (k - p.val), by omega, by omega, hgk⟩
            · simp only [h1, h2, h3, ↓reduceDIte] at hgk; exact ⟨k, by omega, by omega, hgk⟩
      have hle_piv : ∀ (k : Nat) (hk : l.val ≤ k ∧ k < p.val),
          routeKeyLe (routes1.val[k]'(by omega)).2 pivot := by
        intro k hk
        rw [hget1 k (by omega)]
        by_cases hk1 : k < m1.val
        · simp only [hk1, ↓reduceDIte]
          have hpw := List.pairwise_iff_getElem.mp hLeftSorted (k - l.val) (m1.val - l.val)
            (by rw [sub_length (by omega) (by omega)]; omega)
            (by rw [sub_length (by omega) (by omega)]; omega) (by omega)
          rw [sub_getElem, sub_getElem] at hpw
          have h1 : routes.val[l.val + (k - l.val)]'(by omega) = routes.val[k]'(by omega) := by
            congr 1; omega
          have h2 : routes.val[l.val + (m1.val - l.val)]'(by omega) = routes.val[m1.val]'(by omega) := by
            congr 1; omega
          rw [h1, h2, ← hpiv_eq] at hpw; exact hpw
        · simp only [hk1, hk.2, ↓reduceDIte]
          exact routeKeyLe_of_lt (hm2_lt (m.val + (k - m1.val)) (by omega) (by omega))
      have hge_piv : ∀ (k : Nat) (hk : p.val ≤ k ∧ k < h.val),
          routeKeyLe pivot (routes1.val[k]'(by omega)).2 := by
        intro k hk
        rw [hget1 k (by omega)]
        have hnk1 : ¬ (k < m1.val) := by omega
        have hnk2 : ¬ (k < p.val) := by omega
        simp only [hnk1, hnk2, ↓reduceDIte]
        by_cases hk3 : k < m2.val
        · simp only [hk3, ↓reduceDIte]
          by_cases hkp : k = p.val
          · subst hkp
            simpa [Nat.sub_self, ← hpiv_eq] using routeKeyLe_refl pivot
          · have hpw := List.pairwise_iff_getElem.mp hLeftSorted (m1.val - l.val)
              (m1.val + (k - p.val) - l.val)
              (by rw [sub_length (by omega) (by omega)]; omega)
              (by rw [sub_length (by omega) (by omega)]; omega) (by omega)
            rw [sub_getElem, sub_getElem] at hpw
            have h1 : routes.val[l.val + (m1.val - l.val)]'(by omega) = routes.val[m1.val]'(by omega) := by
              congr 1; omega
            have h2 : routes.val[l.val + (m1.val + (k - p.val) - l.val)]'(by omega) =
                routes.val[m1.val + (k - p.val)]'(by omega) := by congr 1; omega
            rw [h1, h2, ← hpiv_eq] at hpw; exact hpw
        · simp only [hk3, ↓reduceDIte]
          exact hm2_gep k (by omega)
      -- Key almost-sorted preservation after splitting `(l, m, h)` into `(l, m1, p)` and `(rl, m2, h)`.
      have halmost1 : ∀ (i j : Nat) (_ : lo.val ≤ i) (_ : i < j) (_ : j < hi.val),
          ¬ InPending i j ((l, m1, p) :: (rl, m2, h) :: stack.val.take sp.val) →
          entryKeyLe (routes1.val[i]'(by omega)) (routes1.val[j]'(by omega)) := by
        intro i j hi_lo hij hj_hi hnp
        have hnot_stack : ∀ t ∈ stack.val.take sp.val,
            ¬ (t.1.val ≤ i ∧ i < t.2.1.val ∧ t.2.1.val ≤ j ∧ j < t.2.2.val) := by
          intro t ht hbad
          exact hnp ⟨t, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht), hbad⟩
        have hnot_left : ¬ (l.val ≤ i ∧ i < m1.val ∧ m1.val ≤ j ∧ j < p.val) :=
          fun hbad => hnp ⟨(l, m1, p), List.mem_cons_self .., hbad⟩
        have hnot_right : ¬ (rl.val ≤ i ∧ i < m2.val ∧ m2.val ≤ j ∧ j < h.val) :=
          fun hbad => hnp ⟨(rl, m2, h), List.mem_cons_of_mem _ (List.mem_cons_self ..), hbad⟩
        by_cases hi_in : l.val ≤ i ∧ i < h.val
        · by_cases hj_in : l.val ≤ j ∧ j < h.val
          · -- Both `i` and `j` are inside `[l, h)`.
            by_cases hj_p : j < p.val
            · -- Both in `[l, p)`: either both in `[l, m1)` or both in `[m1, p)`.
              by_cases hj_m1 : j < m1.val
              · rw [hget1 i (by omega), hget1 j (by omega)]
                simp only [show i < m1.val by omega, hj_m1, ↓reduceDIte]
                have hpw := List.pairwise_iff_getElem.mp hLeftSorted (i - l.val) (j - l.val)
                  (by rw [sub_length (by omega) (by omega)]; omega)
                  (by rw [sub_length (by omega) (by omega)]; omega) (by omega)
                rw [sub_getElem, sub_getElem] at hpw
                simpa [show l.val + (i - l.val) = i by omega,
                  show l.val + (j - l.val) = j by omega] using hpw
              · have hi_m1 : m1.val ≤ i := by omega
                rw [hget1 i (by omega), hget1 j (by omega)]
                simp only [show ¬ (i < m1.val) by omega, show ¬ (j < m1.val) by omega,
                  show i < p.val by omega, hj_p, ↓reduceDIte]
                have hpw := List.pairwise_iff_getElem.mp hRightSorted (i - m1.val) (j - m1.val)
                  (by rw [sub_length (by omega) (by omega)]; omega)
                  (by rw [sub_length (by omega) (by omega)]; omega) (by omega)
                rw [sub_getElem, sub_getElem] at hpw
                exact hpw
            · by_cases hi_p : i < p.val
              · exact routeKeyLe_trans (hle_piv i (by omega)) (hge_piv j (by omega))
              · by_cases hi_eq_p : i = p.val
                · subst hi_eq_p
                  have hp_val : (routes1.val[p.val]'(by omega)).2 = pivot := by
                    rw [hget1 p.val (by omega)]
                    simp only [show ¬ (p.val < m1.val) by omega, show ¬ (p.val < p.val) by omega,
                      show p.val < m2.val by omega, Nat.sub_self, Nat.add_zero, ↓reduceDIte]
                    rw [← hpiv_eq]
                  show routeKeyLe (routes1.val[p.val]'(by omega)).2 (routes1.val[j]'(by omega)).2
                  rw [hp_val]
                  exact hge_piv j (by omega)
                · -- Both in `[p + 1, h)`: either both in `[rl, m2)` or both in `[m2, h)`.
                  by_cases hj_m2 : j < m2.val
                  · rw [hget1 i (by omega), hget1 j (by omega)]
                    simp only [show ¬ (i < m1.val) by omega, show ¬ (i < p.val) by omega,
                      show i < m2.val by omega, show ¬ (j < m1.val) by omega,
                      show ¬ (j < p.val) by omega, hj_m2, ↓reduceDIte]
                    have hpw := List.pairwise_iff_getElem.mp hLeftSorted
                      (m1.val + (i - p.val) - l.val) (m1.val + (j - p.val) - l.val)
                      (by rw [sub_length (by omega) (by omega)]; omega)
                      (by rw [sub_length (by omega) (by omega)]; omega) (by omega)
                    rw [sub_getElem, sub_getElem] at hpw
                    simpa [show l.val + (m1.val + (i - p.val) - l.val) = m1.val + (i - p.val) by omega,
                      show l.val + (m1.val + (j - p.val) - l.val) = m1.val + (j - p.val) by omega] using hpw
                  · have hi_m2 : m2.val ≤ i := by omega
                    rw [hget1 i (by omega), hget1 j (by omega)]
                    simp only [show ¬ (i < m1.val) by omega, show ¬ (i < p.val) by omega,
                      show ¬ (i < m2.val) by omega, show ¬ (j < m1.val) by omega,
                      show ¬ (j < p.val) by omega, hj_m2, ↓reduceDIte]
                    have hpw := List.pairwise_iff_getElem.mp hRightSorted (i - m.val) (j - m.val)
                      (by rw [sub_length (by omega) (by omega)]; omega)
                      (by rw [sub_length (by omega) (by omega)]; omega) (by omega)
                    rw [sub_getElem, sub_getElem] at hpw
                    simpa [show m.val + (i - m.val) = i by omega,
                      show m.val + (j - m.val) = j by omega] using hpw
          · -- `i ∈ [l, h)` and `h ≤ j`: `routes1[i] = routes[i0]` with `i0 < h ≤ j`.
            obtain ⟨i0, hi0l, hi0h, hi0eq⟩ := hfrom_lh i hi_in
            rw [hi0eq, hget1 j (by omega)]
            simp only [show ¬ (j < m1.val) by omega, show ¬ (j < p.val) by omega,
              show ¬ (j < m2.val) by omega, ↓reduceDIte]
            apply inv.almost_sorted i0 j (by omega) (by omega) hj_hi
            rintro ⟨t, ht, ht1, ht2, ht3, ht4⟩
            rcases List.mem_cons.mp ht with rfl | ht'
            · dsimp only at ht1 ht2 ht3 ht4; omega
            · rw [List.mem_iff_getElem] at ht'
              obtain ⟨q, hq, hqt⟩ := ht'
              have hsp_le := inv.sp_le
              have hq_sp : q < sp.val := by have := stack_len_64 stack; simp [this] at hq; omega
              have hdisj := inv.disjoint_cur q hq_sp
              have hqt' : stack.val[q]'(by have := stack_len_64 stack; omega) = t := by
                simpa [List.getElem_take] using hqt
              rw [hqt'] at hdisj
              omega
        · by_cases hj_in : l.val ≤ j ∧ j < h.val
          · -- `i < l` and `j ∈ [l, h)`: `routes1[j] = routes[j0]` with `i < l ≤ j0`.
            obtain ⟨j0, hj0l, hj0h, hj0eq⟩ := hfrom_lh j hj_in
            rw [hj0eq, hget1 i (by omega)]
            simp only [show i < m1.val by omega, ↓reduceDIte]
            apply inv.almost_sorted i j0 hi_lo (by omega) (by omega)
            rintro ⟨t, ht, ht1, ht2, ht3, ht4⟩
            rcases List.mem_cons.mp ht with rfl | ht'
            · dsimp only at ht1 ht2 ht3 ht4; omega
            · rw [List.mem_iff_getElem] at ht'
              obtain ⟨q, hq, hqt⟩ := ht'
              have hsp_le := inv.sp_le
              have hq_sp : q < sp.val := by have := stack_len_64 stack; simp [this] at hq; omega
              have hdisj := inv.disjoint_cur q hq_sp
              have hqt' : stack.val[q]'(by have := stack_len_64 stack; omega) = t := by
                simpa [List.getElem_take] using hqt
              rw [hqt'] at hdisj
              omega
          · -- Neither `i` nor `j` is in `[l, h)`.
            have hi_eq : routes1.val[i]'(by omega) = routes.val[i]'(by omega) := by
              rw [hget1 i (by omega)]
              by_cases h1 : i < l.val
              · simp [show i < m1.val by omega]
              · simp [show ¬ (i < m1.val) by omega, show ¬ (i < p.val) by omega,
                  show ¬ (i < m2.val) by omega]
            have hj_eq : routes1.val[j]'(by omega) = routes.val[j]'(by omega) := by
              rw [hget1 j (by omega)]
              by_cases h1 : j < l.val
              · simp [show j < m1.val by omega]
              · simp [show ¬ (j < m1.val) by omega, show ¬ (j < p.val) by omega,
                  show ¬ (j < m2.val) by omega]
            rw [hi_eq, hj_eq]
            apply inv.almost_sorted i j hi_lo hij hj_hi
            rintro ⟨t, ht, ht1, ht2, ht3, ht4⟩
            rcases List.mem_cons.mp ht with rfl | ht'
            · dsimp only at ht1 ht2 ht3 ht4; omega
            · exact hnot_stack t ht' ⟨ht1, ht2, ht3, ht4⟩
      -- Branch on whether the right sub-task `(rl, m2, h)` is non-empty and pushed.
      by_cases hpush : rl.val < m2.val ∧ m2.val < h.val
      · have hpush1 : rl < m2 := by scalar_tac
        have hpush2 : m2 < h := by scalar_tac
        have hml_ge2 : 2 ≤ m.val - l.val := by omega
        have hdb_left : depthBound (m1.val - l.val) + (sp.val + 1) ≤ 64 := by
          have := depthBound_half hml_ge2 (half := m1.val - l.val) (by omega)
          have := inv.cur_depth; omega
        have hdb_right : depthBound (m2.val - rl.val) + (sp.val + 1) ≤ 64 := by
          have := depthBound_half hml_ge2 (half := m2.val - rl.val) (by omega)
          have := inv.cur_depth; omega
        have hsp_lt64 : sp.val < 64 := by
          have hdb_ge1 : 1 ≤ depthBound (m2.val - rl.val) := by
            unfold depthBound; simp [show m2.val - rl.val ≠ 0 by omega]
          omega
        have hsp_u : sp < 64#usize := by scalar_tac
        obtain ⟨a, ha, ha_eq⟩ := Library.ok_of_spec
          (Array.update_spec stack sp (rl, m2, h) (by show sp.val < stack.val.length; have := stack_len_64 stack; omega))
        have hsp1_le : sp.val + 1 ≤ Usize.max := by
          have h64 : 64 ≤ Usize.max := by
            rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
          omega
        obtain ⟨sp1, hsp1, hsp1v⟩ := Library.ok_of_spec
          (Usize.add_spec (x := sp) (y := 1#usize) hsp1_le)
        have hsp1_eq : sp1.val = sp.val + 1 := by scalar_tac
        have htake_a : a.val.take sp1.val = stack.val.take sp.val ++ [(rl, m2, h)] := by
          rw [ha_eq, Array.set_val_eq, hsp1_eq]
          apply List.ext_getElem
          · simp [stack.property]; omega
          · intro q hq1 hq2
            rw [List.getElem_take]
            by_cases hql : q < sp.val
            · rw [List.getElem_set_ne (by omega),
                List.getElem_append_left (by have := stack_len_64 stack; simp [this]; omega), List.getElem_take]
            · have hqeq : q = sp.val := by have := stack_len_64 stack; simp [this] at hq1; omega
              subst hqeq
              rw [List.getElem_set_self, List.getElem_append_right (List.length_take_le ..)]
              have := stack_len_64 stack; simp [this]
        have inv1 : MergeInv orig lo hi routes1 a sp1 l m1 p :=
          { len_eq := by omega
            hi_le := by omega
            take_eq := htake1
            drop_eq := hdrop1
            stable := hstable1
            sp_le := by omega
            cur_bounds := by omega
            cur_depth := by omega
            stack_ok := fun q hq => by
              have hget_a : a.val[q]'(by have := stack_len_64 a; omega) =
                  (stack.val.set sp.val (rl, m2, h))[q]'(by rw [List.length_set, stack_len_64 stack]; omega) := by
                congr 1; rw [ha_eq, Array.set_val_eq]
              dsimp only; rw [hget_a]
              by_cases hql : q < sp.val
              · rw [List.getElem_set_ne (by omega)]; exact inv.stack_ok q hql
              · have hqeq : q = sp.val := by omega
                subst hqeq; rw [List.getElem_set_self]; dsimp only
                exact ⟨by omega, by omega, by omega, by omega, hdb_right⟩
            disjoint_cur := fun q hq => by
              have hget_a : a.val[q]'(by have := stack_len_64 a; omega) =
                  (stack.val.set sp.val (rl, m2, h))[q]'(by rw [List.length_set, stack_len_64 stack]; omega) := by
                congr 1; rw [ha_eq, Array.set_val_eq]
              dsimp only; rw [hget_a]
              by_cases hql : q < sp.val
              · rw [List.getElem_set_ne (by omega)]
                have := inv.disjoint_cur q hql; omega
              · have hqeq : q = sp.val := by omega
                subst hqeq; rw [List.getElem_set_self]; dsimp only; omega
            disjoint_stack := fun q1 q2 hq1 hq2 hltq => by
              have hget1' : a.val[q1]'(by have := stack_len_64 a; omega) =
                  (stack.val.set sp.val (rl, m2, h))[q1]'(by rw [List.length_set, stack_len_64 stack]; omega) := by
                congr 1; rw [ha_eq, Array.set_val_eq]
              have hget2' : a.val[q2]'(by have := stack_len_64 a; omega) =
                  (stack.val.set sp.val (rl, m2, h))[q2]'(by rw [List.length_set, stack_len_64 stack]; omega) := by
                congr 1; rw [ha_eq, Array.set_val_eq]
              dsimp only; rw [hget1', hget2']
              by_cases hq2l : q2 < sp.val
              · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
                exact inv.disjoint_stack q1 q2 (by omega) hq2l hltq
              · have hq2eq : q2 = sp.val := by omega
                subst hq2eq
                rw [List.getElem_set_self, List.getElem_set_ne (by omega)]
                dsimp only
                exact inv.disjoint_cur q1 (by omega)
            almost_sorted := fun i j hi_lo hij hj_hi hnp => by
              apply halmost1 i j hi_lo hij hj_hi
              rintro ⟨t, ht, ht1, ht2, ht3, ht4⟩
              apply hnp
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact ⟨(l, m1, p), List.mem_cons_self .., ht1, ht2, ht3, ht4⟩
              · rcases List.mem_cons.mp ht' with rfl | ht''
                · exact ⟨(rl, m2, h), List.mem_cons_of_mem _ (by rw [htake_a]; simp), ht1, ht2, ht3, ht4⟩
                · exact ⟨t, List.mem_cons_of_mem _ (by rw [htake_a]; exact List.mem_append_left _ ht''),
                    ht1, ht2, ht3, ht4⟩ }
        have hsum_push : stackSizeSum a sp1.val = stackSizeSum stack sp.val + taskSize (rl, m2, h) := by
          rw [ha_eq, hsp1_eq]; exact stackSizeSum_push stack sp (rl, m2, h) hsp_lt64
        have hmeas_lt : 2 * (taskSize (l, m1, p) + stackSizeSum a sp1.val) + sp1.val < meas := by
          rw [← hmeas, hsum_push, hsp1_eq]
          have hts0 : taskSize (l, m, h) = h.val - l.val := by simp [taskSize, hlm]
          have hts1 : taskSize (l, m1, p) ≤ p.val - l.val := by
            unfold taskSize; dsimp only; by_cases hc : l.val < m1.val ∧ m1.val < p.val <;> simp [hc]
          have hts2 : taskSize (rl, m2, h) ≤ h.val - rl.val := by
            unfold taskSize; dsimp only; by_cases hc : rl.val < m2.val ∧ m2.val < h.val <;> simp [hc]
          omega
        obtain ⟨routes', hrec, h1, h2, h3, h4⟩ :=
          ih _ hmeas_lt routes1 a sp1 l m1 p inv1 rfl
        refine ⟨routes', ?_, h1, h2, h3, h4⟩
        rw [order.merge_loop]
        simp only [hlm1, hlm2, ↓reduceIte, hdiff, hhalf, hm1, hidx, bind_ok, uncurry_apply_pair,
          hm2, hrot, hd2, hp, hrl, hpush1, hpush2, hsp_u, ha, hsp1]
        exact hrec
      · -- Right sub-task is empty: do not push.
        have hdb_left : depthBound (m1.val - l.val) + sp.val ≤ 64 := by
          have hle_db : depthBound (m1.val - l.val) ≤ depthBound (m.val - l.val) := by
            unfold depthBound
            by_cases h0 : m1.val - l.val = 0
            · simp [h0]
            · simp only [h0, show m.val - l.val ≠ 0 by omega, ↓reduceIte]
              have := Nat.log_mono_right (b := 2) (show m1.val - l.val ≤ m.val - l.val by omega)
              omega
          have := inv.cur_depth; omega
        have inv1 : MergeInv orig lo hi routes1 stack sp l m1 p :=
          { len_eq := by omega
            hi_le := by omega
            take_eq := htake1
            drop_eq := hdrop1
            stable := hstable1
            sp_le := inv.sp_le
            cur_bounds := by omega
            cur_depth := hdb_left
            stack_ok := inv.stack_ok
            disjoint_cur := fun q hq => by have := inv.disjoint_cur q hq; omega
            disjoint_stack := inv.disjoint_stack
            almost_sorted := fun i j hi_lo hij hj_hi hnp => by
              apply halmost1 i j hi_lo hij hj_hi
              rintro ⟨t, ht, ht1, ht2, ht3, ht4⟩
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact hnp ⟨(l, m1, p), List.mem_cons_self .., ht1, ht2, ht3, ht4⟩
              · rcases List.mem_cons.mp ht' with rfl | ht''
                · dsimp only at ht1 ht2 ht3 ht4; omega
                · exact hnp ⟨t, List.mem_cons_of_mem _ ht'', ht1, ht2, ht3, ht4⟩ }
        have hmeas_lt : 2 * (taskSize (l, m1, p) + stackSizeSum stack sp.val) + sp.val < meas := by
          rw [← hmeas]
          have hts0 : taskSize (l, m, h) = h.val - l.val := by simp [taskSize, hlm]
          have hts1 : taskSize (l, m1, p) ≤ p.val - l.val := by
            unfold taskSize; dsimp only; by_cases hc : l.val < m1.val ∧ m1.val < p.val <;> simp [hc]
          omega
        obtain ⟨routes', hrec, h1, h2, h3, h4⟩ :=
          ih _ hmeas_lt routes1 stack sp l m1 p inv1 rfl
        refine ⟨routes', ?_, h1, h2, h3, h4⟩
        rw [order.merge_loop]
        by_cases hpush1 : rl.val < m2.val
        · have hpush1u : rl < m2 := by scalar_tac
          have hpush2u : ¬ (m2 < h) := by scalar_tac
          simp only [hlm1, hlm2, ↓reduceIte, hdiff, hhalf, hm1, hidx, bind_ok, uncurry_apply_pair,
            hm2, hrot, hd2, hp, hrl, hpush1u, hpush2u]
          exact hrec
        · have hpush1u : ¬ (rl < m2) := by scalar_tac
          simp only [hlm1, hlm2, ↓reduceIte, hdiff, hhalf, hm1, hidx, bind_ok, uncurry_apply_pair,
            hm2, hrot, hd2, hp, hrl, hpush1u]
          exact hrec
    · -- Current task `(l, m, h)` is trivial: pop or finish.
      have hts0 : taskSize (l, m, h) = 0 := by simp [taskSize, hlm]
      by_cases hsp : 0 < sp.val
      · have hsp_u : sp > 0#usize := by scalar_tac
        obtain ⟨sp1, hsp1, hsp1v⟩ := Library.ok_of_spec
          (Usize.sub_spec (x := sp) (y := 1#usize) (by scalar_tac))
        have hsp1_eq : sp1.val = sp.val - 1 := by scalar_tac
        obtain ⟨⟨l1, m1, h1⟩, hidx, htop_eq⟩ := Library.ok_of_spec
          (Array.index_usize_spec stack sp1 (by show sp1.val < stack.val.length; have := stack_len_64 stack; have := inv.sp_le; omega))
        have htop_ok := inv.stack_ok sp1.val (by omega)
        simp only [← htop_eq] at htop_ok
        have inv1 : MergeInv orig lo hi routes stack sp1 l1 m1 h1 :=
          { len_eq := inv.len_eq
            hi_le := inv.hi_le
            take_eq := inv.take_eq
            drop_eq := inv.drop_eq
            stable := inv.stable
            sp_le := by have := inv.sp_le; omega
            cur_bounds := by omega
            cur_depth := by omega
            stack_ok := fun q hq => inv.stack_ok q (by omega)
            disjoint_cur := fun q hq => by
              have hds := inv.disjoint_stack q sp1.val (by omega) (by omega) (by omega)
              simpa [← htop_eq] using hds
            disjoint_stack := fun q1 q2 hq1 hq2 hlt => inv.disjoint_stack q1 q2 (by omega) (by omega) hlt
            almost_sorted := fun i j hi_lo hij hj_hi hnp => by
              apply inv.almost_sorted i j hi_lo hij hj_hi
              rintro ⟨t, ht, ht1, ht2, ht3, ht4⟩
              rcases List.mem_cons.mp ht with rfl | ht'
              · dsimp only at ht1 ht2 ht3 ht4; omega
              · rw [List.mem_iff_getElem] at ht'
                obtain ⟨q, hq, hqt⟩ := ht'
                have hq_sp : q < sp.val := by have := stack_len_64 stack; simp [this] at hq; omega
                have hqt' : stack.val[q]'(by have := stack_len_64 stack; have := inv.sp_le; omega) = t := by
                  simpa [List.getElem_take] using hqt
                by_cases hql : q < sp1.val
                · apply hnp
                  refine ⟨t, List.mem_cons_of_mem _ ?_, ht1, ht2, ht3, ht4⟩
                  rw [List.mem_iff_getElem]
                  exact ⟨q, by have := stack_len_64 stack; have := inv.sp_le; simp; omega,
                    by simpa [List.getElem_take] using hqt'⟩
                · have hqeq : q = sp1.val := by omega
                  subst hqeq
                  have hteq : (l1, m1, h1) = t := htop_eq.trans hqt'
                  rw [← hteq] at ht1 ht2 ht3 ht4
                  exact hnp ⟨(l1, m1, h1), List.mem_cons_self .., ht1, ht2, ht3, ht4⟩ }
        have hpop_sum : stackSizeSum stack sp.val =
            stackSizeSum stack sp1.val + taskSize (l1, m1, h1) := by
          have hsp_pop := stackSizeSum_pop stack sp.val hsp inv.sp_le
          have hidx_eq : stack.val[sp.val - 1]'(by have := stack_len_64 stack; have := inv.sp_le; omega) =
              (l1, m1, h1) := by
            have h1' : stack.val[sp1.val]'(by have := stack_len_64 stack; have := inv.sp_le; omega) =
                (l1, m1, h1) := htop_eq.symm
            simpa [hsp1_eq] using h1'
          rw [hidx_eq, ← hsp1_eq] at hsp_pop
          exact hsp_pop
        have hmeas_lt : 2 * (taskSize (l1, m1, h1) + stackSizeSum stack sp1.val) + sp1.val < meas := by
          rw [← hmeas, hts0, Nat.zero_add, hpop_sum]; omega
        obtain ⟨routes', hrec, hr1, hr2, hr3, hr4⟩ :=
          ih _ hmeas_lt routes stack sp1 l1 m1 h1 inv1 rfl
        refine ⟨routes', ?_, hr1, hr2, hr3, hr4⟩
        rw [order.merge_loop]
        by_cases hlm1 : l.val < m.val
        · have hlm1u : l < m := by scalar_tac
          have hlm2u : ¬ (m < h) := by scalar_tac
          simp only [hlm1u, hlm2u, ↓reduceIte, hsp_u, hsp1, hidx, bind_ok]
          exact hrec
        · have hlm1u : ¬ (l < m) := by scalar_tac
          simp only [hlm1u, ↓reduceIte, hsp_u, hsp1, hidx, bind_ok]
          exact hrec
      · have hsp0 : sp.val = 0 := by omega
        have hsp_u : ¬ (sp > 0#usize) := by scalar_tac
        have hsorted : (sub routes.val lo.val hi.val).Pairwise entryKeyLe := by
          have hrl_r : routes.val.length = routes.length := rfl
          rw [List.pairwise_iff_getElem]
          intro i j hi_lt hj_lt hij
          rw [sub_getElem hi_lt, sub_getElem hj_lt]
          have hlen : (sub routes.val lo.val hi.val).length = hi.val - lo.val :=
            sub_length hlo (by omega)
          apply inv.almost_sorted (lo.val + i) (lo.val + j) (by omega) (by omega) (by omega)
          rintro ⟨t, ht, ht1, ht2, ht3, ht4⟩
          simp only [activeTasks, hsp0, List.take_zero, List.mem_singleton] at ht
          subst ht; dsimp only at ht1 ht2 ht3 ht4; omega
        refine ⟨routes, ?_, inv.len_eq, inv.take_eq, inv.drop_eq, ⟨hsorted, inv.stable⟩⟩
        rw [order.merge_loop]
        by_cases hlm1 : l.val < m.val
        · have hlm1u : l < m := by scalar_tac
          have hlm2u : ¬ (m < h) := by scalar_tac
          simp only [hlm1u, hlm2u, ↓reduceIte, hsp_u]
        · have hlm1u : ¬ (l < m) := by scalar_tac
          simp only [hlm1u, ↓reduceIte, hsp_u]

/-- `routes::merge` stably merges two adjacent sorted runs `[lo, mid)` and `[mid, hi)`. -/
theorem merge_spec
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (lo mid hi : Usize)
    (hlo : lo.val ≤ mid.val) (hmid : mid.val ≤ hi.val) (hhi : hi.val ≤ routes.length)
    (hLeft : (sub routes.val lo.val mid.val).Pairwise entryKeyLe)
    (hRight : (sub routes.val mid.val hi.val).Pairwise entryKeyLe) :
    ∃ routes', order.merge routes lo mid hi = ok routes' ∧
      routes'.length = routes.length ∧
      routes'.val.take lo.val = routes.val.take lo.val ∧
      routes'.val.drop hi.val = routes.val.drop hi.val ∧
      StableSorted (sub routes.val lo.val hi.val) (sub routes'.val lo.val hi.val) := by
  unfold order.merge
  set stack := Array.repeat 64#usize (0#usize, 0#usize, 0#usize)
  have h0 : (0#usize).val = 0 := by decide
  have hdb : depthBound (mid.val - lo.val) + (0#usize).val ≤ 64 := by
    rw [h0, Nat.add_zero]
    have hmax : mid.val ≤ Usize.max := by have := mid.hBounds; scalar_tac
    exact depthBound_le_64 (by omega)
  have inv0 : MergeInv routes lo hi routes stack 0#usize lo mid hi :=
    { len_eq := rfl
      hi_le := hhi
      take_eq := rfl
      drop_eq := rfl
      stable := fun _ => rfl
      sp_le := by omega
      cur_bounds := by omega
      cur_depth := hdb
      stack_ok := fun _ hq => by omega
      disjoint_cur := fun _ hq => by omega
      disjoint_stack := fun _ _ hq _ _ => by omega
      almost_sorted := fun i j hi_lo hij hj_hi hnp => by
        have hrl_r : routes.val.length = routes.length := rfl
        by_cases hj_m : j < mid.val
        · have hpw := List.pairwise_iff_getElem.mp hLeft (i - lo.val) (j - lo.val)
            (by rw [sub_length hlo (by omega)]; omega)
            (by rw [sub_length hlo (by omega)]; omega) (by omega)
          rw [sub_getElem, sub_getElem] at hpw
          simpa [show lo.val + (i - lo.val) = i by omega,
            show lo.val + (j - lo.val) = j by omega] using hpw
        · have hi_m : mid.val ≤ i := by
            by_contra hc
            exact hnp ⟨(lo, mid, hi), List.mem_cons_self .., by dsimp only; exact ⟨hi_lo, by omega, by omega, hj_hi⟩⟩
          have hpw := List.pairwise_iff_getElem.mp hRight (i - mid.val) (j - mid.val)
            (by rw [sub_length hmid (by omega)]; omega)
            (by rw [sub_length hmid (by omega)]; omega) (by omega)
          rw [sub_getElem, sub_getElem] at hpw
          simpa [show mid.val + (i - mid.val) = i by omega,
            show mid.val + (j - mid.val) = j by omega] using hpw }
  exact merge_loop_spec routes lo hi (by omega) hhi routes stack 0#usize lo mid hi inv0

end RouterProofs.Routes
