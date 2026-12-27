module

public import WireProofs.Lemmas.Heap
import all FictionetNetwork.Groups.heap_earlier
import all FictionetNetwork.Groups.heap_pop_loop_body
import all FictionetNetwork.Groups.heap_push_loop_body
import all FictionetNetwork.Groups.heap_smaller
import all FictionetNetwork.Groups.heap_swap
import all FictionetNetwork.Groups.heap_vacate_loop_body

@[expose] public section

/-! # Effect lemmas for `fictionet_network.heap` plain-heap operations

The only module in `wire` that unfolds `heap.swap`, `heap.earlier`,
`heap.push_loop`, `heap.push`, `heap.smaller`, `heap.pop_loop`, `heap.pop`,
`heap.vacate_loop`, and `heap.vacate`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetHeap

namespace NetHeap

variable {T : Type}

theorem swap_spec (rows : Slice (Option T)) (a b : Usize) (ha : a.val < rows.val.length)
    (hb : b.val < rows.val.length) :
    fictionet_network.heap.swap rows a b ⦃ r => r.val = sw rows.val a.val b.val ⦄ := by
  unfold fictionet_network.heap.swap
  step as ⟨o, back, ho, hback⟩
  step as ⟨o2, back1, ho2, hback1⟩
  · subst hback; simp [Slice.set_val_eq]; exact hb
  step as ⟨o4, back2, ho4, hback2⟩
  · subst hback hback1; simp [Slice.set_val_eq]; exact ha
  step as ⟨r4, hr4⟩
  · subst hback hback1 hback2; simp [Slice.set_val_eq]; exact ha
  step as ⟨o5, back3, ho5, hback3⟩
  · subst hr4 hback hback1 hback2; simp [Slice.set_val_eq]; exact hb
  step as ⟨r6, hr6⟩
  · subst hback3 hr4 hback hback1 hback2; simp [Slice.set_val_eq]; exact hb
  subst hr6 hback3 hr4 hback2 hback1 hback ho5 ho4 ho2 ho
  apply List.ext_getElem?
  intro i
  simp only [Slice.set_val_eq, sw, List.getElem?_set, get, List.length_set]
  by_cases h1 : b.val = i <;> by_cases h2 : a.val = i <;> by_cases h3 : a.val = b.val <;>
    (try subst_vars) <;> simp_all

theorem earlier_spec (inst : fictionet_network.heap.Before T) (lt : T → T → Bool) (hp : PureB inst lt)
    (rows : Slice (Option T)) (a b : Usize) (ha : a.val < rows.val.length)
    (hb : b.val < rows.val.length) (x y : T) (hx : get rows.val a.val = some x)
    (hy : get rows.val b.val = some y) :
    fictionet_network.heap.earlier inst rows a b ⦃ r => r = lt x y ⦄ := by
  unfold fictionet_network.heap.earlier
  rw [get_eq _ _ ha] at hx
  rw [get_eq _ _ hb] at hy
  step as ⟨o, hoa⟩
  rw [← hoa] at hx
  subst hx
  simp only
  step as ⟨o1, hob⟩
  rw [← hob] at hy
  subst hy
  show inst.before x y ⦃ r => r = lt x y ⦄
  rw [hp]
  simp

theorem push_loop_unfold (inst : fictionet_network.heap.Before T) (rows : Slice (Option T))
    (at' : Usize) :
    fictionet_network.heap.push_loop inst rows at' =
      Std.bind (fictionet_network.heap.push_loop.body inst rows at') (fun r =>
        match r with
        | cont x => fictionet_network.heap.push_loop inst x.1 x.2
        | done x => ok x) := by
  unfold fictionet_network.heap.push_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | x <;> rfl

theorem push_loop_spec (inst : fictionet_network.heap.Before T) (lt : T → T → Bool) (o : Order lt)
    (hp : PureB inst lt) (len : Nat) :
    ∀ (n : Nat) (rows : Slice (Option T)) (at' : Usize), at'.val = n →
      UpInv lt rows.val len at'.val →
      fictionet_network.heap.push_loop inst rows at' ⦃ r => Heap lt r.val len ∧
        (contents r.val len).Perm (contents rows.val len) ∧ r.val.length = rows.val.length ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro rows at' hn inv
    rw [push_loop_unfold]
    simp only [fictionet_network.heap.push_loop.body]
    split
    · rename_i hpos
      have hpos' : 0 < at'.val := by scalar_tac
      have hal := inv.alt
      have hla := inv.le
      step as ⟨i, hi⟩
      step as ⟨parent, hparent⟩
      have hpv : parent.val = par at'.val := by rw [hparent, hi]; rfl
      have hplt := par_lt at'.val hpos'
      obtain ⟨x, hx⟩ := some_of_full inv.full hal
      obtain ⟨y, hy⟩ := some_of_full inv.full (show par at'.val < len by omega)
      step with earlier_spec inst lt hp rows at' parent (by omega) (by omega) x y hx
        (by simpa [hpv] using hy) as ⟨b, hb⟩
      split
      · rename_i hbt
        have hlt : lt x y = true := by rw [← hb]; exact hbt
        step with swap_spec rows at' parent (by omega) (by omega) as ⟨s2, hs2⟩
        rw [hpv] at hs2
        have inv' := up_step o inv hpos' x y hx hy hlt
        rw [← hs2] at inv'
        apply WP.spec_mono (ih parent.val (by omega) s2 parent rfl (by rw [hpv]; exact inv'))
        intro r ⟨h1, h2, h3⟩
        refine ⟨h1, h2.trans ?_, h3.trans ?_⟩
        · show (contents s2.val len).Perm _
          rw [hs2]; exact contents_sw _ _ _ _ hal (by omega) hla
        · show s2.val.length = _
          rw [hs2, length_sw]
      · rename_i hbf
        have hge : lt x y = false := by rw [← hb]; simpa using hbf
        simp only [bind_ok, spec_ok]
        refine ⟨up_done inv (Or.inr ?_), List.Perm.refl _, trivial⟩
        intro u v hu hv
        rw [hx] at hu; rw [hy] at hv
        cases hu; cases hv; exact hge
    · rename_i hz
      have hz' : at'.val = 0 := by scalar_tac
      simp only [bind_ok, spec_ok]
      exact ⟨up_done inv (Or.inl hz'), List.Perm.refl _, trivial⟩

/-- `push` adds an item to the heap, in the row after its last. -/
theorem push_spec (inst : fictionet_network.heap.Before T) (lt : T → T → Bool) (o : Order lt)
    (hp : PureB inst lt) (rows : Slice (Option T)) (len : Usize) (item : T)
    (h : Heap lt rows.val len.val) (hroom : len.val < rows.val.length) :
    fictionet_network.heap.push inst rows len item ⦃ r => Heap lt r.val (len.val + 1) ∧
      (contents r.val (len.val + 1)).Perm (contents rows.val len.val ++ [item]) ∧
      r.val.length = rows.val.length ⦄ := by
  unfold fictionet_network.heap.push
  step as ⟨o', back, ho, hback⟩
  step as ⟨rows1, hrows1⟩
  · subst hback; simp [Slice.set_val_eq]; exact hroom
  have hlen1 : rows1.val.length = rows.val.length := by
    subst hrows1 hback; simp [Slice.set_val_eq]
  have hget1 : ∀ i, get rows1.val i = if i = len.val then some item else get rows.val i := by
    intro i
    subst hrows1 hback ho
    simp only [Slice.set_val_eq, get, List.getElem?_set]
    by_cases hi : len.val = i
    · subst hi; simp [hroom]
    · simp [hi, Ne.symm hi]
  have inv : UpInv lt rows1.val (len.val + 1) len.val :=
    { le := by rw [hlen1]; omega
      full := fun i hi => by
        rw [hget1]
        split
        · rfl
        · exact h.full i (by omega)
      vacant := fun i hi => by
        rw [hget1, iteF (by omega)]
        exact h.vacant i (by omega)
      order := fun i hi hi0 hne => by
        rw [ge_iff, hget1, hget1, iteF hne, iteF (by have := par_lt i hi0; omega)]
        exact h.order i (by omega) hi0
      grand := fun _ c hc hc0 hpc => by
        have := par_lt c hc0
        omega
      alt := by omega }
  apply WP.spec_mono (push_loop_spec inst lt o hp (len.val + 1) _ rows1 len rfl inv)
  intro r ⟨h1, h2, h3⟩
  exact ⟨h1, h2.trans (contents_place _ _ _ _ hroom hlen1 hget1), h3.trans hlen1⟩

/-- `smaller` picks the child that comes out first, the left among equals:
neither child comes out before it. -/
theorem smaller_spec (inst : fictionet_network.heap.Before T) (lt : T → T → Bool) (o : Order lt)
    (hp : PureB inst lt) (rows : Slice (Option T)) (len left : Usize)
    (hle : len.val ≤ rows.val.length)
    (full : ∀ i, i < len.val → (get rows.val i).isSome) (hl : left.val < len.val) :
    fictionet_network.heap.smaller inst rows len left ⦃ c =>
      (c.val = left.val ∨ c.val = left.val + 1) ∧ c.val < len.val ∧
      ∀ d, d < len.val → (d = left.val ∨ d = left.val + 1) → Ge lt rows.val d c.val ⦄ := by
  unfold fictionet_network.heap.smaller
  have self : ∀ d, Ge lt rows.val d d := by
    intro d u v hu hv; rw [hu] at hv; cases hv; exact o.irrefl u
  step as ⟨right, hright⟩
  split
  · rename_i hge
    have hge' : len.val ≤ right.val := by scalar_tac
    rw [spec_ok]
    refine ⟨Or.inl rfl, hl, fun d hd hd' => ?_⟩
    rcases hd' with rfl | rfl
    · exact self _
    · omega
  · rename_i hlt
    have hlt' : right.val < len.val := by scalar_tac
    obtain ⟨xr, hxr⟩ := some_of_full full hlt'
    obtain ⟨xl, hxl⟩ := some_of_full full hl
    step with earlier_spec inst lt hp rows right left (by omega) (by omega) xr xl hxr hxl as ⟨b, hb⟩
    split
    · rename_i hbt
      rw [spec_ok]
      refine ⟨Or.inr (by omega), hlt', fun d hd hd' => ?_⟩
      rcases hd' with rfl | rfl
      · intro u v hu hv
        rw [hxl] at hu; rw [hxr] at hv
        cases hu; cases hv
        exact o.asymm xr xl (by rw [← hb]; exact hbt)
      · rw [show left.val + 1 = right.val by omega]; exact self _
    · rename_i hbf
      rw [spec_ok]
      refine ⟨Or.inl rfl, hl, fun d hd hd' => ?_⟩
      rcases hd' with rfl | rfl
      · exact self _
      · rw [show left.val + 1 = right.val by omega]
        intro u v hu hv
        rw [hxr] at hu; rw [hxl] at hv
        cases hu; cases hv
        rw [← hb]; simpa using hbf

theorem pop_loop_unfold (inst : fictionet_network.heap.Before T) (rows : Slice (Option T))
    (rest at' : Usize) :
    fictionet_network.heap.pop_loop inst rows rest at' =
      Std.bind (fictionet_network.heap.pop_loop.body inst rest rows at') (fun r =>
        match r with
        | cont x => fictionet_network.heap.pop_loop inst x.1 rest x.2
        | done x => ok x) := by
  unfold fictionet_network.heap.pop_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | x <;> rfl

theorem pop_loop_spec (inst : fictionet_network.heap.Before T) (lt : T → T → Bool) (o : Order lt)
    (hp : PureB inst lt) (rest : Usize) :
    ∀ (n : Nat) (rows : Slice (Option T)) (at' : Usize), rest.val - at'.val = n → at'.val ≤ rest.val →
      DownInv lt rows.val rest.val at'.val →
      fictionet_network.heap.pop_loop inst rows rest at' ⦃ r => Heap lt r.val rest.val ∧
        (contents r.val rest.val).Perm (contents rows.val rest.val) ∧
        r.val.length = rows.val.length ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro rows at' hn hat inv
    have hla := inv.le
    rw [pop_loop_unfold]
    simp only [fictionet_network.heap.pop_loop.body]
    have nochild : rest.val ≤ 2 * at'.val + 1 → Heap lt rows.val rest.val := by
      intro hge
      apply down_done inv
      intro d hd hd0 hpd
      have := par_eq d at'.val hpd hd0
      omega
    step as ⟨half, hhalf⟩
    by_cases hc : 2 * at'.val + 1 < rest.val
    · rw [iteT (show at' < half by scalar_tac)]
      step as ⟨i, hi⟩
      step as ⟨i2, hi2⟩
      step with smaller_spec inst lt o hp rows rest i2 hla inv.full (by omega)
        as ⟨child, hch, hchl, hchg⟩
      have hpc : par child.val = at'.val := by
        have := par_of at'.val
        rcases hch with h | h <;> rw [h, hi2, hi] <;> simp [this]
      have hc0 : 0 < child.val := by omega
      obtain ⟨x, hx⟩ := some_of_full inv.full hchl
      obtain ⟨y, hy⟩ := some_of_full inv.full (show at'.val < rest.val by omega)
      step with earlier_spec inst lt hp rows child at' (by omega) (by omega) x y hx hy as ⟨b, hb⟩
      split
      · rename_i hbt
        have hlt : lt x y = true := by rw [← hb]; exact hbt
        step with swap_spec rows at' child (by omega) (by omega) as ⟨r1, hr1⟩
        have inv' := down_step o inv hchl hc0 hpc x y hx hy hlt (by
          intro d hd hd0 hpd
          apply hchg d hd
          have := par_eq d at'.val hpd hd0
          rw [hi2, hi]; omega)
        rw [← hr1] at inv'
        apply WP.spec_mono (ih (rest.val - child.val) (by have := par_lt child.val hc0; omega)
          r1 child rfl (by omega) inv')
        intro r ⟨h1, h2, h3⟩
        refine ⟨h1, h2.trans ?_, h3.trans ?_⟩
        · rw [hr1]; exact contents_sw _ _ _ _ (by omega) hchl hla
        · rw [hr1, length_sw]
      · rename_i hbf
        have hge : lt x y = false := by rw [← hb]; simpa using hbf
        simp only [bind_ok, spec_ok]
        refine ⟨down_done inv ?_, List.Perm.refl _, trivial⟩
        intro d hd hd0 hpd u v hu hv
        rw [hy] at hv; cases hv
        have hdc := hchg d hd (by have := par_eq d at'.val hpd hd0; rw [hi2, hi]; omega) u x hu hx
        exact o.ntrans u x y hdc hge
    · rw [iteF (show ¬ at' < half by scalar_tac)]
      simp only [bind_ok, spec_ok]
      exact ⟨nochild (by omega), List.Perm.refl _, trivial⟩

/-- `pop` takes out an item no item of the heap comes out before. -/
theorem pop_spec (inst : fictionet_network.heap.Before T) (lt : T → T → Bool) (o : Order lt)
    (hp : PureB inst lt) (rows : Slice (Option T)) (len : Usize) (h : Heap lt rows.val len.val) :
    fictionet_network.heap.pop inst rows len ⦃ r =>
      (len.val = 0 → r.1 = none ∧ r.2 = rows) ∧
      (0 < len.val → ∃ x, Popped lt rows.val len.val r.1 r.2.val x) ⦄ := by
  unfold fictionet_network.heap.pop
  have hle := h.le
  split
  · rename_i hz
    have hz' : len.val = 0 := by scalar_tac
    rw [spec_ok]
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun hpos => absurd hz' (by omega)⟩
  · rename_i hnz
    have hpos : 0 < len.val := by have : len.val ≠ 0 := fun h => hnz (by scalar_tac); omega
    obtain ⟨x, hx⟩ := some_of_full h.full hpos
    step as ⟨last, hlast⟩
    step with swap_spec rows 0#usize last (by simp; omega) (by omega) as ⟨r1, hr1⟩
    have g1 := fun j => get_sw rows.val 0 last.val j (by omega) (by omega)
    step as ⟨o1, back, ho1, hback⟩
    · have := congrArg List.length hr1; rw [length_sw] at this; scalar_tac
    have hlastv : r1.val[last.val]'(by rw [hr1, length_sw]; omega) = some x := by
      rw [← get_eq _ _ (by rw [hr1, length_sw]; omega), hr1, g1, iteT rfl]
      exact hx
    rw [hlastv] at ho1
    subst ho1
    have hs : (back none).val = r1.val.set last.val none := by
      rw [hback, Slice.set_val_eq]
    have gs : ∀ j, get (back none).val j =
        if j = last.val then none else get (sw rows.val 0 last.val) j := by
      intro j
      rw [hs, get_set _ _ _ _ (by rw [hr1, length_sw]; omega), hr1]
    have inv : DownInv lt (back none).val last.val 0 :=
      { le := by rw [hs, List.length_set, hr1, length_sw]; omega
        full := fun i hi => by
          rw [gs, iteF (by omega), g1]
          split
          · exact h.full 0 hpos
          · split
            · exact h.full _ (by omega)
            · exact h.full i (by omega)
        vacant := fun i hi => by
          rw [gs]
          split
          · rfl
          · rw [g1, iteF (by omega), iteF (by omega)]
            exact h.vacant i (by omega)
        order := fun i hi hi0 hpi => by
          have := par_lt i hi0
          rw [ge_iff, gs, gs, iteF (by omega), iteF (by omega), g1, g1, iteF (by omega),
            iteF (by omega), iteF (by omega), iteF (by omega)]
          exact h.order i (by omega) hi0
        grand := fun h0 => by omega }
    apply WP.spec_bind (pop_loop_spec inst lt o hp last _ (back none) 0#usize rfl (by simp) inv)
    intro r ⟨h1, h2, h3⟩
    rw [spec_ok]
    refine ⟨fun hz => absurd hz (by omega), fun _ => ⟨x, ?_⟩⟩
    refine
      { val_eq := rfl
        heap := by rw [show len.val - 1 = last.val by omega]; exact h1
        perm := ?_
        least := fun y hy => by
          obtain ⟨i, hi, hg⟩ := (mem_contents _ _ _).mp hy
          exact heap_root o h i hi y x hg hx
        len_eq := by rw [h3, hs, List.length_set, hr1, length_sw] }
    show (contents rows.val len.val).Perm (x :: contents r.val (len.val - 1))
    rw [show len.val - 1 = last.val by omega]
    have hperm := contents_sw rows.val 0 last.val len.val hpos (by omega) hle
    have ht : (sw rows.val 0 last.val).take len.val =
        ((back none).val.take last.val) ++ [some x] := by
      rw [hs, List.take_set_of_le (by omega), hr1]
      have hl := congrArg List.length hr1
      rw [show len.val = last.val + 1 by omega, List.take_succ_eq_append_getElem
        (by rw [length_sw]; omega)]
      congr 2
      rw [← get_eq _ _ (by rw [length_sw]; omega), g1, iteT rfl]
      exact hx
    have hc : contents (sw rows.val 0 last.val) len.val =
        contents (back none).val last.val ++ [x] := by
      unfold contents; rw [ht, List.filterMap_append]; simp
    rw [hc] at hperm
    refine hperm.symm.trans ?_
    refine (List.perm_append_singleton _ _).trans ?_
    exact List.Perm.cons x h2.symm

end NetHeap

namespace NetRanked

theorem vacate_loop_unfold {T : Type} (rows : Slice (Option T)) (count at' : Usize) :
    fictionet_network.heap.vacate_loop rows count at' =
      Std.bind (fictionet_network.heap.vacate_loop.body count rows at') (fun r =>
        match r with
        | cont x => fictionet_network.heap.vacate_loop x.1 count x.2
        | done x => ok x) := by
  unfold fictionet_network.heap.vacate_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | x <;> rfl

/-- The loop empties rows `at'` up to `count` and leaves the others. -/
theorem vacate_loop_spec {T : Type} (count : Usize) :
    ∀ (n : Nat) (rows : Slice (Option T)) (at' : Usize), count.val - at'.val = n →
      at'.val ≤ count.val → count.val ≤ rows.val.length →
      fictionet_network.heap.vacate_loop rows count at' ⦃ r =>
        r.val.length = rows.val.length ∧
        ∀ i : Nat, r.val[i]? = if at'.val ≤ i ∧ i < count.val then some none else rows.val[i]? ⦄ := by
  intro n
  induction n with
  | zero =>
    intro rows at' hn hle hc
    rw [vacate_loop_unfold]
    simp only [fictionet_network.heap.vacate_loop.body]
    have hge : ¬ at' < count := by scalar_tac
    simp only [hge, ↓reduceIte, bind_ok, spec_ok]
    exact ⟨by simp, fun i => by rw [iteF (by omega)]⟩
  | succ n ih =>
    intro rows at' hn hle hc
    rw [vacate_loop_unfold]
    simp only [fictionet_network.heap.vacate_loop.body]
    have hlt : at' < count := by scalar_tac
    have hb : at'.val < rows.val.length := by omega
    simp only [hlt, ↓reduceIte]
    step as ⟨ob, ho, hback⟩
    obtain ⟨o, back⟩ := ob
    simp only at ho hback ⊢
    step as ⟨at1, hat1⟩
    subst hback
    apply WP.spec_mono (ih (rows.set at' none) at1 (by omega) (by omega)
      (by simp [Slice.set_val_eq]; omega))
    intro r ⟨hl, hr⟩
    refine ⟨by rw [hl]; simp [Slice.set_val_eq], fun i => ?_⟩
    rw [hr i, Slice.set_val_eq, List.getElem?_set]
    by_cases hi : at'.val = i
    · subst hi
      simp [show at'.val < rows.val.length by omega, show ¬ at1.val ≤ at'.val by omega]
      omega
    · by_cases h1 : at1.val ≤ i ∧ i < count.val
      · rw [iteT h1, iteT ⟨by omega, h1.2⟩]
      · rw [iteF h1, iteF hi]
        by_cases h2 : at'.val ≤ i ∧ i < count.val
        · omega
        · rw [iteF h2]

/-- `vacate` empties the first `count` rows, or refuses and changes nothing
when there are fewer. -/
theorem vacate_spec {T : Type} (rows : Slice (Option T)) (count : Usize) :
    fictionet_network.heap.vacate rows count ⦃ r =>
      (r.1 = decide (count.val ≤ rows.val.length)) ∧ r.2.val.length = rows.val.length ∧
      ∀ i : Nat, r.2.val[i]? = if r.1 ∧ i < count.val then some none else rows.val[i]? ⦄ := by
  unfold fictionet_network.heap.vacate
  dsimp only
  split
  · rename_i hlt
    have : rows.val.length < count.val := by scalar_tac
    simp only [spec_ok]
    refine ⟨by simp; omega, by simp, fun i => ?_⟩
    simp
  · rename_i hge
    have hge' : count.val ≤ rows.val.length := by scalar_tac
    step with vacate_loop_spec count _ rows 0#usize rfl (by simp) hge' as ⟨r, hl, hr⟩
    refine ⟨by simp; omega, hl, fun i => ?_⟩
    rw [hr i]
    simp

end NetRanked
