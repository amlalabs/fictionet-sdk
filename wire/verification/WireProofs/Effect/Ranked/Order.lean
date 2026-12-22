module

public import WireProofs.Lemmas.Ranked
import all FictionetNetwork.Groups.heap_Ranked_down_loop_body
import all FictionetNetwork.Groups.heap_Ranked_earlier
import all FictionetNetwork.Groups.heap_Ranked_exchange
import all FictionetNetwork.Groups.heap_Ranked_up_loop_body

@[expose] public section

/-! # Effect lemmas for `Ranked` order maintenance

Effect lemmas for `earlier`, `exchange`, `up_loop`, `down_loop`, `down`, and
`up`+`down` on `Ranked` in `network/src/heap.rs`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetHeap

namespace NetRanked

theorem earlier_spec (r : Rk) (n : Nat) (h : Links r n) (a b : Usize)
    (ha : a.val < r.len.val) (hb : b.val < r.len.val) (x y : U128)
    (hx : get (ks r) a.val = some x) (hy : get (ks r) b.val = some y) :
    fictionet_network.heap.Ranked.earlier (asRef _) (asMut _) (asRef _) (asMut _)
      (asRef _) (asMut _) r a b ⦃ v => v = u128Lt x y ⦄ := by
  unfold fictionet_network.heap.Ranked.earlier
  simp only [asRef_ok, bind_ok]
  rw [get_ks, iteT ha] at hx
  rw [get_ks, iteT hb] at hy
  have hla := h.le
  have hka := (h.fwd a.val ha).1
  have hkb := (h.fwd b.val hb).1
  have hkl := h.times_len
  step as ⟨i, hi⟩
  have hiv : i.val = ordAt r a.val := by rw [hi, ordAt_eq _ _ (by omega)]
  step as ⟨o, ho⟩
  rw [keyOf_eq _ _ (by omega), hiv, hx] at ho
  subst ho
  simp only
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = ordAt r b.val := by rw [hi1, ordAt_eq _ _ (by omega)]
  step as ⟨o1, ho1⟩
  rw [keyOf_eq _ _ (by omega), hi1v, hy] at ho1
  subst ho1
  simp [u128Lt]

/-- `exchange` swaps two rows of the heap and keeps every id's key. -/
theorem exchange_spec (r : Rk) (n : Nat) (h : Links r n) (a b : Usize)
    (ha : a.val < r.len.val) (hb : b.val < r.len.val) :
    fictionet_network.heap.Ranked.exchange (asRef _) (asMut _) (asRef _) (asMut _)
      (asRef _) (asMut _) r a b ⦃ r' => Links r' n ∧ r'.len = r.len ∧
      (∀ j, keyOf r' j = keyOf r j) ∧ ks r' = sw (ks r) a.val b.val ⦄ := by
  unfold fictionet_network.heap.Ranked.exchange
  simp only [asMut_ok, bind_ok]
  have hla := h.le
  have hrl := h.rows_len
  have hfa := h.fwd a.val ha
  have hfb := h.fwd b.val hb
  have hfa1 := hfa.1
  have hfb1 := hfb.1
  step as ⟨first, hfirst⟩
  have hf : first.val = ordAt r a.val := by rw [hfirst, ordAt_eq _ _ (by omega)]
  step as ⟨second, hsecond⟩
  have hs : second.val = ordAt r b.val := by rw [hsecond, ordAt_eq _ _ (by omega)]
  have hsl : second.val < r.rows.val.length := by omega
  have hfl : first.val < r.rows.val.length := by omega
  step as ⟨order1, horder1⟩
  step as ⟨order2, horder2⟩
  step as ⟨rows1, hrows1⟩
  step as ⟨rows2, hrows2⟩
  subst horder1 horder2 hrows1 hrows2
  exact exchange_post r n h a b ha hb first second hf hs

theorem up_loop_unfold (r : Rk) (at' : Usize) :
    fictionet_network.heap.Ranked.up_loop (asRef _) (asMut _) (asRef _) (asMut _)
      (asRef _) (asMut _) r at' =
      Std.bind (fictionet_network.heap.Ranked.up_loop.body (asRef _) (asMut _) (asRef _) (asMut _)
        (asRef _) (asMut _) r at') (fun x =>
        match x with
        | cont y => fictionet_network.heap.Ranked.up_loop (asRef _) (asMut _) (asRef _) (asMut _)
            (asRef _) (asMut _) y.1 y.2
        | done y => ok y) := by
  unfold fictionet_network.heap.Ranked.up_loop
  simp only
  conv_lhs => rw [loop]
  congr 1
  funext x
  rcases x with ⟨a, b⟩ | y <;> rfl

theorem up_loop_spec (n : Nat) :
    ∀ (m : Nat) (r : Rk) (at' : Usize), at'.val = m → Links r n →
      HoleInv u128Lt (ks r) r.len.val at'.val →
      fictionet_network.heap.Ranked.up_loop (asRef _) (asMut _) (asRef _) (asMut _)
        (asRef _) (asMut _) r at' ⦃ x => UpLoopPost n r x.2 x.1 ⦄ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r at' hm h inv
    have hal := inv.alt
    rw [up_loop_unfold]
    simp only [fictionet_network.heap.Ranked.up_loop.body]
    split
    · rename_i hpos
      have hpos' : 0 < at'.val := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨parent, hparent⟩
      have hpv : parent.val = par at'.val := by rw [hparent, hi]; rfl
      have hplt := par_lt at'.val hpos'
      obtain ⟨x, hx⟩ := some_of_full inv.full hal
      obtain ⟨y, hy⟩ := some_of_full inv.full (show par at'.val < r.len.val by omega)
      step with earlier_spec r n h at' parent hal (by omega) x y hx
        (by rw [hpv]; exact hy) as ⟨b, hb⟩
      split
      · rename_i hbt
        have hlt : u128Lt x y = true := by rw [← hb]; exact hbt
        step with exchange_spec r n h at' parent hal (by omega) as ⟨r1, h1, hl1, hk1, hs1⟩
        have inv' := hole_step u128_order inv hpos' y hy
        rw [← hpv, ← hs1, ← hl1] at inv'
        apply WP.spec_mono (ih parent.val (by omega) r1 parent rfl h1 inv')
        intro z hz
        exact
          { links := hz.links
            len_eq := hz.len_eq.trans hl1
            keys_eq := fun j => (hz.keys_eq j).trans (hk1 j)
            down_inv := by rw [← hl1]; exact hz.down_inv
            at_lt := by rw [← hl1]; exact hz.at_lt }
      · rename_i hbf
        have hge : u128Lt x y = false := by rw [← hb]; simpa using hbf
        simp only [bind_ok]; rw [spec_ok]
        refine
          { links := h
            len_eq := rfl
            keys_eq := fun _ => rfl
            down_inv := hole_done inv (Or.inr ?_)
            at_lt := hal }
        intro u v hu hv
        rw [hx] at hu; rw [hy] at hv
        cases hu; cases hv; exact hge
    · rename_i hz
      have hz' : at'.val = 0 := by scalar_tac
      simp only [bind_ok]; rw [spec_ok]
      exact
        { links := h
          len_eq := rfl
          keys_eq := fun _ => rfl
          down_inv := hole_done inv (Or.inl hz')
          at_lt := hal }

theorem down_loop_unfold (r : Rk) (at' : Usize) :
    fictionet_network.heap.Ranked.down_loop (asRef _) (asMut _) (asRef _) (asMut _)
      (asRef _) (asMut _) r at' =
      Std.bind (fictionet_network.heap.Ranked.down_loop.body (asRef _) (asMut _) (asRef _) (asMut _)
        (asRef _) (asMut _) r at') (fun x =>
        match x with
        | cont y => fictionet_network.heap.Ranked.down_loop (asRef _) (asMut _) (asRef _) (asMut _)
            (asRef _) (asMut _) y.1 y.2
        | done y => ok y) := by
  unfold fictionet_network.heap.Ranked.down_loop
  simp only
  conv_lhs => rw [loop]
  congr 1
  funext x
  rcases x with ⟨a, b⟩ | y <;> rfl

/-- The `Ranked` a `down` loop returns. -/
def ofParts (x : Slice Usize × Usize × Slice (Option Usize) × Slice (Option U128)) : Rk :=
  let (order, len, rows, times) := x
  fictionet_network.heap.Ranked.mk order len rows times

theorem down_loop_spec (n : Nat) :
    ∀ (m : Nat) (r : Rk) (at' : Usize), r.len.val - at'.val = m → at'.val ≤ r.len.val →
      Links r n → DownInv u128Lt (ks r) r.len.val at'.val →
      fictionet_network.heap.Ranked.down_loop (asRef _) (asMut _) (asRef _) (asMut _)
        (asRef _) (asMut _) r at' ⦃ x => RInv u128Lt (ofParts x) n ∧ (ofParts x).len = r.len ∧
        ∀ j, keyOf (ofParts x) j = keyOf r j ⦄ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r at' hm hat h inv
    have hla := inv.le
    have hln := h.len_le
    rw [down_loop_unfold]
    simp only [fictionet_network.heap.Ranked.down_loop.body]
    have self : ofParts (r.order, r.len, r.rows, r.times) = r := rfl
    have nochild : r.len.val ≤ 2 * at'.val + 1 → Heap u128Lt (ks r) r.len.val := by
      intro hge
      apply down_done inv
      intro d hd hd0 hpd
      have := par_eq d at'.val hpd hd0
      rw [ks_length] at hla
      omega
    step as ⟨half, hhalf⟩
    by_cases hc : 2 * at'.val + 1 < r.len.val
    · rw [iteT (show at' < half by scalar_tac)]
      step as ⟨i, hi⟩
      step as ⟨left, hleft⟩
      step as ⟨i2, hi2⟩
      obtain ⟨xl, hxl⟩ := some_of_full inv.full (show left.val < r.len.val by omega)
      have hself : ∀ d, Ge u128Lt (ks r) d d := by
        intro d u v hu hv; rw [hu] at hv; cases hv; exact u128_order.irrefl u
      have hchild : (if i2 < r.len then do
            let b ← fictionet_network.heap.Ranked.earlier (asRef _) (asMut _) (asRef _) (asMut _)
              (asRef _) (asMut _) r i2 left
            if b = true then ok i2 else ok left
          else ok left) ⦃ c => (c.val = left.val ∨ c.val = left.val + 1) ∧ c.val < r.len.val ∧
            ∀ d, d < r.len.val → (d = left.val ∨ d = left.val + 1) → Ge u128Lt (ks r) d c.val ⦄ := by
        split
        · rename_i hlt
          have hlt' : i2.val < r.len.val := by scalar_tac
          obtain ⟨xr, hxr⟩ := some_of_full inv.full hlt'
          step with earlier_spec r n h i2 left hlt' (by omega) xr xl hxr hxl as ⟨b, hb⟩
          split
          · rename_i hbt
            rw [spec_ok]
            refine ⟨Or.inr (by omega), hlt', fun d hd hd' => ?_⟩
            rcases hd' with rfl | rfl
            · intro u v hu hv
              rw [hxl] at hu; rw [hxr] at hv
              cases hu; cases hv
              exact u128_order.asymm xr xl (by rw [← hb]; exact hbt)
            · rw [show left.val + 1 = i2.val by omega]; exact hself _
          · rename_i hbf
            rw [spec_ok]
            refine ⟨Or.inl rfl, by omega, fun d hd hd' => ?_⟩
            rcases hd' with rfl | rfl
            · exact hself _
            · rw [show left.val + 1 = i2.val by omega]
              intro u v hu hv
              rw [hxr] at hu; rw [hxl] at hv
              cases hu; cases hv
              rw [← hb]; simpa using hbf
        · rename_i hge
          rw [spec_ok]
          refine ⟨Or.inl rfl, by omega, fun d hd hd' => ?_⟩
          rcases hd' with rfl | rfl
          · exact hself _
          · have : r.len.val ≤ i2.val := by scalar_tac
            omega
      apply WP.spec_bind hchild
      intro child ⟨hch, hchl, hchg⟩
      have hpc : par child.val = at'.val := by
        have := par_of at'.val
        rcases hch with e | e <;> rw [e, hleft, hi] <;> simp [this]
      have hc0 : 0 < child.val := by omega
      obtain ⟨x, hx⟩ := some_of_full inv.full hchl
      obtain ⟨y, hy⟩ := some_of_full inv.full (show at'.val < r.len.val by omega)
      step with earlier_spec r n h child at' hchl (by omega) x y hx hy as ⟨b, hb⟩
      split
      · rename_i hbt
        have hlt : u128Lt x y = true := by rw [← hb]; exact hbt
        step with exchange_spec r n h at' child (by omega) hchl as ⟨r1, h1, hl1, hk1, hs1⟩
        have inv' := down_step u128_order inv hchl hc0 hpc x y hx hy hlt (by
          intro d hd hd0 hpd
          apply hchg d hd
          have := par_eq d at'.val hpd hd0
          rw [hleft, hi]; omega)
        rw [← hs1, ← hl1] at inv'
        apply WP.spec_mono (ih (r1.len.val - child.val)
          (by rw [hl1]; have := par_lt child.val hc0; omega)
          r1 child rfl (by rw [hl1]; omega) h1 inv')
        intro z ⟨z1, z2, z3⟩
        exact ⟨z1, z2.trans hl1, fun j => (z3 j).trans (hk1 j)⟩
      · rename_i hbf
        have hge : u128Lt x y = false := by rw [← hb]; simpa using hbf
        simp only [bind_ok]; rw [spec_ok, self]
        refine ⟨{ links := h, heap := down_done inv ?_ }, rfl, fun _ => rfl⟩
        intro d hd hd0 hpd u v hu hv
        rw [hy] at hv; cases hv
        have hdc := hchg d hd (by have := par_eq d at'.val hpd hd0; rw [hleft, hi]; omega) u x hu hx
        exact u128_order.ntrans u x y hdc hge
    · rw [iteF (show ¬ at' < half by scalar_tac)]
      simp only [bind_ok]; rw [spec_ok, self]
      exact ⟨{ links := h, heap := nochild (by omega) }, rfl, fun _ => rfl⟩

/-- `down` restores the heap. -/
theorem down_spec (n : Nat) (r : Rk) (at' : Usize) (hat : at'.val < r.len.val)
    (h : Links r n) (inv : DownInv u128Lt (ks r) r.len.val at'.val) :
    fictionet_network.heap.Ranked.down (asRef _) (asMut _) (asRef _) (asMut _)
      (asRef _) (asMut _) r at' ⦃ r' => RInv u128Lt r' n ∧ r'.len = r.len ∧
      ∀ j, keyOf r' j = keyOf r j ⦄ := by
  unfold fictionet_network.heap.Ranked.down
  apply WP.spec_bind (down_loop_spec n _ r at' rfl (by omega) h inv)
  intro x ⟨hx1, hx2, hx3⟩
  rcases x with ⟨order, len, rows, times⟩
  exact (spec_ok _).2 ⟨hx1, hx2, hx3⟩

/-- `up` then `down` restore the heap after one row's key changed. -/
theorem up_down_spec (n : Nat) (r : Rk) (at' : Usize) (h : Links r n)
    (inv : HoleInv u128Lt (ks r) r.len.val at'.val) :
    (do
      let (at1, r1) ← fictionet_network.heap.Ranked.up (asRef _) (asMut _) (asRef _) (asMut _)
        (asRef _) (asMut _) r at'
      fictionet_network.heap.Ranked.down (asRef _) (asMut _) (asRef _) (asMut _)
        (asRef _) (asMut _) r1 at1)
      ⦃ r' => RInv u128Lt r' n ∧ r'.len = r.len ∧ ∀ j, keyOf r' j = keyOf r j ⦄ := by
  apply WP.spec_bind (up_loop_spec n _ r at' rfl h inv)
  intro p hp
  rcases p with ⟨a1, x2⟩
  have hd1 := hp.down_inv
  have ha1 := hp.at_lt
  rw [← hp.len_eq] at hd1 ha1
  apply WP.spec_mono (down_spec n x2 a1 ha1 hp.links hd1)
  intro z ⟨z1, z2, z3⟩
  exact ⟨z1, z2.trans hp.len_eq, fun j => (z3 j).trans (hp.keys_eq j)⟩

end NetRanked
