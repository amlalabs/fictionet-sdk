module

public import FictionetCore
public import FictionetNetwork
public import NetBasic

@[expose] public section

/-! # Heaps

Theorems about the Aeneas translation of the plain heap in
`network/src/heap.rs` (`place`, `swap`, `earlier`, `push`, `smaller`, `pop`),
one per translated function, for every input.

A heap is the first `len` rows of a store: those rows hold items, the rows
from `len` on are vacant, and no item comes out before its parent
(`Heap lt rows len`). The order is `Before`, which the translated test
computes as `lt` on every pair (`PureB`); `lt` is a strict weak order
(`Order`). `push` adds an item, `pop` takes out an item no other comes out
before; the items of the heap (`contents`) change by exactly that item.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic

namespace NetHeap

variable {T : Type}

/-- A strict weak order: nothing comes before itself, and both coming before
and not coming before chain. -/
structure Order (lt : T → T → Bool) : Prop where
  irrefl : ∀ a, lt a a = false
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true
  ntrans : ∀ a b c, lt a b = false → lt b c = false → lt a c = false

theorem Order.asymm {lt : T → T → Bool} (o : Order lt) (a b : T) (h : lt a b = true) :
    lt b a = false := by
  cases hb : lt b a with
  | false => rfl
  | true => have := o.trans a b a h hb; rw [o.irrefl] at this; cases this

/-- The translated test computes `lt` on every pair. -/
def PureB (inst : fictionet_network.heap.Before T) (lt : T → T → Bool) : Prop :=
  ∀ a b, inst.before a b = ok (lt a b)

/-- The item in row `i`, if any. -/
def get (rows : List (Option T)) (i : Nat) : Option T := (rows[i]?).getD none

/-- Row `i`'s item does not come out before row `j`'s. -/
def Ge (lt : T → T → Bool) (rows : List (Option T)) (i j : Nat) : Prop :=
  ∀ x y, get rows i = some x → get rows j = some y → lt x y = false

/-- A row's parent. -/
def par (i : Nat) : Nat := (i - 1) / 2

structure Heap (lt : T → T → Bool) (rows : List (Option T)) (len : Nat) : Prop where
  le : len ≤ rows.length
  full : ∀ i, i < len → (get rows i).isSome
  vacant : ∀ i, len ≤ i → get rows i = none
  order : ∀ i, i < len → 0 < i → Ge lt rows i (par i)

/-- The items of the fictionet_network.heap. -/
def contents (rows : List (Option T)) (len : Nat) : List T := (rows.take len).filterMap id

/-- Rows `a` and `b` exchanged. -/
def sw (rows : List (Option T)) (a b : Nat) : List (Option T) :=
  (rows.set a (get rows b)).set b (get rows a)

theorem get_eq (rows : List (Option T)) (i : Nat) (h : i < rows.length) : get rows i = rows[i] := by
  simp [get, List.getElem?_eq_getElem h]

theorem get_out (rows : List (Option T)) (i : Nat) (h : rows.length ≤ i) : get rows i = none := by
  simp [get, List.getElem?_eq_none h]

theorem length_sw (rows : List (Option T)) (a b : Nat) : (sw rows a b).length = rows.length := by
  simp [sw]

theorem get_set (rows : List (Option T)) (a i : Nat) (x : Option T) (ha : a < rows.length) :
    get (rows.set a x) i = if i = a then x else get rows i := by
  simp only [get, List.getElem?_set]
  by_cases h : i = a
  · subst h; simp [ha]
  · simp [Ne.symm h, h]

theorem get_sw (rows : List (Option T)) (a b i : Nat) (ha : a < rows.length) (hb : b < rows.length) :
    get (sw rows a b) i = if i = b then get rows a else if i = a then get rows b else get rows i := by
  unfold sw
  rw [get_set _ _ _ _ (by simp; exact hb), get_set _ _ _ _ ha]

theorem sw_perm (rows : List (Option T)) (a b : Nat) (ha : a < rows.length) (hb : b < rows.length) :
    (sw rows a b).Perm rows := by
  have : sw rows a b = rows.swap a b := by
    rw [List.swap_eq]; simp only [ha, hb, and_self, ↓reduceDIte]; rw [sw, get_eq _ _ hb, get_eq _ _ ha]
  rw [this]
  exact List.swap_perm rows a b

theorem take_sw (rows : List (Option T)) (a b n : Nat) (ha : a < n) (hb : b < n) :
    (sw rows a b).take n = sw (rows.take n) a b := by
  have hta : get (rows.take n) a = get rows a := by
    simp [get, ha]
  have htb : get (rows.take n) b = get rows b := by
    simp [get, hb]
  simp only [sw, List.take_set, hta, htb]

theorem contents_sw (rows : List (Option T)) (a b n : Nat) (ha : a < n) (hb : b < n)
    (hn : n ≤ rows.length) : (contents (sw rows a b) n).Perm (contents rows n) := by
  unfold contents
  rw [take_sw rows a b n ha hb]
  apply List.Perm.filterMap
  apply sw_perm <;> simp <;> omega

/-! ## The translated helpers -/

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

theorem place_spec (rows : alloc.vec.Vec (Option T)) (at' : Usize) (item : T)
    (hat : at'.val ≤ rows.val.length) (hroom : at'.val < Usize.max) :
    fictionet_network.heap.place rows at' item ⦃ r => r.val.length = max rows.val.length (at'.val + 1) ∧
      ∀ i, get r.val i = if i = at'.val then some item else get rows.val i ⦄ := by
  unfold fictionet_network.heap.place
  simp only
  split
  · rename_i hlt
    have hlt' : at'.val < rows.val.length := by scalar_tac
    step as ⟨o, back, ho, hback⟩
    subst hback
    simp only [alloc.vec.Vec.set_val_eq, List.length_set]
    refine ⟨by omega, fun i => ?_⟩
    rw [get_set _ _ _ _ hlt']
  · rename_i hge
    have he : at'.val = rows.val.length := by scalar_tac
    step as ⟨r, hr⟩
    rw [hr]
    refine ⟨by simp; omega, fun i => ?_⟩
    simp only [get, List.getElem?_append, List.getElem?_singleton]
    by_cases h : i = at'.val
    · subst h; simp [he]
    · by_cases h2 : i < rows.val.length
      · simp [h, h2]
      · have h3 : i - rows.val.length ≠ 0 := by omega
        simp [h, h2, h3]

/-! ## Moving an item up -/

/-- One optional item does not come out before another. -/
def GeV (lt : T → T → Bool) (u v : Option T) : Prop :=
  ∀ x y, u = some x → v = some y → lt x y = false

theorem ge_iff (lt : T → T → Bool) (rows : List (Option T)) (i j : Nat) :
    Ge lt rows i j ↔ GeV lt (get rows i) (get rows j) := Iff.rfl

theorem par_lt (i : Nat) (h : 0 < i) : par i < i := by unfold par; omega

/-- A heap of `len` rows but for row `a`, which may come out before its
parent; its children do not come out before that parent. -/
structure UpInv (lt : T → T → Bool) (rows : List (Option T)) (len a : Nat) : Prop where
  le : len ≤ rows.length
  full : ∀ i, i < len → (get rows i).isSome
  vacant : ∀ i, len ≤ i → get rows i = none
  order : ∀ i, i < len → 0 < i → i ≠ a → Ge lt rows i (par i)
  grand : 0 < a → ∀ c, c < len → 0 < c → par c = a → Ge lt rows c (par a)
  alt : a < len

theorem some_of_full {rows : List (Option T)} {len i : Nat}
    (full : ∀ i, i < len → (get rows i).isSome) (h : i < len) : ∃ x, get rows i = some x := by
  have := full i h
  cases hg : get rows i with
  | none => rw [hg] at this; cases this
  | some x => exact ⟨x, rfl⟩

theorem up_step {lt : T → T → Bool} (o : Order lt) {rows : List (Option T)} {len a : Nat}
    (inv : UpInv lt rows len a) (ha : 0 < a) (x y : T) (hx : get rows a = some x)
    (hy : get rows (par a) = some y) (hlt : lt x y = true) :
    UpInv lt (sw rows a (par a)) len (par a) := by
  have hpa := par_lt a ha
  have hal := inv.alt
  have hla := inv.le
  have g := fun j => get_sw rows a (par a) j (by omega) (by omega)
  refine ⟨by rw [length_sw]; exact hla, ?_, ?_, ?_, ?_, by omega⟩
  · intro i hi
    rw [g]
    split
    · exact inv.full a hal
    · split
      · exact inv.full _ (by omega)
      · exact inv.full i hi
  · intro i hi
    rw [g]
    rw [iteF (by omega), iteF (by omega)]
    exact inv.vacant i hi
  · intro i hi hi0 hne
    rw [ge_iff, g, g]
    by_cases hia : i = a
    · subst hia
      rw [iteF (by omega), iteT rfl, iteT rfl]
      intro u v hu hv
      rw [hy] at hu; rw [hx] at hv
      cases hu; cases hv
      exact o.asymm x y hlt
    · rw [iteF hne, iteF hia]
      by_cases hpi : par i = par a
      · rw [iteT hpi]
        intro u v hu hv
        rw [hx] at hv; cases hv
        have hge := inv.order i hi hi0 hia u y hu (by rw [hpi]; exact hy)
        cases hc : lt u x with
        | false => rfl
        | true => have := o.trans u x y hc hlt; rw [hge] at this; cases this
      · rw [iteF hpi]
        by_cases hpa' : par i = a
        · rw [iteT hpa']
          have := inv.grand ha i hi hi0 hpa'
          exact this
        · rw [iteF hpa']
          exact inv.order i hi hi0 hia
  · intro hp0 c hc hc0 hpc
    have hpp := par_lt (par a) hp0
    have hcpar := par_lt c hc0
    rw [ge_iff, g c, g (par (par a))]
    rw [iteF (show par (par a) ≠ par a by omega), iteF (show par (par a) ≠ a by omega)]
    by_cases hca : c = a
    · rw [iteF (show c ≠ par a by omega), iteT hca]
      exact inv.order (par a) (by omega) hp0 (by omega)
    · rw [iteF (show c ≠ par a by omega), iteF hca]
      intro u v hu hv
      obtain ⟨w, hw⟩ := some_of_full inv.full (show par a < len by omega)
      have h1 := inv.order c hc hc0 hca u w hu (by rw [hpc]; exact hw)
      have h2 := inv.order (par a) (by omega) hp0 (by omega) w v hw hv
      exact o.ntrans u w v h1 h2

theorem up_done {lt : T → T → Bool} {rows : List (Option T)} {len a : Nat}
    (inv : UpInv lt rows len a) (h : a = 0 ∨ Ge lt rows a (par a)) : Heap lt rows len := by
  refine ⟨inv.le, inv.full, inv.vacant, fun i hi hi0 => ?_⟩
  by_cases hia : i = a
  · subst hia
    rcases h with h | h
    · omega
    · exact h
  · exact inv.order i hi hi0 hia

theorem push_loop_unfold (inst : fictionet_network.heap.Before T) (rows : alloc.vec.Vec (Option T)) (at' : Usize) :
    fictionet_network.heap.push_loop inst rows at' = Std.bind (fictionet_network.heap.push_loop.body inst rows at') (fun r =>
      match r with
      | cont x => fictionet_network.heap.push_loop inst x.1 x.2
      | done x => ok x) := by
  unfold fictionet_network.heap.push_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | x <;> rfl

theorem push_loop_spec (inst : fictionet_network.heap.Before T) (lt : T → T → Bool) (o : Order lt) (hp : PureB inst lt)
    (len : Nat) :
    ∀ (n : Nat) (rows : alloc.vec.Vec (Option T)) (at' : Usize), at'.val = n →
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
      step with earlier_spec inst lt hp (alloc.vec.Vec.deref rows) at' parent
        (by simp [alloc.vec.Vec.deref]; omega) (by simp [alloc.vec.Vec.deref]; omega) x y
        (by simpa [alloc.vec.Vec.deref] using hx) (by simpa [alloc.vec.Vec.deref, hpv] using hy) as ⟨b, hb⟩
      split
      · rename_i hbt
        have hlt : lt x y = true := by rw [← hb]; exact hbt
        simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
        step with swap_spec rows.slice at' parent (by show at'.val < rows.val.length; omega)
          (by show parent.val < rows.val.length; omega) as ⟨s2, hs2⟩
        have hval : rows.slice.val = rows.val := rfl
        rw [hval, hpv] at hs2
        have inv' := up_step o inv hpos' x y hx hy hlt
        rw [← hs2] at inv'
        apply WP.spec_mono (ih parent.val (by omega) ({ slice := s2 } : alloc.vec.Vec (Option T)) parent rfl
          (by rw [hpv]; exact inv'))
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

theorem contents_place (rows rows' : List (Option T)) (len : Nat) (item : T) (hle : len ≤ rows.length)
    (hlen : rows'.length = max rows.length (len + 1))
    (hget : ∀ i, get rows' i = if i = len then some item else get rows i) :
    (contents rows' (len + 1)).Perm (contents rows len ++ [item]) := by
  have ht : rows'.take (len + 1) = rows.take len ++ [some item] := by
    apply List.ext_getElem?
    intro i
    have := hget i
    simp only [get] at this
    simp only [List.getElem?_take, List.getElem?_append, List.getElem?_singleton, List.length_take]
    by_cases h1 : i < len
    · have hne : i ≠ len := by omega
      rw [iteF hne] at this
      have hi' : i < rows'.length := by omega
      have hi : i < rows.length := by omega
      simp only [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi, Option.getD_some] at this
      simp [h1, show i < len + 1 by omega, Nat.min_eq_left hle, List.getElem?_eq_getElem hi',
        List.getElem?_eq_getElem hi, this]
    · by_cases h2 : i = len
      · subst h2
        rw [iteT rfl] at this
        have hi' : i < rows'.length := by omega
        simp only [List.getElem?_eq_getElem hi', Option.getD_some] at this
        simp [Nat.min_eq_left hle, List.getElem?_eq_getElem hi', this]
      · simp [h1, show ¬ i < len + 1 by omega, Nat.min_eq_left hle]
        omega
  unfold contents
  rw [ht, List.filterMap_append]
  simp

/-- `push` adds an item to the fictionet_network.heap. -/
theorem push_spec (inst : fictionet_network.heap.Before T) (lt : T → T → Bool) (o : Order lt) (hp : PureB inst lt)
    (rows : alloc.vec.Vec (Option T)) (len : Usize) (item : T) (h : Heap lt rows.val len.val)
    (hroom : len.val < Usize.max) :
    fictionet_network.heap.push inst rows len item ⦃ r => Heap lt r.val (len.val + 1) ∧
      (contents r.val (len.val + 1)).Perm (contents rows.val len.val ++ [item]) ∧
      r.val.length = max rows.val.length (len.val + 1) ⦄ := by
  unfold fictionet_network.heap.push
  step with place_spec rows len item h.le hroom as ⟨rows1, hlen1, hget1⟩
  have inv : UpInv lt rows1.val (len.val + 1) len.val := by
    refine ⟨by rw [hlen1]; omega, ?_, ?_, ?_, ?_, by omega⟩
    · intro i hi
      rw [hget1]
      split
      · rfl
      · exact h.full i (by omega)
    · intro i hi
      rw [hget1, iteF (by omega)]
      exact h.vacant i (by omega)
    · intro i hi hi0 hne
      rw [ge_iff, hget1, hget1, iteF hne, iteF (by have := par_lt i hi0; omega)]
      exact h.order i (by omega) hi0
    · intro _ c hc hc0 hpc
      have := par_lt c hc0
      omega
  apply WP.spec_mono (push_loop_spec inst lt o hp (len.val + 1) _ rows1 len rfl inv)
  intro r ⟨h1, h2, h3⟩
  exact ⟨h1, h2.trans (contents_place _ _ _ _ h.le hlen1 hget1), h3.trans hlen1⟩

/-! ## Moving an item down -/

theorem par_eq (d a : Nat) (h : par d = a) (hd : 0 < d) : 2 * a + 1 ≤ d ∧ d ≤ 2 * a + 2 := by
  unfold par at h; omega

theorem par_of (a : Nat) : par (2 * a + 1) = a ∧ par (2 * a + 2) = a := by
  unfold par; omega

/-- A heap of `len` rows but for the children of row `a`, which may come out
before it; they do not come out before its parent. -/
structure DownInv (lt : T → T → Bool) (rows : List (Option T)) (len a : Nat) : Prop where
  le : len ≤ rows.length
  full : ∀ i, i < len → (get rows i).isSome
  vacant : ∀ i, len ≤ i → get rows i = none
  order : ∀ i, i < len → 0 < i → par i ≠ a → Ge lt rows i (par i)
  grand : 0 < a → ∀ c, c < len → 0 < c → par c = a → Ge lt rows c (par a)

theorem down_step {lt : T → T → Bool} (o : Order lt) {rows : List (Option T)} {len a c : Nat}
    (inv : DownInv lt rows len a) (hc : c < len) (hc0 : 0 < c) (hpc : par c = a)
    (x y : T) (hx : get rows c = some x) (hy : get rows a = some y) (hlt : lt x y = true)
    (hsib : ∀ d, d < len → 0 < d → par d = a → Ge lt rows d c) :
    DownInv lt (sw rows a c) len c := by
  have hca := par_lt c hc0
  rw [hpc] at hca
  have hla := inv.le
  have g := fun j => get_sw rows a c j (by omega) (by omega)
  refine ⟨by rw [length_sw]; exact hla, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [g]
    split
    · exact inv.full a (by omega)
    · split
      · exact inv.full c hc
      · exact inv.full i hi
  · intro i hi
    rw [g, iteF (by omega), iteF (by omega)]
    exact inv.vacant i hi
  · intro i hi hi0 hne
    have hpi := par_lt i hi0
    rw [ge_iff, g, g]
    by_cases hic : i = c
    · subst hic
      rw [iteT rfl, iteF (show par i ≠ i by omega), iteT hpc]
      intro u v hu hv
      rw [hy] at hu; rw [hx] at hv
      cases hu; cases hv
      exact o.asymm x y hlt
    · rw [iteF hic, iteF hne]
      by_cases hia : i = a
      · subst hia
        rw [iteT rfl, iteF (show par i ≠ i by omega)]
        exact inv.grand hi0 c hc hc0 hpc
      · rw [iteF hia]
        by_cases hpa : par i = a
        · rw [iteT hpa]
          exact hsib i hi hi0 hpa
        · rw [iteF hpa]
          exact inv.order i hi hi0 hpa
  · intro _ d hd hd0 hpd
    have hdp := par_lt d hd0
    rw [hpd] at hdp
    rw [ge_iff, g, g, hpc, iteF (show d ≠ c by omega), iteF (show d ≠ a by omega),
      iteF (show a ≠ c by omega), iteT rfl]
    have := inv.order d hd hd0 (by omega)
    rw [hpd] at this
    exact this

theorem down_done {lt : T → T → Bool} {rows : List (Option T)} {len a : Nat}
    (inv : DownInv lt rows len a) (h : ∀ d, d < len → 0 < d → par d = a → Ge lt rows d a) :
    Heap lt rows len := by
  refine ⟨inv.le, inv.full, inv.vacant, fun i hi hi0 => ?_⟩
  by_cases hpa : par i = a
  · have := h i hi hi0 hpa
    rw [hpa]; exact this
  · exact inv.order i hi hi0 hpa

/-- `smaller` picks the child that comes out first, the left among equals:
neither child comes out before it. -/
theorem smaller_spec (inst : fictionet_network.heap.Before T) (lt : T → T → Bool) (o : Order lt) (hp : PureB inst lt)
    (rows : Slice (Option T)) (len left : Usize) (hle : len.val ≤ rows.val.length)
    (full : ∀ i, i < len.val → (get rows.val i).isSome) (hl : left.val < len.val) :
    fictionet_network.heap.smaller inst rows len left ⦃ c => (c.val = left.val ∨ c.val = left.val + 1) ∧
      c.val < len.val ∧ ∀ d, d < len.val → (d = left.val ∨ d = left.val + 1) →
        Ge lt rows.val d c.val ⦄ := by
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

theorem pop_loop_unfold (inst : fictionet_network.heap.Before T) (rows : Slice (Option T)) (rest at' : Usize) :
    fictionet_network.heap.pop_loop inst rows rest at' = Std.bind (fictionet_network.heap.pop_loop.body inst rest rows at') (fun r =>
      match r with
      | cont x => fictionet_network.heap.pop_loop inst x.1 rest x.2
      | done x => ok x) := by
  unfold fictionet_network.heap.pop_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | x <;> rfl

theorem pop_loop_spec (inst : fictionet_network.heap.Before T) (lt : T → T → Bool) (o : Order lt) (hp : PureB inst lt)
    (rest : Usize) :
    ∀ (n : Nat) (rows : Slice (Option T)) (at' : Usize), rest.val - at'.val = n → at'.val ≤ rest.val →
      DownInv lt rows.val rest.val at'.val →
      fictionet_network.heap.pop_loop inst rows rest at' ⦃ r => Heap lt r.val rest.val ∧
        (contents r.val rest.val).Perm (contents rows.val rest.val) ∧ r.val.length = rows.val.length ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro rows at' hn hat inv
    have hla := inv.le
    rw [pop_loop_unfold]
    simp only [fictionet_network.heap.pop_loop.body]
    -- With no child in the heap, row `at'` is in place.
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
      step with smaller_spec inst lt o hp rows rest i2 hla inv.full (by omega) as ⟨child, hch, hchl, hchg⟩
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
        apply WP.spec_mono (ih (rest.val - child.val) (by have := par_lt child.val hc0; omega) r1 child rfl
          (by omega) inv')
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

theorem mem_contents (rows : List (Option T)) (len : Nat) (y : T) :
    y ∈ contents rows len ↔ ∃ i, i < len ∧ get rows i = some y := by
  unfold contents
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨u, hu, hu'⟩
    simp only [id] at hu'
    subst hu'
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hu
    rw [List.length_take] at hi
    refine ⟨i, by omega, ?_⟩
    rw [get_eq _ _ (by omega), ← he, List.getElem_take]
  · rintro ⟨i, hi, hg⟩
    have hil : i < rows.length := by
      by_contra h; rw [get_out _ _ (by omega)] at hg; cases hg
    rw [get_eq _ _ hil] at hg
    refine ⟨some y, List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, ?_⟩, rfl⟩
    rw [List.getElem_take]; exact hg

/-- No item of a heap comes out before its first. -/
theorem heap_root {lt : T → T → Bool} (o : Order lt) {rows : List (Option T)} {len : Nat}
    (h : Heap lt rows len) : ∀ i, i < len → Ge lt rows i 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      intro u v hu hv; rw [hu] at hv; cases hv; exact o.irrefl u
    · have hp := par_lt i h0
      intro u v hu hv
      obtain ⟨w, hw⟩ := some_of_full h.full (show par i < len by omega)
      exact o.ntrans u w v (h.order i hi h0 u w hu hw) (ih (par i) hp (by omega) w v hw hv)

/-- `pop` takes out an item no item of the heap comes out before. -/
theorem pop_spec (inst : fictionet_network.heap.Before T) (lt : T → T → Bool) (o : Order lt) (hp : PureB inst lt)
    (rows : Slice (Option T)) (len : Usize) (h : Heap lt rows.val len.val) :
    fictionet_network.heap.pop inst rows len ⦃ r =>
      (len.val = 0 → r.1 = none ∧ r.2 = rows) ∧
      (0 < len.val → ∃ x, r.1 = some x ∧ Heap lt r.2.val (len.val - 1) ∧
        (contents rows.val len.val).Perm (x :: contents r.2.val (len.val - 1)) ∧
        (∀ y ∈ contents rows.val len.val, lt y x = false) ∧
        r.2.val.length = rows.val.length) ⦄ := by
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
    have inv : DownInv lt (back none).val last.val 0 := by
      refine ⟨by rw [hs, List.length_set, hr1, length_sw]; omega, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [gs, iteF (by omega), g1]
        split
        · exact h.full 0 hpos
        · split
          · exact h.full _ (by omega)
          · exact h.full i (by omega)
      · intro i hi
        rw [gs]
        split
        · rfl
        · rw [g1, iteF (by omega), iteF (by omega)]
          exact h.vacant i (by omega)
      · intro i hi hi0 hpi
        have := par_lt i hi0
        rw [ge_iff, gs, gs, iteF (by omega), iteF (by omega), g1, g1, iteF (by omega),
          iteF (by omega), iteF (by omega), iteF (by omega)]
        exact h.order i (by omega) hi0
      · intro h0; omega
    apply WP.spec_bind (pop_loop_spec inst lt o hp last _ (back none) 0#usize rfl (by simp) inv)
    intro r ⟨h1, h2, h3⟩
    rw [spec_ok]
    refine ⟨fun hz => absurd hz (by omega), fun _ => ⟨x, rfl, by rw [show len.val - 1 = last.val by omega]; exact h1, ?_, ?_, ?_⟩⟩
    · show (contents rows.val len.val).Perm (x :: contents r.val (len.val - 1))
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
      have hc : contents (sw rows.val 0 last.val) len.val = contents (back none).val last.val ++ [x] := by
        unfold contents; rw [ht, List.filterMap_append]; simp
      rw [hc] at hperm
      refine hperm.symm.trans ?_
      refine (List.perm_append_singleton _ _).trans ?_
      exact List.Perm.cons x h2.symm
    · intro y hy
      obtain ⟨i, hi, hg⟩ := (mem_contents _ _ _).mp hy
      exact heap_root o h i hi y x hg hx
    · rw [h3, hs, List.length_set, hr1, length_sw]

#print axioms swap_spec
#print axioms earlier_spec
#print axioms place_spec
#print axioms push_spec
#print axioms smaller_spec
#print axioms pop_spec

end NetHeap
