module

public import FictionetCore
public import FictionetWire
public import WireProofs.Lemmas.Basic

@[expose] public section

/-! # Pure heap invariants and lemmas

Definitions and pure array/list lemmas for the binary min-heap used by
`network/src/heap.rs`: `Order`, `Heap`, `UpInv`, `DownInv`, `PopResult`,
and pure step lemmas (`up_step`, `up_done`, `down_step`, `down_done`,
`heap_root`). Translated function proofs live in `WireProofs.Effect.Heap.Ops`.
-/

open Aeneas Aeneas.Std Result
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
def PureB (inst : fictionet_wire.heap.Before T) (lt : T → T → Bool) : Prop :=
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

/-- No rows make a heap. -/
theorem heap_empty (lt : T → T → Bool) {rows : List (Option T)} (h : ∀ i, get rows i = none) :
    Heap lt rows 0 :=
  { le := Nat.zero_le _
    full := fun i hi => absurd hi (Nat.not_lt_zero i)
    vacant := fun i _ => h i
    order := fun i hi => absurd hi (Nat.not_lt_zero i) }

/-- The items of the heap. -/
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
    rw [List.swap_eq]; simp only [ha, hb, and_self, ↓reduceDIte]
    rw [sw, get_eq _ _ hb, get_eq _ _ ha]
  rw [this]
  exact List.swap_perm rows a b

theorem take_sw (rows : List (Option T)) (a b n : Nat) (ha : a < n) (hb : b < n) :
    (sw rows a b).take n = sw (rows.take n) a b := by
  have hta : get (rows.take n) a = get rows a := by simp [get, ha]
  have htb : get (rows.take n) b = get rows b := by simp [get, hb]
  simp only [sw, List.take_set, hta, htb]

theorem contents_sw (rows : List (Option T)) (a b n : Nat) (ha : a < n) (hb : b < n)
    (hn : n ≤ rows.length) : (contents (sw rows a b) n).Perm (contents rows n) := by
  unfold contents
  rw [take_sw rows a b n ha hb]
  apply List.Perm.filterMap
  apply sw_perm <;> simp <;> omega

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
  refine
    { le := by rw [length_sw]; exact hla
      full := ?_
      vacant := ?_
      order := ?_
      grand := ?_
      alt := by omega }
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
          exact inv.grand ha i hi hi0 hpa'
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
  refine
    { le := inv.le
      full := inv.full
      vacant := inv.vacant
      order := fun i hi hi0 => ?_ }
  by_cases hia : i = a
  · subst hia
    rcases h with h | h
    · omega
    · exact h
  · exact inv.order i hi hi0 hia

theorem contents_place (rows rows' : List (Option T)) (len : Nat) (item : T) (hle : len < rows.length)
    (hlen : rows'.length = rows.length)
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
      simp [h1, show i < len + 1 by omega, Nat.min_eq_left (Nat.le_of_lt hle),
        List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi, this]
    · by_cases h2 : i = len
      · subst h2
        rw [iteT rfl] at this
        have hi' : i < rows'.length := by omega
        simp only [List.getElem?_eq_getElem hi', Option.getD_some] at this
        simp [Nat.min_eq_left (Nat.le_of_lt hle), List.getElem?_eq_getElem hi', this]
      · simp [h1, show ¬ i < len + 1 by omega, Nat.min_eq_left (Nat.le_of_lt hle)]
        omega
  unfold contents
  rw [ht, List.filterMap_append]
  simp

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
  refine
    { le := by rw [length_sw]; exact hla
      full := ?_
      vacant := ?_
      order := ?_
      grand := ?_ }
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
  refine
    { le := inv.le
      full := inv.full
      vacant := inv.vacant
      order := fun i hi hi0 => ?_ }
  by_cases hpa : par i = a
  · have := h i hi hi0 hpa
    rw [hpa]; exact this
  · exact inv.order i hi hi0 hpa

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

/-- Outcome of popping from a non-empty heap. -/
structure Popped (lt : T → T → Bool) (rows : List (Option T)) (len : Nat)
    (out : Option T) (rows' : List (Option T)) (x : T) : Prop where
  val_eq : out = some x
  heap : Heap lt rows' (len - 1)
  perm : (contents rows len).Perm (x :: contents rows' (len - 1))
  least : ∀ y ∈ contents rows len, lt y x = false
  len_eq : rows'.length = rows.length

end NetHeap
