module

public import FictionetCore
public import Table
public import TimersSpec
public import TimersFacts

@[expose] public section

/-! # The timer table

Theorems about the Aeneas translation of `crates/base/core/src/timers.rs`, one per
translated function, each for every input, and `timers_refines`: for every
row count `N` and capacity `C` a `usize` holds, the translated
`TimerTable<N, C>` meets `TimersSpec.RequiredRowRefinement N C`, over every
`usize` row (rows past `N` included) and every `u64` time. A valid row
without a timer is refused as `Full` exactly when `C` timers are pending; a
row past `N` is always refused as `OutOfRange`; both leave the table as it
was.

The table is a binary heap of rows. Its state is read as three functions on
numbers: `rowAt s j` is the row in heap slot `j`, `slotOf s r` the slot of row `r`,
and `deadlineOf s r` row `r`'s deadline. `Indexed` says the slots `0..len` and the rows
with a timer are matched one to one, and `Heap` that each slot's row fires
after the row in the slot above it. The spec's table is met through
deadlines and the count: `Matches s t` says the spec table `t` has row `r`'s
timer exactly when `slotOf s r < len`, at deadline `deadlineOf s r`.
-/

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open TimersSpec

namespace TimersProofs

/-! ## Firing order and the heap, on numbers -/

/-- Under deadlines `d`, row `a`'s timer fires before row `b`'s: the
earlier deadline first, then the smaller row. -/
def FiresBefore (d : Nat → Nat) (a b : Nat) : Prop := d a < d b ∨ (d a = d b ∧ a < b)

instance (d : Nat → Nat) (a b : Nat) : Decidable (FiresBefore d a b) := by
  unfold FiresBefore; exact inferInstance

/-- The slot above slot `j`. -/
def parent (j : Nat) : Nat := (j - 1) / 2

theorem parent_lt {j : Nat} (h : 0 < j) : parent j < j := by unfold parent; omega

theorem firesBefore_trans {d : Nat → Nat} {a b c : Nat} (h1 : FiresBefore d a b) (h2 : FiresBefore d b c) : FiresBefore d a c := by
  unfold FiresBefore at *; omega

theorem firesBefore_asymm {d : Nat → Nat} {a b : Nat} (h : FiresBefore d a b) : ¬ FiresBefore d b a := by
  unfold FiresBefore at *; omega

theorem firesBefore_irrefl (d : Nat → Nat) (a : Nat) : ¬ FiresBefore d a a := by
  unfold FiresBefore; omega

theorem not_firesBefore_trans {d : Nat → Nat} {a b c : Nat} (h1 : ¬ FiresBefore d a b) (h2 : ¬ FiresBefore d b c) :
    ¬ FiresBefore d a c := by
  unfold FiresBefore at *; omega

/-- Slots `0..n` and the rows with a timer are matched one to one: slot `j`
holds row `h j`, whose slot `p (h j)` is `j`; a row without a timer has slot
`M`. -/
def Indexed (M n : Nat) (h p : Nat → Nat) : Prop :=
  n ≤ M ∧ (∀ j, j < n → h j < M ∧ p (h j) = j) ∧
    ∀ r, r < M → (p r < n ∧ h (p r) = r) ∨ p r = M

/-- Every slot below `n` but those in `bad` holds a row that does not fire
before the row in the slot above it. -/
def HeapBut (d h : Nat → Nat) (n : Nat) (bad : Nat → Prop) : Prop :=
  ∀ j, 0 < j → j < n → ¬ bad j → ¬ FiresBefore d (h j) (h (parent j))

/-- The rows in the slots below slot `i` do not fire before the row above
slot `i`. -/
def Bridge (d h : Nat → Nat) (n i : Nat) : Prop :=
  0 < i → ∀ c, 0 < c → c < n → parent c = i → ¬ FiresBefore d (h c) (h (parent i))

/-- Slots `0..n` are a heap in firing order. -/
def Heap (d h : Nat → Nat) (n : Nat) : Prop := HeapBut d h n (fun _ => False)

/-- A heap but for slot `i`, whose row may fire before the one above it. -/
def HeapUp (d h : Nat → Nat) (n i : Nat) : Prop := HeapBut d h n (· = i) ∧ Bridge d h n i

/-- A heap but for the slots below slot `i`, whose rows may fire before
it. -/
def HeapDown (d h : Nat → Nat) (n i : Nat) : Prop :=
  HeapBut d h n (fun j => parent j = i) ∧ Bridge d h n i

/-- `h` with slots `i` and `j` traded. -/
def swapSlots (h : Nat → Nat) (i j : Nat) : Nat → Nat :=
  fun k => if k = i then h j else if k = j then h i else h k

/-- `f` with `x` sent to `v`. -/
def update (f : Nat → Nat) (x v : Nat) : Nat → Nat := fun y => if y = x then v else f y

theorem indexed_inj {M n : Nat} {h p : Nat → Nat} (hp : Indexed M n h p) {j k : Nat} (hj : j < n)
    (hk : k < n) (he : h j = h k) : j = k := by
  have a := (hp.2.1 j hj).2
  have b := (hp.2.1 k hk).2
  rw [he] at a
  exact a.symm.trans b

theorem indexed_row {M n : Nat} {h p : Nat → Nat} (hp : Indexed M n h p) {r : Nat} (hr : r < M)
    (hin : p r < n) : h (p r) = r := by
  rcases hp.2.2 r hr with h1 | h1
  · exact h1.2
  · have := hp.1; omega

/-- A row without a timer means a vacant slot. -/
theorem indexed_len_lt {M n : Nat} {h p : Nat → Nat} (hp : Indexed M n h p) {r : Nat} (hr : r < M)
    (hout : ¬ p r < n) : n < M := by
  rcases Nat.lt_or_ge n M with hlt | hge
  · exact hlt
  · exfalso
    have hn : n = M := Nat.le_antisymm hp.1 hge
    let f : Fin M → Fin M := fun j => ⟨h j.val, (hp.2.1 j.val (hn ▸ j.isLt)).1⟩
    have hinj : Function.Injective f := by
      intro a b hab
      have : h a.val = h b.val := congrArg Fin.val hab
      exact Fin.ext (indexed_inj hp (hn ▸ a.isLt) (hn ▸ b.isLt) this)
    obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.mp hinj ⟨r, hr⟩
    have hjr : h j.val = r := congrArg Fin.val hj
    have := (hp.2.1 j.val (hn ▸ j.isLt)).2
    rw [hjr] at this
    exact hout (this ▸ hn ▸ j.isLt)

theorem indexed_swap {M n : Nat} {h p : Nat → Nat} (hp : Indexed M n h p) {i j : Nat} (hi : i < n)
    (hj : j < n) :
    Indexed M n (swapSlots h i j) (fun x => if x = h i then j else if x = h j then i else p x) := by
  refine ⟨hp.1, fun k hk => ?_, fun x hx => ?_⟩
  · have hki := hp.2.1 k hk
    unfold swapSlots
    by_cases h1 : k = i
    · subst h1
      have := (hp.2.1 j hj).1
      by_cases h2 : h j = h k
      · have := indexed_inj hp hj hk h2; subst this; simp [hki.1]
      · simp [h2, this]
    · by_cases h2 : k = j
      · subst h2; simp [h1, (hp.2.1 i hi).1]
      · have h3 : h k ≠ h i := fun e => h1 (indexed_inj hp hk hi e)
        have h4 : h k ≠ h j := fun e => h2 (indexed_inj hp hk hj e)
        simp [h1, h2, h3, h4, hki]
  · unfold swapSlots
    by_cases h1 : x = h i
    · subst h1
      left
      by_cases h2 : j = i
      · subst h2; simp [hj]
      · simp [hj, h2]
    · by_cases h2 : x = h j
      · subst h2
        left
        have hne : i ≠ j := fun e => h1 (by rw [e])
        simp [h1, hi]
      · simp only [h1, h2, ↓reduceIte]
        rcases hp.2.2 x hx with h3 | h3
        · left
          have hni : p x ≠ i := fun e => h1 (by rw [← e, h3.2])
          have hnj : p x ≠ j := fun e => h2 (by rw [← e, h3.2])
          simp [hni, hnj, h3]
        · right; exact h3

theorem holds_swap {M n : Nat} {h p : Nat → Nat} (hp : Indexed M n h p) {i j : Nat} (hi : i < n)
    (hj : j < n) (x : Nat) :
    (if x = h i then j else if x = h j then i else p x) < n ↔ p x < n := by
  by_cases h1 : x = h i
  · subst h1; simp [hj, (hp.2.1 i hi).2, hi]
  · by_cases h2 : x = h j
    · subst h2; simp [h1, hi, (hp.2.1 j hj).2, hj]
    · simp [h1, h2]

theorem heapUp_step {d h : Nat → Nat} {n i : Nat} (hu : HeapUp d h n i) (hi0 : 0 < i)
    (hfb : FiresBefore d (h i) (h (parent i))) : HeapUp d (swapSlots h i (parent i)) n (parent i) := by
  have hq : parent i < i := parent_lt hi0
  have hqi : parent i ≠ i := Nat.ne_of_lt hq
  refine ⟨fun j hj0 hjn hjq => ?_, fun hq0 c hc0 hcn hcq => ?_⟩
  · unfold swapSlots
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, hqi]
      exact firesBefore_asymm hfb
    · simp only [hji, hjq, ↓reduceIte]
      by_cases hup : parent j = i
      · simp only [hup, ↓reduceIte]
        exact hu.2 hi0 j hj0 hjn hup
      · by_cases hupq : parent j = parent i
        · simp only [hupq, hqi, ↓reduceIte]
          intro hf
          exact hu.1 j hj0 hjn hji (hupq ▸ firesBefore_trans hf hfb)
        · simp only [hup, hupq, ↓reduceIte]
          exact hu.1 j hj0 hjn hji
  · have hcq' : parent i < c := hcq ▸ parent_lt hc0
    have huq : parent (parent i) < parent i := parent_lt hq0
    unfold swapSlots
    have hne1 : parent (parent i) ≠ i := by omega
    have hne2 : parent (parent i) ≠ parent i := Nat.ne_of_lt huq
    have hcne : c ≠ parent i := Nat.ne_of_gt hcq'
    simp only [hne1, hne2, hcne, ↓reduceIte]
    have hokq : ¬ FiresBefore d (h (parent i)) (h (parent (parent i))) :=
      hu.1 (parent i) hq0 (by omega) hqi
    by_cases hci : c = i
    · simp only [hci, ↓reduceIte]; exact hokq
    · simp only [hci, ↓reduceIte]
      exact not_firesBefore_trans (hcq ▸ hu.1 c hc0 hcn hci) hokq

theorem heapUp_done {d h : Nat → Nat} {n i : Nat} (hu : HeapUp d h n i)
    (hstop : i = 0 ∨ ¬ FiresBefore d (h i) (h (parent i))) : Heap d h n := by
  intro j hj0 hjn _
  by_cases hji : j = i
  · subst hji
    rcases hstop with h0 | h0
    · omega
    · exact h0
  · exact hu.1 j hj0 hjn hji

theorem heapDown_step {d h : Nat → Nat} {n i c : Nat} (hd : HeapDown d h n i) (hc0 : 0 < c)
    (hcn : c < n) (hci : parent c = i) (hmin : ∀ s, 0 < s → s < n → parent s = i → ¬ FiresBefore d (h s) (h c))
    (hfb : FiresBefore d (h c) (h i)) : HeapDown d (swapSlots h c i) n c := by
  have hic : i < c := hci ▸ parent_lt hc0
  refine ⟨fun j hj0 hjn hjc => ?_, fun _ g hg0 hgn hgc => ?_⟩
  · unfold swapSlots
    by_cases hjc' : j = c
    · subst hjc'
      simp only [↓reduceIte, hci, Nat.ne_of_lt hic]
      exact firesBefore_asymm hfb
    · by_cases hji : j = i
      · subst hji
        have hu := parent_lt hj0
        have h1 : parent j ≠ c := by omega
        have h2 : parent j ≠ j := Nat.ne_of_lt hu
        simp only [hjc', ↓reduceIte, h1, h2]
        exact hd.2 hj0 c hc0 hcn hci
      · simp only [hjc', hji, ↓reduceIte, hjc]
        by_cases hup : parent j = i
        · simp only [hup, ↓reduceIte]
          exact hmin j hj0 hjn hup
        · simp only [hup, ↓reduceIte]
          exact hd.1 j hj0 hjn hup
  · have hcg : c < g := hgc ▸ parent_lt hg0
    have h1 : g ≠ c := Nat.ne_of_gt hcg
    have h2 : g ≠ i := by omega
    unfold swapSlots
    simp only [h1, h2, ↓reduceIte, hci, Nat.ne_of_lt hic]
    have : parent g ≠ i := by omega
    exact hgc ▸ hd.1 g hg0 hgn this

theorem heapDown_leaf {d h : Nat → Nat} {n i : Nat} (hd : HeapDown d h n i) (hleaf : n ≤ 2 * i + 1) :
    Heap d h n := by
  intro j hj0 hjn _
  by_cases hup : parent j = i
  · unfold parent at hup; omega
  · exact hd.1 j hj0 hjn hup

theorem heapDown_done {d h : Nat → Nat} {n i c : Nat} (hd : HeapDown d h n i)
    (hmin : ∀ s, 0 < s → s < n → parent s = i → ¬ FiresBefore d (h s) (h c)) (hstop : ¬ FiresBefore d (h c) (h i)) :
    Heap d h n := by
  intro j hj0 hjn _
  by_cases hup : parent j = i
  · rw [hup]; exact not_firesBefore_trans (hmin j hj0 hjn hup) hstop
  · exact hd.1 j hj0 hjn hup

/-- No row fires before the row in slot 0. -/
theorem heap_root {d h : Nat → Nat} {n : Nat} (hh : Heap d h n) :
    ∀ j, j < n → ¬ FiresBefore d (h j) (h 0) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; exact firesBefore_irrefl d _
    · exact not_firesBefore_trans (hh j h0 hj (fun x => x)) (ih (parent j) (parent_lt h0) (Nat.lt_trans (parent_lt h0) hj))

theorem heap_mono {d h : Nat → Nat} {n m : Nat} (hh : Heap d h n) (hm : m ≤ n) : Heap d h m :=
  fun j hj0 hjm hb => hh j hj0 (Nat.lt_of_lt_of_le hjm hm) hb

/-- After moving row `h a` to an earlier deadline `v`, slot `a` may fire
before the slot above it. -/
theorem heapUp_of_earlier {M n : Nat} {d h p : Nat → Nat} (hp : Indexed M n h p) (hh : Heap d h n)
    {a v : Nat} (ha : a < n) (hv : v < d (h a)) : HeapUp (update d (h a) v) h n a := by
  have hrow : ∀ j, j < n → j ≠ a → h j ≠ h a := fun j hj hne e => hne (indexed_inj hp hj ha e)
  refine ⟨fun j hj0 hjn hja => ?_, fun ha0 c hc0 hcn hca => ?_⟩
  · have hj := hrow j hjn hja
    have hold := hh j hj0 hjn (fun x => x)
    unfold update FiresBefore at *
    by_cases hup : parent j = a
    · rw [hup] at hold ⊢; simp only [hj, ↓reduceIte]; omega
    · have := hrow (parent j) (Nat.lt_trans (parent_lt hj0) hjn) hup
      simp only [hj, this, ↓reduceIte]; exact hold
  · have hca' : a < c := hca ▸ parent_lt hc0
    have h1 := hrow c hcn (Nat.ne_of_gt hca')
    have h2 := hrow (parent a) (Nat.lt_trans (parent_lt ha0) ha) (Nat.ne_of_lt (parent_lt ha0))
    have hok := not_firesBefore_trans (hca ▸ hh c hc0 hcn (fun x => x)) (hh a ha0 ha (fun x => x))
    unfold update
    unfold FiresBefore at hok ⊢
    simp only [h1, h2, ↓reduceIte]
    exact hok

/-- After moving row `h a` to a deadline `v` no earlier, the slots below
slot `a` may fire before it. -/
theorem heapDown_of_later {M n : Nat} {d h p : Nat → Nat} (hp : Indexed M n h p) (hh : Heap d h n)
    {a v : Nat} (ha : a < n) (hv : d (h a) ≤ v) : HeapDown (update d (h a) v) h n a := by
  have hrow : ∀ j, j < n → j ≠ a → h j ≠ h a := fun j hj hne e => hne (indexed_inj hp hj ha e)
  refine ⟨fun j hj0 hjn hja => ?_, fun ha0 c hc0 hcn hca => ?_⟩
  · have hold := hh j hj0 hjn (fun x => x)
    have hu := hrow (parent j) (Nat.lt_trans (parent_lt hj0) hjn) hja
    unfold update FiresBefore at *
    by_cases hj : j = a
    · subst hj; simp only [↓reduceIte, hu]; omega
    · have := hrow j hjn hj
      simp only [this, hu, ↓reduceIte]; exact hold
  · have hca' : a < c := hca ▸ parent_lt hc0
    have h1 := hrow c hcn (Nat.ne_of_gt hca')
    have h2 := hrow (parent a) (Nat.lt_trans (parent_lt ha0) ha) (Nat.ne_of_lt (parent_lt ha0))
    have hok := not_firesBefore_trans (hca ▸ hh c hc0 hcn (fun x => x)) (hh a ha0 ha (fun x => x))
    unfold update
    unfold FiresBefore at hok ⊢
    simp only [h1, h2, ↓reduceIte]
    exact hok

/-- A new row `r` in slot `n`, at deadline `v`. -/
theorem heapUp_of_append {M n : Nat} {d h p : Nat → Nat} (hp : Indexed M n h p) (hh : Heap d h n)
    {r v : Nat} (hr : r < M) (hout : ¬ p r < n) :
    Indexed M (n + 1) (update h n r) (update p r n) ∧ HeapUp (update d r v) (update h n r) (n + 1) n := by
  have hlt := indexed_len_lt hp hr hout
  have hrow : ∀ j, j < n → h j ≠ r := fun j hj e => hout (by rw [← e, (hp.2.1 j hj).2]; exact hj)
  refine ⟨⟨hlt, fun j hj => ?_, fun x hx => ?_⟩, fun j hj0 hjn hjn' => ?_, fun _ c hc0 hcn hcu => ?_⟩
  · unfold update
    by_cases hjn : j = n
    · subst hjn; simp [hr]
    · have hj' : j < n := by omega
      simp [hjn, hrow j hj', (hp.2.1 j hj').1, (hp.2.1 j hj').2]
  · unfold update
    by_cases hxr : x = r
    · subst hxr; simp
    · simp only [hxr, ↓reduceIte]
      rcases hp.2.2 x hx with h1 | h1
      · left; refine ⟨by omega, ?_⟩; simp [Nat.ne_of_lt h1.1, h1.2]
      · right; exact h1
  · have hj' : j < n := by omega
    have hu : parent j < n := Nat.lt_trans (parent_lt hj0) hj'
    have hold := hh j hj0 hj' (fun x => x)
    have h1 := hrow j hj'
    have h2 := hrow (parent j) hu
    unfold update
    simp only [hjn', Nat.ne_of_lt hu, ↓reduceIte]
    unfold FiresBefore at hold ⊢
    simp only [h1, h2, ↓reduceIte]
    exact hold
  · unfold parent at hcu; omega

/-- Removing the row in slot `a < n` when it is the last slot. -/
theorem heap_of_remove_last {M n : Nat} {d h p : Nat → Nat} (hp : Indexed M n h p) (hh : Heap d h n)
    {a : Nat} (ha : a + 1 = n) :
    Indexed M a h (update p (h a) M) ∧ Heap d h a := by
  refine ⟨⟨by have := hp.1; omega, fun j hj => ?_, fun x hx => ?_⟩, heap_mono hh (by omega)⟩
  · have hne : h j ≠ h a := fun e => by have := indexed_inj hp (by omega) (by omega) e; omega
    unfold update
    simp [hne, (hp.2.1 j (by omega)).1, (hp.2.1 j (by omega)).2]
  · unfold update
    by_cases hxr : x = h a
    · simp [hxr]
    · simp only [hxr, ↓reduceIte]
      rcases hp.2.2 x hx with h1 | h1
      · left
        have : p x ≠ a := fun e => hxr (by rw [← e, h1.2])
        exact ⟨by omega, h1.2⟩
      · right; exact h1

/-- Removing the row `h a` from slot `a`, below the last slot `l`: the last
slot's row `h l` takes slot `a`. -/
theorem heapUp_or_heapDown_of_remove {M n : Nat} {d h p : Nat → Nat} (hp : Indexed M n h p) (hh : Heap d h n)
    {a l : Nat} (hal : a < l) (hl : l + 1 = n) :
    Indexed M l (update h a (h l)) (update (update p (h a) M) (h l) a) ∧
      (FiresBefore d (h l) (h a) → HeapUp d (update h a (h l)) l a) ∧
      (¬ FiresBefore d (h l) (h a) → HeapDown d (update h a (h l)) l a) := by
  have hn : ∀ j, j < n → h j < M ∧ p (h j) = j := hp.2.1
  have hla : h l ≠ h a := fun e => by have := indexed_inj hp (by omega) (by omega) e; omega
  have hrow : ∀ j, j < l → j ≠ a → h j ≠ h a ∧ h j ≠ h l := fun j hj hja =>
    ⟨fun e => hja (indexed_inj hp (by omega) (by omega) e),
     fun e => by have := indexed_inj hp (by omega) (by omega) e; omega⟩
  refine ⟨⟨by have := hp.1; omega, fun j hj => ?_, fun x hx => ?_⟩, fun hfb => ⟨?_, ?_⟩,
    fun hfb => ⟨?_, ?_⟩⟩
  · unfold update
    by_cases hja : j = a
    · subst hja; simp [(hn l (by omega)).1]
    · have := hrow j hj hja
      simp [hja, this.1, this.2, (hn j (by omega)).1, (hn j (by omega)).2]
  · unfold update
    by_cases h1 : x = h l
    · subst h1; simp [hal]
    · by_cases h2 : x = h a
      · simp [h2, Ne.symm hla]
      · simp only [h1, h2, ↓reduceIte]
        rcases hp.2.2 x hx with h3 | h3
        · left
          have hxa : p x ≠ a := fun e => h2 (by rw [← e, h3.2])
          have hxl : p x ≠ l := fun e => h1 (by rw [← e, h3.2])
          exact ⟨by omega, by simp [hxa, h3.2]⟩
        · right; exact h3
  · intro j hj0 hjn hja
    have hold := hh j hj0 (by omega) (fun x => x)
    unfold update
    by_cases hup : parent j = a
    · simp only [hja, hup, ↓reduceIte]
      rw [hup] at hold
      intro hf; exact hold (firesBefore_trans hf hfb)
    · simp only [hja, hup, ↓reduceIte]; exact hold
  · intro ha0 c hc0 hcl hca
    have hac : a < c := hca ▸ parent_lt hc0
    have hua : parent a ≠ a := Nat.ne_of_lt (parent_lt ha0)
    unfold update
    simp only [Nat.ne_of_gt hac, hua, ↓reduceIte]
    exact not_firesBefore_trans (hca ▸ hh c hc0 (by omega) (fun x => x)) (hh a ha0 (by omega) (fun x => x))
  · intro j hj0 hjn hja
    have hold := hh j hj0 (by omega) (fun x => x)
    unfold update
    by_cases hj : j = a
    · subst hj
      have hua : parent j ≠ j := Nat.ne_of_lt (parent_lt hj0)
      simp only [↓reduceIte, hua]
      exact not_firesBefore_trans hfb hold
    · simp only [hj, hja, ↓reduceIte]; exact hold
  · intro ha0 c hc0 hcl hca
    have hac : a < c := hca ▸ parent_lt hc0
    have hua : parent a ≠ a := Nat.ne_of_lt (parent_lt ha0)
    unfold update
    simp only [Nat.ne_of_gt hac, hua, ↓reduceIte]
    exact not_firesBefore_trans (hca ▸ hh c hc0 (by omega) (fun x => x)) (hh a ha0 (by omega) (fun x => x))


/-! ## The translated state, read as numbers -/

variable {N C : Usize}

/-- The row in heap slot `j`. -/
def rowAt (s : timers.TimerTable N C) (j : Nat) : Nat := (s.heap.val.getD j 0#usize).val

/-- The heap slot of row `r`. -/
def slotOf (s : timers.TimerTable N C) (r : Nat) : Nat := (s.slot_of.val.getD r 0#usize).val

/-- The deadline of row `r`, in ticks. -/
def deadlineOf (s : timers.TimerTable N C) (r : Nat) : Nat :=
  UScalar.val (ty := .U64) (s.deadlines.val.getD r (0#u64 : Std.U64))

/-- The table's invariant: slots and rows matched, and a heap. -/
def HeapInv (s : timers.TimerTable N C) : Prop :=
  Indexed N.val s.len.val (rowAt s) (slotOf s) ∧ Heap (deadlineOf s) (rowAt s) s.len.val

namespace TimersInternal

theorem getD_eq {α : Type} (a : Array α N) (i : Nat) (h : i < N.val) (z : α) :
    a.val.getD i z = a.val[i]'(by rw [a.property]; exact h) := by
  have hl : i < a.val.length := by rw [a.property]; exact h
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]

theorem index_ok {α : Type} (a : Array α N) (i : Usize) (h : i.val < N.val) (z : α) :
    Array.index_usize a i = ok (a.val.getD i.val z) := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  simp [Array.index_usize, List.getElem?_eq_getElem hl]

theorem index_mut_ok {α : Type} (a : Array α N) (i : Usize) (h : i.val < N.val) (z : α) :
    Array.index_mut_usize a i = ok (a.val.getD i.val z, a.set i) := by
  simp [Array.index_mut_usize, index_ok a i h z]

theorem update_ok {α : Type} (a : Array α N) (i : Usize) (x : α) (h : i.val < N.val) :
    Array.update a i x = ok (a.set i x) := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  simp [Array.update, List.getElem?_eq_getElem hl]; rfl

theorem getD_set {α : Type} (a : Array α N) (i : Usize) (x : α) (h : i.val < N.val)
    (j : Nat) (z : α) :
    (a.set i x).val.getD j z = if j = i.val then x else a.val.getD j z := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  rw [Array.set_val_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hj : j = i.val
  · subst hj; simp [h]
  · simp [hj, Ne.symm hj]

theorem time_val_set (a : Array Time N) (i : Usize) (x : Time) (h : i.val < N.val)
    (j : Nat) :
    UScalar.val (ty := .U64) ((a.set i x).val.getD j (0#u64 : Std.U64)) =
      if j = i.val then UScalar.val (ty := .U64) x
      else UScalar.val (ty := .U64) (a.val.getD j (0#u64 : Std.U64)) := by
  rw [getD_set a i x h]; split <;> rfl

theorem usize_val_set (a : Array Usize N) (i : Usize) (x : Usize) (h : i.val < N.val)
    (j : Nat) :
    ((a.set i x).val.getD j 0#usize).val =
      if j = i.val then x.val else (a.val.getD j 0#usize).val := by
  rw [getD_set a i x h]; split <;> rfl

theorem time_lt (a b : Time) :
    a < b ↔ UScalar.val (ty := .U64) a < UScalar.val (ty := .U64) b := by
  show (a : Std.U64) < b ↔ _; simp

theorem time_bne (a b : Time) :
    (a != b) = true ↔ UScalar.val (ty := .U64) a ≠ UScalar.val (ty := .U64) b := by
  show ((a : Std.U64) != b) = true ↔ _; simp

theorem one_val : (1#usize).val = 1 := rfl

theorem two_val : (2#usize).val = 2 := rfl

theorem zero_val : (0#usize).val = 0 := rfl

end TimersInternal


end TimersProofs
