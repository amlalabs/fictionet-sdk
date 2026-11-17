import FictionetCore
import Table
import TimersSpec
import TimersFacts

/-! # The timer table

Theorems about the Aeneas translation of `core/src/timers.rs`, one per
translated function, each for every input, and `timers_refines`: the
translated table meets `TimersSpec.RequiredRowKeysRefinementAtEveryCapacity`.
This is the restricted in-range row contract; the complete public row API
is specified separately by `TimersSpec.RequiredRowRefinement`.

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

variable {N : Usize}

/-- The row in heap slot `j`. -/
def rowAt (s : timers.TimerTable N) (j : Nat) : Nat := (s.heap.val.getD j 0#usize).val

/-- The heap slot of row `r`. -/
def slotOf (s : timers.TimerTable N) (r : Nat) : Nat := (s.slot_of.val.getD r 0#usize).val

/-- The deadline of row `r`, in ticks. -/
def deadlineOf (s : timers.TimerTable N) (r : Nat) : Nat :=
  UScalar.val (ty := .U64) (s.deadlines.val.getD r (0#u64 : Std.U64))

/-- The table's invariant: slots and rows matched, and a heap. -/
def HeapInv (s : timers.TimerTable N) : Prop :=
  Indexed N.val s.len.val (rowAt s) (slotOf s) ∧ Heap (deadlineOf s) (rowAt s) s.len.val

private theorem getD_eq {α : Type} (a : Array α N) (i : Nat) (h : i < N.val) (z : α) :
    a.val.getD i z = a.val[i]'(by rw [a.property]; exact h) := by
  have hl : i < a.val.length := by rw [a.property]; exact h
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]

private theorem index_ok {α : Type} (a : Array α N) (i : Usize) (h : i.val < N.val) (z : α) :
    Array.index_usize a i = ok (a.val.getD i.val z) := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  simp [Array.index_usize, List.getElem?_eq_getElem hl]

private theorem index_mut_ok {α : Type} (a : Array α N) (i : Usize) (h : i.val < N.val) (z : α) :
    Array.index_mut_usize a i = ok (a.val.getD i.val z, a.set i) := by
  simp [Array.index_mut_usize, index_ok a i h z]

private theorem update_ok {α : Type} (a : Array α N) (i : Usize) (x : α) (h : i.val < N.val) :
    Array.update a i x = ok (a.set i x) := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  simp [Array.update, List.getElem?_eq_getElem hl]; rfl

private theorem getD_set {α : Type} (a : Array α N) (i : Usize) (x : α) (h : i.val < N.val)
    (j : Nat) (z : α) :
    (a.set i x).val.getD j z = if j = i.val then x else a.val.getD j z := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  rw [Array.set_val_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hj : j = i.val
  · subst hj; simp [h]
  · simp [hj, Ne.symm hj]

private theorem time_val_set (a : Array Time N) (i : Usize) (x : Time) (h : i.val < N.val)
    (j : Nat) :
    UScalar.val (ty := .U64) ((a.set i x).val.getD j (0#u64 : Std.U64)) =
      if j = i.val then UScalar.val (ty := .U64) x
      else UScalar.val (ty := .U64) (a.val.getD j (0#u64 : Std.U64)) := by
  rw [getD_set a i x h]; split <;> rfl

private theorem usize_val_set (a : Array Usize N) (i : Usize) (x : Usize) (h : i.val < N.val)
    (j : Nat) :
    ((a.set i x).val.getD j 0#usize).val =
      if j = i.val then x.val else (a.val.getD j 0#usize).val := by
  rw [getD_set a i x h]; split <;> rfl

private theorem time_lt (a b : Time) :
    a < b ↔ UScalar.val (ty := .U64) a < UScalar.val (ty := .U64) b := by
  show (a : Std.U64) < b ↔ _; simp

private theorem time_bne (a b : Time) :
    (a != b) = true ↔ UScalar.val (ty := .U64) a ≠ UScalar.val (ty := .U64) b := by
  show ((a : Std.U64) != b) = true ↔ _; simp

private theorem one_val : (1#usize).val = 1 := rfl

private theorem two_val : (2#usize).val = 2 := rfl

private theorem zero_val : (0#usize).val = 0 := rfl

/-! ## One theorem per translated function -/

theorem new_spec (N : Usize) :
    ∃ s, timers.TimerTable.new N = ok s ∧ s.len.val = 0 ∧ ∀ r, r < N.val → slotOf s r = N.val := by
  refine ⟨_, rfl, rfl, fun r hr => ?_⟩
  unfold slotOf
  rw [getD_eq _ r hr]
  simp [Array.repeat]

theorem default_spec (N : Usize) :
    ∃ s, timers.TimerTable.Insts.CoreDefaultDefault.default N = ok s ∧ s.len.val = 0 ∧
      ∀ r, r < N.val → slotOf s r = N.val :=
  new_spec N

theorem len_spec (s : timers.TimerTable N) : timers.TimerTable.impl.len s = ok s.len := rfl

theorem is_empty_spec (s : timers.TimerTable N) :
    timers.TimerTable.is_empty s = ok (decide (s.len.val = 0)) := by
  unfold timers.TimerTable.is_empty
  by_cases h : s.len.val = 0
  · have : s.len = 0#usize := by scalar_tac
    simp [this]
  · have : s.len ≠ 0#usize := fun e => h (by rw [e]; rfl)
    simp [this, h]

theorem fires_before_spec (s : timers.TimerTable N) (a b : Usize) (ha : a.val < N.val)
    (hb : b.val < N.val) :
    timers.TimerTable.fires_before s a b = ok (decide (FiresBefore (deadlineOf s) a.val b.val)) := by
  unfold timers.TimerTable.fires_before
  rw [index_ok s.deadlines a ha (0#u64 : Std.U64), index_ok s.deadlines b hb (0#u64 : Std.U64)]
  simp only [bind_ok]
  unfold FiresBefore deadlineOf
  split
  · rename_i hne
    rw [time_bne] at hne
    simp only [time_lt]
    congr 1
    apply decide_eq_decide.mpr
    omega
  · rename_i heq
    have heq' : UScalar.val (ty := .U64) (s.deadlines.val.getD a.val (0#u64 : Std.U64)) =
        UScalar.val (ty := .U64) (s.deadlines.val.getD b.val (0#u64 : Std.U64)) := by
      by_contra hc; exact heq ((time_bne _ _).mpr hc)
    congr 1
    apply decide_eq_decide.mpr
    simp only [UScalar.lt_equiv]
    omega

/-- `fires_before_spec` on the rows of two heap slots. -/
theorem fires_before_slots_spec (s : timers.TimerTable N) (i j : Usize) (hi : rowAt s i.val < N.val)
    (hj : rowAt s j.val < N.val) :
    timers.TimerTable.fires_before s (s.heap.val.getD i.val 0#usize)
        (s.heap.val.getD j.val 0#usize) = ok (decide (FiresBefore (deadlineOf s) (rowAt s i.val) (rowAt s j.val))) :=
  fires_before_spec s _ _ hi hj

theorem holds_spec (s : timers.TimerTable N) (row : Usize) :
    timers.TimerTable.holds s row = ok (decide (row.val < N.val ∧ slotOf s row.val < s.len.val)) := by
  unfold timers.TimerTable.holds
  by_cases h : row.val < N.val
  · have h' : row < N := by scalar_tac
    simp only [h', ↓reduceIte, index_ok s.slot_of row h 0#usize, bind_ok]
    unfold slotOf
    simp [h, UScalar.lt_equiv]
  · have h' : ¬ row < N := by scalar_tac
    simp [h', h]

theorem swap_spec (s : timers.TimerTable N) (hp : Indexed N.val s.len.val (rowAt s) (slotOf s)) (i j : Usize)
    (hi : i.val < s.len.val) (hj : j.val < s.len.val) :
    ∃ s', timers.TimerTable.swap s i j = ok s' ∧ rowAt s' = swapSlots (rowAt s) i.val j.val ∧
      slotOf s' = (fun x => if x = rowAt s i.val then j.val else if x = rowAt s j.val then i.val else slotOf s x) ∧
      s'.deadlines = s.deadlines ∧ s'.len = s.len := by
  have hiN : i.val < N.val := Nat.lt_of_lt_of_le hi hp.1
  have hjN : j.val < N.val := Nat.lt_of_lt_of_le hj hp.1
  have haN := (hp.2.1 i.val hi).1
  have hbN := (hp.2.1 j.val hj).1
  unfold timers.TimerTable.swap
  rw [index_ok s.heap i hiN 0#usize, index_ok s.heap j hjN 0#usize]
  simp only [bind_ok]
  rw [update_ok _ i _ hiN, bind_ok, update_ok _ j _ hjN, bind_ok,
    update_ok _ _ _ (show (s.heap.val.getD j.val 0#usize).val < N.val from hbN), bind_ok,
    update_ok _ _ _ (show (s.heap.val.getD i.val 0#usize).val < N.val from haN), bind_ok]
  refine ⟨_, rfl, ?_, ?_, rfl, rfl⟩
  · funext k
    unfold rowAt swapSlots
    rw [usize_val_set _ _ _ hjN, usize_val_set _ _ _ hiN]
    split_ifs <;> first | rfl | rw [show i.val = j.val by omega]
  · funext x
    unfold slotOf rowAt
    rw [usize_val_set _ _ _ haN, usize_val_set _ _ _ hbN]

/-- The loop of `sift_up`: the row in slot `c` moves up to where it fires
after the row above it. -/
theorem sift_up_loop_spec :
    ∀ (k : Nat) (s : timers.TimerTable N) (c : Usize), c.val = k →
      Indexed N.val s.len.val (rowAt s) (slotOf s) → HeapUp (deadlineOf s) (rowAt s) s.len.val c.val →
      c.val < s.len.val →
      ∃ s', timers.TimerTable.sift_up_loop s c = ok s' ∧ HeapInv s' ∧
        s'.deadlines = s.deadlines ∧ s'.len = s.len ∧
        ∀ x, (slotOf s' x < s.len.val ↔ slotOf s x < s.len.val) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s c hck hp hu hc
    have hcN : c.val < N.val := Nat.lt_of_lt_of_le hc hp.1
    unfold timers.TimerTable.sift_up_loop
    rw [loop]
    by_cases h0 : c.val = 0
    · have hng : ¬ c > 0#usize := by scalar_tac
      simp only [timers.TimerTable.sift_up_loop.body, hng, ↓reduceIte, bind_ok]
      exact ⟨s, rfl, ⟨hp, heapUp_done hu (.inl h0)⟩, rfl, rfl, fun _ => Iff.rfl⟩
    · have hgt : c > 0#usize := by scalar_tac
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.sub_spec (x := c) (y := 1#usize) (by scalar_tac))
      obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec i (y := 2#usize) (by simp))
      have hqup : q.val = parent c.val := by
        rw [hqv, hiv.1, one_val, two_val]; rfl
      have hqc : q.val < c.val := hqup ▸ parent_lt (Nat.pos_of_ne_zero h0)
      have hqN : q.val < N.val := by omega
      have hrc := (hp.2.1 c.val hc).1
      have hrq := (hp.2.1 q.val (by omega)).1
      have hfb := fires_before_slots_spec s c
        q hrc hrq
      by_cases hf : FiresBefore (deadlineOf s) (rowAt s c.val) (rowAt s q.val)
      · obtain ⟨s1, hs1, hh1, hp1, hd1, hl1⟩ := swap_spec s hp c q hc (by omega)
        have hbody : timers.TimerTable.sift_up_loop.body s c = ok (.cont (s1, q)) := by
          simp only [timers.TimerTable.sift_up_loop.body, hgt, ↓reduceIte, hi, hq, bind_ok,
            index_ok s.heap c hcN 0#usize, index_ok s.heap q hqN 0#usize, hfb, hs1]
          simp [hf]
        simp only [hbody, bind_ok]
        have hD : deadlineOf s1 = deadlineOf s := by unfold deadlineOf; rw [hd1]
        have hpos1 : Indexed N.val s1.len.val (rowAt s1) (slotOf s1) := by
          rw [hh1, hp1, hl1]; exact indexed_swap hp hc (by omega)
        have hu1 : HeapUp (deadlineOf s1) (rowAt s1) s1.len.val q.val := by
          rw [hh1, hD, hl1, hqup]
          exact heapUp_step hu (Nat.pos_of_ne_zero h0) (hqup ▸ hf)
        obtain ⟨s', hs', hg', hd', hl', hpres⟩ :=
          ih q.val (by omega) s1 q rfl hpos1 hu1 (by rw [hl1]; omega)
        unfold timers.TimerTable.sift_up_loop at hs'
        refine ⟨s', hs', hg', hd'.trans hd1, hl'.trans hl1, fun x => ?_⟩
        rw [← hl1, hpres x, hl1, hp1]
        exact holds_swap hp hc (by omega) x
      · have hbody : timers.TimerTable.sift_up_loop.body s c = ok (.done s) := by
          simp only [timers.TimerTable.sift_up_loop.body, hgt, ↓reduceIte, hi, hq, bind_ok,
            index_ok s.heap c hcN 0#usize, index_ok s.heap q hqN 0#usize, hfb]
          simp [hf]
        simp only [hbody, bind_ok]
        exact ⟨s, rfl, ⟨hp, heapUp_done hu (.inr (hqup ▸ hf))⟩, rfl, rfl, fun _ => Iff.rfl⟩

theorem sift_up_spec (s : timers.TimerTable N) (c : Usize) (hp : Indexed N.val s.len.val (rowAt s) (slotOf s))
    (hu : HeapUp (deadlineOf s) (rowAt s) s.len.val c.val) (hc : c.val < s.len.val) :
    ∃ s', timers.TimerTable.sift_up s c = ok s' ∧ HeapInv s' ∧
      s'.deadlines = s.deadlines ∧ s'.len = s.len ∧
      ∀ x, (slotOf s' x < s.len.val ↔ slotOf s x < s.len.val) :=
  sift_up_loop_spec c.val s c rfl hp hu hc

/-- The loop of `sift_down`: the row in slot `c` moves down, trading places
with the child that fires first, while that child fires before it. -/
theorem sift_down_loop_spec :
    ∀ (k : Nat) (s : timers.TimerTable N) (c : Usize), s.len.val - c.val = k →
      Indexed N.val s.len.val (rowAt s) (slotOf s) → HeapDown (deadlineOf s) (rowAt s) s.len.val c.val →
      ∃ s', timers.TimerTable.sift_down_loop s c = ok (s'.heap, s'.slot_of, s'.deadlines, s'.len) ∧
        HeapInv s' ∧ s'.deadlines = s.deadlines ∧ s'.len = s.len ∧
        ∀ x, (slotOf s' x < s.len.val ↔ slotOf s x < s.len.val) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s c hck hp hd
    unfold timers.TimerTable.sift_down_loop
    rw [loop]
    obtain ⟨half, hhalf, hhv⟩ := ok_of_spec (Usize.div_spec s.len (y := 2#usize) (by simp))
    rw [two_val] at hhv
    by_cases hlt : c.val < s.len.val / 2
    · have hlt' : c < half := by scalar_tac
      have hcl : c.val < s.len.val := by omega
      have hnN := hp.1
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.mul_spec (x := 2#usize) (y := c) (by scalar_tac))
      rw [two_val] at hi1v
      obtain ⟨left, hleft, hlv⟩ :=
        ok_of_spec (Usize.add_spec (x := i1) (y := 1#usize) (by scalar_tac))
      rw [one_val] at hlv
      obtain ⟨right, hright, hrv⟩ :=
        ok_of_spec (Usize.add_spec (x := left) (y := 1#usize) (by scalar_tac))
      rw [one_val] at hrv
      have hln : left.val < s.len.val := by omega
      have hcN : c.val < N.val := by omega
      have hlN : left.val < N.val := by omega
      -- the child that fires first
      obtain ⟨ch, hch, hchv, hch0, hchn, hmin⟩ : ∃ ch : Usize,
          (if right < s.len then do
              let i2 ← Array.index_usize s.heap right
              let i3 ← Array.index_usize s.heap left
              let b ← timers.TimerTable.fires_before s i2 i3
              if b then ok right else ok left
            else ok left) = ok ch ∧ parent ch.val = c.val ∧ 0 < ch.val ∧ ch.val < s.len.val ∧
          ∀ x, 0 < x → x < s.len.val → parent x = c.val → ¬ FiresBefore (deadlineOf s) (rowAt s x) (rowAt s ch.val) := by
        by_cases hr : right.val < s.len.val
        · have hr' : right < s.len := by scalar_tac
          have hrN : right.val < N.val := by omega
          have hfb := fires_before_slots_spec s right
            left (hp.2.1 right.val hr).1 (hp.2.1 left.val hln).1
          by_cases hf : FiresBefore (deadlineOf s) (rowAt s right.val) (rowAt s left.val)
          · refine ⟨right, ?_, by unfold parent; omega, by omega, hr, fun x hx0 hxn hxu => ?_⟩
            · simp only [hr', ↓reduceIte, index_ok s.heap right hrN 0#usize,
                index_ok s.heap left hlN 0#usize, bind_ok, hfb]
              simp [hf]
            · unfold parent at hxu
              rcases (show x = left.val ∨ x = right.val by omega) with h | h
              · rw [h]; exact firesBefore_asymm hf
              · rw [h]; exact firesBefore_irrefl _ _
          · refine ⟨left, ?_, by unfold parent; omega, by omega, hln, fun x hx0 hxn hxu => ?_⟩
            · simp only [hr', ↓reduceIte, index_ok s.heap right hrN 0#usize,
                index_ok s.heap left hlN 0#usize, bind_ok, hfb]
              simp [hf]
            · unfold parent at hxu
              rcases (show x = left.val ∨ x = right.val by omega) with h | h
              · rw [h]; exact firesBefore_irrefl _ _
              · rw [h]; exact hf
        · have hr' : ¬ right < s.len := by scalar_tac
          refine ⟨left, by simp [hr'], by unfold parent; omega, by omega, hln, fun x hx0 hxn hxu => ?_⟩
          unfold parent at hxu
          rcases (show x = left.val by omega) with h
          rw [h]; exact firesBefore_irrefl _ _
      have hchN : ch.val < N.val := by omega
      have hfb := fires_before_slots_spec s ch
        c (hp.2.1 ch.val hchn).1 (hp.2.1 c.val hcl).1
      have hk' : s.len.val - ch.val < k := by
        have := parent_lt hch0; rw [← hck]; omega
      by_cases hf : FiresBefore (deadlineOf s) (rowAt s ch.val) (rowAt s c.val)
      · obtain ⟨s1, hs1, hh1, hp1, hd1, hl1⟩ := swap_spec s hp ch c hchn (by omega)
        have hbody : timers.TimerTable.sift_down_loop.body s c = ok (.cont (s1, ch)) := by
          simp only [timers.TimerTable.sift_down_loop.body, hhalf, bind_ok, hlt', ↓reduceIte,
            hi1, hleft, hright, hch, index_ok s.heap ch hchN 0#usize,
            index_ok s.heap c hcN 0#usize, hfb, hs1]
          simp [hf]
        simp only [hbody, bind_ok]
        have hD : deadlineOf s1 = deadlineOf s := by unfold deadlineOf; rw [hd1]
        have hpos1 : Indexed N.val s1.len.val (rowAt s1) (slotOf s1) := by
          rw [hh1, hp1, hl1]; exact indexed_swap hp hchn (by omega)
        have hd1' : HeapDown (deadlineOf s1) (rowAt s1) s1.len.val ch.val := by
          rw [hh1, hD, hl1]
          exact heapDown_step hd hch0 hchn hchv hmin hf
        obtain ⟨s', hs', hg', hd', hl', hpres⟩ :=
          ih (s1.len.val - ch.val) (by rw [hl1]; exact hk') s1 ch rfl hpos1 hd1'
        unfold timers.TimerTable.sift_down_loop at hs'
        refine ⟨s', hs', hg', hd'.trans hd1, hl'.trans hl1, fun x => ?_⟩
        rw [← hl1, hpres x, hl1, hp1]
        exact holds_swap hp hchn (by omega) x
      · have hbody : timers.TimerTable.sift_down_loop.body s c =
            ok (.done (s.heap, s.slot_of, s.deadlines, s.len)) := by
          simp only [timers.TimerTable.sift_down_loop.body, hhalf, bind_ok, hlt', ↓reduceIte,
            hi1, hleft, hright, hch, index_ok s.heap ch hchN 0#usize,
            index_ok s.heap c hcN 0#usize, hfb]
          simp [hf]
        simp only [hbody, bind_ok]
        exact ⟨s, rfl, ⟨hp, heapDown_done hd hmin hf⟩, rfl, rfl, fun _ => Iff.rfl⟩
    · have hng : ¬ c < half := by scalar_tac
      have hbody : timers.TimerTable.sift_down_loop.body s c =
          ok (.done (s.heap, s.slot_of, s.deadlines, s.len)) := by
        simp only [timers.TimerTable.sift_down_loop.body, hhalf, bind_ok, hng, ↓reduceIte]
      simp only [hbody, bind_ok]
      exact ⟨s, rfl, ⟨hp, heapDown_leaf hd (by omega)⟩, rfl, rfl, fun _ => Iff.rfl⟩

theorem sift_down_spec (s : timers.TimerTable N) (c : Usize)
    (hp : Indexed N.val s.len.val (rowAt s) (slotOf s)) (hd : HeapDown (deadlineOf s) (rowAt s) s.len.val c.val) :
    ∃ s', timers.TimerTable.sift_down s c = ok s' ∧ HeapInv s' ∧
      s'.deadlines = s.deadlines ∧ s'.len = s.len ∧
      ∀ x, (slotOf s' x < s.len.val ↔ slotOf s x < s.len.val) := by
  obtain ⟨s', hs', hg, hd', hl, hpres⟩ := sift_down_loop_spec _ s c rfl hp hd
  exact ⟨s', by simp [timers.TimerTable.sift_down, hs'], hg, hd', hl, hpres⟩

private theorem usize_lt (a b : Usize) : a < b ↔ a.val < b.val := by simp

theorem remove_spec (s : timers.TimerTable N) (hg : HeapInv s) (a : Usize) (ha : a.val < s.len.val) :
    ∃ s', timers.TimerTable.remove s a = ok s' ∧ HeapInv s' ∧ s'.deadlines = s.deadlines ∧
      s'.len.val + 1 = s.len.val ∧
      ∀ x, x < N.val → (slotOf s' x < s'.len.val ↔ slotOf s x < s.len.val ∧ x ≠ rowAt s a.val) := by
  obtain ⟨hp, hh⟩ := hg
  have hnN := hp.1
  have haN : a.val < N.val := Nat.lt_of_lt_of_le ha hnN
  have hrN : (s.heap.val.getD a.val 0#usize).val < N.val := (hp.2.1 a.val ha).1
  obtain ⟨l, hl, hlv, _⟩ := ok_of_spec (Usize.sub_spec (x := s.len) (y := 1#usize) (by scalar_tac))
  rw [one_val] at hlv
  have hlN : l.val < N.val := by omega
  have hln : l.val + 1 = s.len.val := by omega
  unfold timers.TimerTable.remove
  rw [index_ok s.heap a haN 0#usize]
  simp only [bind_ok, hl, index_mut_ok s.slot_of _ hrN 0#usize, uncurry_apply_pair]
  by_cases hal : a.val = l.val
  · have heq : a = l := by scalar_tac
    subst heq
    simp only [↓reduceIte]
    obtain ⟨hp', hh'⟩ := heap_of_remove_last hp hh (a := a.val) hln
    obtain ⟨s1, hs1⟩ : ∃ s1 : timers.TimerTable N,
        ⟨s.heap, s.slot_of.set (s.heap.val.getD a.val 0#usize) N, s.deadlines, a⟩ = s1 :=
      ⟨_, rfl⟩
    rw [hs1]
    have hP : slotOf s1 = update (slotOf s) (rowAt s a.val) N.val := by
      rw [← hs1]; funext x; unfold slotOf rowAt update; rw [usize_val_set _ _ _ hrN]
    have hH : rowAt s1 = rowAt s := by rw [← hs1]; rfl
    have hD : deadlineOf s1 = deadlineOf s := by rw [← hs1]; rfl
    have hl1 : s1.len = a := by rw [← hs1]
    refine ⟨s1, rfl, ⟨?_, ?_⟩, by rw [← hs1], by rw [hl1]; exact hln, fun x hx => ?_⟩
    · rw [hP, hH, hl1]; exact hp'
    · rw [hD, hH, hl1]; exact hh'
    · rw [hP, hl1]
      unfold update
      by_cases hxa : x = rowAt s a.val
      · simp only [hxa, ↓reduceIte, ne_eq, not_true_eq_false, and_false, iff_false]; omega
      · simp only [hxa, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
        constructor
        · intro h1; omega
        · intro h1
          have hrow := indexed_row hp hx h1
          have : slotOf s x ≠ a.val := fun e => hxa (by rw [← hrow, e])
          omega
  · have hne : a ≠ l := fun e => hal (by rw [e])
    have halt : a.val < l.val := by omega
    have hmN : (s.heap.val.getD l.val 0#usize).val < N.val := (hp.2.1 l.val (by omega)).1
    simp only [hne, ↓reduceIte, index_ok s.heap l hlN 0#usize, bind_ok,
      update_ok s.heap a _ haN, update_ok _ _ a hmN]
    obtain ⟨hp1, hup1, hdown1⟩ := heapUp_or_heapDown_of_remove hp hh halt hln
    -- the state after the last slot's row takes slot `a`
    obtain ⟨s1, hs1⟩ : ∃ s1 : timers.TimerTable N,
        ⟨s.heap.set a (s.heap.val.getD l.val 0#usize),
          (s.slot_of.set (s.heap.val.getD a.val 0#usize) N).set (s.heap.val.getD l.val 0#usize) a,
          s.deadlines, l⟩ = s1 := ⟨_, rfl⟩
    rw [hs1]
    have hH : rowAt s1 = update (rowAt s) a.val (rowAt s l.val) := by
      rw [← hs1]; funext x; unfold rowAt update; rw [usize_val_set _ _ _ haN]
    have hP : slotOf s1 = update (update (slotOf s) (rowAt s a.val) N.val) (rowAt s l.val) a.val := by
      rw [← hs1]; funext x; unfold slotOf rowAt update; rw [usize_val_set _ _ _ hmN, usize_val_set _ _ _ hrN]
    have hD : deadlineOf s1 = deadlineOf s := by rw [← hs1]; rfl
    have hdl1 : s1.deadlines = s.deadlines := by rw [← hs1]
    have hl1 : s1.len = l := by rw [← hs1]
    have hpres : ∀ x, x < N.val →
        (update (update (slotOf s) (rowAt s a.val) N.val) (rowAt s l.val) a.val x < l.val ↔
          slotOf s x < s.len.val ∧ x ≠ rowAt s a.val) := by
      intro x hx
      have hla : rowAt s l.val ≠ rowAt s a.val := fun e => by
        have := indexed_inj hp (by omega) ha e; omega
      unfold update
      by_cases h1 : x = rowAt s l.val
      · subst h1
        simp only [↓reduceIte, ne_eq, hla, not_false_eq_true, and_true, halt, true_iff]
        rw [(hp.2.1 l.val (by omega)).2]; omega
      · by_cases h2 : x = rowAt s a.val
        · simp only [h2, Ne.symm hla, ↓reduceIte, ne_eq, not_true_eq_false, and_false, iff_false]; omega
        · simp only [h1, h2, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
          constructor
          · intro h3; omega
          · intro h3
            have hrow := indexed_row hp hx h3
            have : slotOf s x ≠ l.val := fun e => h1 (by rw [← hrow, e])
            omega
    have hfb := fires_before_spec s1 (s.heap.val.getD l.val 0#usize)
      (s.heap.val.getD a.val 0#usize) hmN hrN
    rw [hD] at hfb
    rw [hfb, bind_ok]
    by_cases hf : FiresBefore (deadlineOf s) (rowAt s l.val) (rowAt s a.val)
    · have hfd : decide (FiresBefore (deadlineOf s) (s.heap.val.getD l.val 0#usize).val
          (s.heap.val.getD a.val 0#usize).val) = true := decide_eq_true hf
      rw [hfd]; simp only [↓reduceIte]
      obtain ⟨s', hs', hg', hd', hl', hpr⟩ := sift_up_spec s1 a
        (by rw [hH, hP, hl1]; exact hp1) (by rw [hH, hD, hl1]; exact hup1 hf) (by rw [hl1]; exact halt)
      refine ⟨s', hs', hg', hd'.trans hdl1, by rw [hl', hl1]; exact hln, fun x hx => ?_⟩
      rw [hl', hpr x, hP, hl1]; exact hpres x hx
    · have hfd : decide (FiresBefore (deadlineOf s) (s.heap.val.getD l.val 0#usize).val
          (s.heap.val.getD a.val 0#usize).val) = false := decide_eq_false hf
      rw [hfd]; simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s', hs', hg', hd', hl', hpr⟩ := sift_down_spec s1 a
        (by rw [hH, hP, hl1]; exact hp1) (by rw [hH, hD, hl1]; exact hdown1 hf)
      refine ⟨s', hs', hg', hd'.trans hdl1, by rw [hl', hl1]; exact hln, fun x hx => ?_⟩
      rw [hl', hpr x, hP, hl1]; exact hpres x hx

theorem arm_spec (s : timers.TimerTable N) (hg : HeapInv s) (row : Usize) (d : Time) :
    if row.val < N.val then
      ∃ s', timers.TimerTable.arm s row d = ok (.Ok (), s') ∧ HeapInv s' ∧
        deadlineOf s' = update (deadlineOf s) row.val d.val ∧
        s'.len.val = (if slotOf s row.val < s.len.val then s.len.val else s.len.val + 1) ∧
        ∀ x, x < N.val → (slotOf s' x < s'.len.val ↔ slotOf s x < s.len.val ∨ x = row.val)
    else timers.TimerTable.arm s row d = ok (.Err row, s) := by
  obtain ⟨hp, hh⟩ := hg
  unfold timers.TimerTable.arm
  by_cases hr : row.val < N.val
  · have hge : ¬ row ≥ N := by scalar_tac
    simp only [hr, ↓reduceIte, hge, index_ok s.slot_of row hr 0#usize, bind_ok]
    by_cases hin : slotOf s row.val < s.len.val
    · have hlt : s.slot_of.val.getD row.val 0#usize < s.len := (usize_lt _ _).mpr hin
      have hrow : rowAt s (slotOf s row.val) = row.val := indexed_row hp hr hin
      simp only [hlt, ↓reduceIte, index_ok s.deadlines row hr (0#u64 : Std.U64),
        index_mut_ok s.deadlines row hr (0#u64 : Std.U64), bind_ok, uncurry_apply_pair]
      obtain ⟨s1, hs1⟩ : ∃ s1 : timers.TimerTable N,
          ⟨s.heap, s.slot_of, s.deadlines.set row d, s.len⟩ = s1 := ⟨_, rfl⟩
      rw [hs1]
      have hD : deadlineOf s1 = update (deadlineOf s) row.val d.val := by
        rw [← hs1]; funext x; unfold deadlineOf update; rw [time_val_set _ _ _ hr]
      have hH : rowAt s1 = rowAt s := by rw [← hs1]; rfl
      have hP : slotOf s1 = slotOf s := by rw [← hs1]; rfl
      have hl1 : s1.len = s.len := by rw [← hs1]
      have hp1 : Indexed N.val s1.len.val (rowAt s1) (slotOf s1) := by rw [hH, hP, hl1]; exact hp
      have hpres : ∀ x, x < N.val → (slotOf s x < s.len.val ↔ slotOf s x < s.len.val ∨ x = row.val) := by
        intro x _
        constructor
        · exact .inl
        · rintro (h | h)
          · exact h
          · rw [h]; exact hin
      by_cases hv : d.val < deadlineOf s row.val
      · have hdl : d < s.deadlines.val.getD row.val (0#u64 : Std.U64) := (time_lt _ _).mpr hv
        simp only [hdl, ↓reduceIte]
        have hu := heapUp_of_earlier hp hh (a := slotOf s row.val) hin (v := d.val)
          (by rw [hrow]; exact hv)
        rw [hrow] at hu
        obtain ⟨s', hs', hg', hd', hl', hpr⟩ := sift_up_spec s1
          (s.slot_of.val.getD row.val 0#usize) hp1 (by rw [hD, hH, hl1]; exact hu)
          (by rw [hl1]; exact hin)
        refine ⟨s', by rw [hs', bind_ok], hg', ?_, ?_, fun x hx => ?_⟩
        · rw [← hD]; unfold deadlineOf; rw [hd']
        · rw [hl', hl1]; simp [hin]
        · rw [hl', hpr x, hP, hl1]; exact hpres x hx
      · have hdl : ¬ d < s.deadlines.val.getD row.val (0#u64 : Std.U64) := fun h =>
          hv ((time_lt _ _).mp h)
        simp only [hdl, ↓reduceIte]
        have hdn := heapDown_of_later hp hh (a := slotOf s row.val) hin (v := d.val)
          (by rw [hrow]; omega)
        rw [hrow] at hdn
        obtain ⟨s', hs', hg', hd', hl', hpr⟩ := sift_down_spec s1
          (s.slot_of.val.getD row.val 0#usize) hp1 (by rw [hD, hH, hl1]; exact hdn)
        refine ⟨s', by rw [hs', bind_ok], hg', ?_, ?_, fun x hx => ?_⟩
        · rw [← hD]; unfold deadlineOf; rw [hd']
        · rw [hl', hl1]; simp [hin]
        · rw [hl', hpr x, hP, hl1]; exact hpres x hx
    · have hlt : ¬ s.slot_of.val.getD row.val 0#usize < s.len := fun h => hin ((usize_lt _ _).mp h)
      have hnN : s.len.val < N.val := indexed_len_lt hp hr hin
      obtain ⟨n1, hn1, hn1v⟩ :=
        ok_of_spec (Usize.add_spec (x := s.len) (y := 1#usize) (by scalar_tac))
      rw [one_val] at hn1v
      simp only [hlt, ↓reduceIte, update_ok s.heap s.len row hnN,
        update_ok s.slot_of row s.len hr, update_ok s.deadlines row d hr, bind_ok, hn1]
      obtain ⟨hp1, hu1⟩ := heapUp_of_append hp hh hr hin (v := d.val)
      obtain ⟨s1, hs1⟩ : ∃ s1 : timers.TimerTable N,
          ⟨s.heap.set s.len row, s.slot_of.set row s.len, s.deadlines.set row d, n1⟩ = s1 :=
        ⟨_, rfl⟩
      rw [hs1]
      have hH : rowAt s1 = update (rowAt s) s.len.val row.val := by
        rw [← hs1]; funext x; unfold rowAt update; rw [usize_val_set _ _ _ hnN]
      have hP : slotOf s1 = update (slotOf s) row.val s.len.val := by
        rw [← hs1]; funext x; unfold slotOf update; rw [usize_val_set _ _ _ hr]
      have hD : deadlineOf s1 = update (deadlineOf s) row.val d.val := by
        rw [← hs1]; funext x; unfold deadlineOf update; rw [time_val_set _ _ _ hr]
      have hl1 : s1.len.val = s.len.val + 1 := by rw [← hs1]; exact hn1v
      obtain ⟨s', hs', hg', hd', hl', hpr⟩ := sift_up_spec s1 s.len
        (by rw [hH, hP, hl1]; exact hp1) (by rw [hH, hD, hl1]; exact hu1) (by rw [hl1]; omega)
      refine ⟨s', by rw [hs', bind_ok], hg', ?_, ?_, fun x hx => ?_⟩
      · rw [← hD]; unfold deadlineOf; rw [hd']
      · rw [hl', hl1]; simp [hin]
      · rw [hl', hpr x, hP, hl1]
        unfold update
        by_cases hxr : x = row.val
        · simp [hxr]
        · simp only [hxr, ↓reduceIte, or_false]
          constructor
          · intro h1
            rcases hp.2.2 x hx with h2 | h2
            · exact h2.1
            · omega
          · intro h1; omega
  · have hge : row ≥ N := by scalar_tac
    simp [hr, hge]
theorem cancel_spec (s : timers.TimerTable N) (hg : HeapInv s) (row : Usize) :
    ∃ s', timers.TimerTable.cancel s row = ok s' ∧ HeapInv s' ∧ s'.deadlines = s.deadlines ∧
      s'.len.val = (if row.val < N.val ∧ slotOf s row.val < s.len.val then s.len.val - 1 else s.len.val) ∧
      ∀ x, x < N.val → (slotOf s' x < s'.len.val ↔ slotOf s x < s.len.val ∧ x ≠ row.val) := by
  unfold timers.TimerTable.cancel
  rw [holds_spec, bind_ok]
  by_cases hc : row.val < N.val ∧ slotOf s row.val < s.len.val
  · simp only [hc, and_self, decide_true, ↓reduceIte, index_ok s.slot_of row hc.1 0#usize, bind_ok]
    obtain ⟨s', hs', hg', hd', hl', hpr⟩ := remove_spec s hg _ hc.2
    refine ⟨s', hs', hg', hd', by omega, fun x hx => ?_⟩
    rw [hpr x hx]
    have : rowAt s (slotOf s row.val) = row.val := indexed_row hg.1 hc.1 hc.2
    unfold slotOf at this
    rw [this]
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨s, rfl, hg, rfl, rfl, fun x hx => ?_⟩
    constructor
    · intro h
      refine ⟨h, fun e => hc ⟨e ▸ hx, e ▸ h⟩⟩
    · exact fun h => h.1

theorem pop_due_spec (s : timers.TimerTable N) (hg : HeapInv s) (now : Time) :
    (s.len.val = 0 → timers.TimerTable.pop_due s now = ok (none, s)) ∧
    (0 < s.len.val → now.val < deadlineOf s (rowAt s 0) → timers.TimerTable.pop_due s now = ok (none, s)) ∧
    (0 < s.len.val → deadlineOf s (rowAt s 0) ≤ now.val →
      ∃ (s' : timers.TimerTable N) (r : Usize) (t : Time), timers.TimerTable.pop_due s now = ok (some (r, t), s') ∧
        r.val = rowAt s 0 ∧ t.val = deadlineOf s (rowAt s 0) ∧ HeapInv s' ∧ s'.deadlines = s.deadlines ∧
        s'.len.val + 1 = s.len.val ∧
        ∀ x, x < N.val → (slotOf s' x < s'.len.val ↔ slotOf s x < s.len.val ∧ x ≠ rowAt s 0)) := by
  have h0N : ∀ (_ : 0 < s.len.val), (0#usize).val < N.val := fun h => by
    rw [zero_val]; exact Nat.lt_of_lt_of_le h hg.1.1
  refine ⟨fun h => ?_, fun h hlt => ?_, fun h hle => ?_⟩
  · have : s.len = 0#usize := by scalar_tac
    simp [timers.TimerTable.pop_due, this]
  · have hne : s.len ≠ 0#usize := fun e => by rw [e] at h; exact absurd h (by decide)
    have hrN : (s.heap.val.getD (0#usize).val 0#usize).val < N.val := (hg.1.2.1 0 h).1
    have hgt : s.deadlines.val.getD (s.heap.val.getD (0#usize).val 0#usize).val (0#u64 : Std.U64) >
        now := (time_lt _ _).mpr hlt
    simp only [timers.TimerTable.pop_due, hne, ↓reduceIte, index_ok s.heap _ (h0N h) 0#usize,
      bind_ok, index_ok s.deadlines _ hrN (0#u64 : Std.U64), hgt]
  · have hne : s.len ≠ 0#usize := fun e => by rw [e] at h; exact absurd h (by decide)
    have hle0 : UScalar.val (ty := .U64) (s.deadlines.val.getD (s.heap.val.getD (0#usize).val 0#usize).val
        (0#u64 : Std.U64)) ≤ now.val := hle
    have hrN : (s.heap.val.getD (0#usize).val 0#usize).val < N.val := (hg.1.2.1 0 h).1
    have hgt : ¬ s.deadlines.val.getD (s.heap.val.getD (0#usize).val 0#usize).val
        (0#u64 : Std.U64) > now := fun e => absurd ((time_lt _ _).mp e) (by omega)
    obtain ⟨s', hs', hg', hd', hl', hpr⟩ := remove_spec s hg 0#usize h
    refine ⟨s', s.heap.val.getD (0#usize).val 0#usize,
      s.deadlines.val.getD (s.heap.val.getD (0#usize).val 0#usize).val (0#u64 : Std.U64), ?_, rfl, rfl, hg', hd', hl', hpr⟩
    simp only [timers.TimerTable.pop_due, hne, ↓reduceIte, index_ok s.heap _ (h0N h) 0#usize,
      bind_ok, index_ok s.deadlines _ hrN (0#u64 : Std.U64), hgt, hs']

theorem next_deadline_spec (s : timers.TimerTable N) (hg : HeapInv s) :
    ∃ r, timers.TimerTable.next_deadline s = ok r ∧
      r.map (fun t : Time => t.val) = if s.len.val = 0 then none else some (deadlineOf s (rowAt s 0)) := by
  by_cases h : s.len.val = 0
  · have : s.len = 0#usize := by scalar_tac
    exact ⟨none, by simp [timers.TimerTable.next_deadline, this], by simp [h]⟩
  · have hne : s.len ≠ 0#usize := fun e => h (by rw [e]; rfl)
    have h0 : (0#usize).val < N.val := by rw [zero_val]; have := hg.1.1; omega
    have hrN : (s.heap.val.getD (0#usize).val 0#usize).val < N.val :=
      (hg.1.2.1 0 (Nat.pos_of_ne_zero h)).1
    refine ⟨some (s.deadlines.val.getD (s.heap.val.getD (0#usize).val 0#usize).val (0#u64 : Std.U64)), by simp only [timers.TimerTable.next_deadline, hne, ↓reduceIte,
      index_ok s.heap _ h0 0#usize, bind_ok, index_ok s.deadlines _ hrN (0#u64 : Std.U64)], ?_⟩
    simp only [Option.map_some, h, ↓reduceIte]; rfl

theorem deadline_spec (s : timers.TimerTable N) (row : Usize) :
    ∃ r, timers.TimerTable.deadline s row = ok r ∧
      r.map (fun t : Time => t.val) =
        if row.val < N.val ∧ slotOf s row.val < s.len.val then some (deadlineOf s row.val) else none := by
  unfold timers.TimerTable.deadline
  rw [holds_spec, bind_ok]
  by_cases hc : row.val < N.val ∧ slotOf s row.val < s.len.val
  · refine ⟨some (s.deadlines.val.getD row.val (0#u64 : Std.U64)), by simp only [hc, and_self, decide_true, ↓reduceIte,
      index_ok s.deadlines row hc.1 (0#u64 : Std.U64), bind_ok], ?_⟩
    simp only [Option.map_some, hc, and_self, ↓reduceIte]; rfl
  · exact ⟨none, by simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte], by simp [hc]⟩

/-! ## The spec's obligations -/

/-- `Result` as `Option`: failure is `none`. -/
def toOption {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok a => some a
  | _ => none

@[simp] theorem toOption_ok {α : Type} (a : α) : toOption (ok a) = some a := by
  simp [toOption]

/-- `Result Unit Usize` as the spec's `ArmOutcome`. -/
def toArmOutcome (r : core.result.Result Unit Usize) : ArmOutcome :=
  match r with
  | .Ok _ => .armed
  | .Err _ => .full

private theorem capacity_fits {n : Nat} (h : n < capacityLimit) :
    n < 2 ^ UScalarTy.Usize.numBits := by
  have h32 : 32 ≤ System.Platform.numBits := by
    cases System.Platform.numBits_eq <;> simp [*]
  rw [UScalarTy.Usize_numBits_eq]
  unfold capacityLimit at h
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) h32)

/-- The `usize` of a capacity a 32-bit `usize` holds. -/
def usizeOfCapacity (n : Nat) : Usize :=
  if h : n < capacityLimit then UScalar.ofNatCore n (capacity_fits h) else 0#usize

theorem usizeOfCapacity_val {n : Nat} (h : n < capacityLimit) :
    (usizeOfCapacity n).val = n := by
  simp [usizeOfCapacity, h, UScalar.ofNatCore_val_eq]

/-- Row `k` of an `n`-row table, as the `usize` the Rust takes. -/
def usizeOfRow {n : Nat} (k : Fin n) : Usize := usizeOfCapacity k.val

/-- The row of an `n`-row table that a `usize` names, if it names one. -/
def rowOfUsize? (n : Nat) (r : Usize) : Option (Fin n) :=
  if h : r.val < n then some ⟨r.val, h⟩ else none

/-- Row `k`'s deadline as the spec reads it: `none` when it has no timer. -/
def specDeadline {n : Nat} (s : timers.TimerTable N) (k : Fin n) : Option Nat :=
  if slotOf s k.val < s.len.val then some (deadlineOf s k.val) else none

/-- The spec table `t` holds what `s` holds: the same deadline for every
row, and as many timers. -/
def Matches {n : Nat} (s : timers.TimerTable N) (t : TimerTable (Fin n)) : Prop :=
  t.Valid compare ∧ t.capacity = n ∧ t.timers.length = s.len.val ∧
    ∀ k, TimerTable.deadline t k = specDeadline s k

/-- The spec table the state `s` holds. A valid table is fixed by its
capacity and deadlines (`TimerTable.ext_of_valid`), so this is the one
table `Matches s` names. -/
noncomputable def view (n : Nat) (s : timers.TimerTable N) : TimerTable (Fin n) :=
  @dite _ (∃ t, Matches s t) (Classical.propDecidable _) (fun h => Classical.choose h)
    (fun _ => TimerTable.empty n)

/-- What every state the operations produce satisfies. -/
def Inv (n : Nat) (s : timers.TimerTable N) : Prop :=
  HeapInv s ∧ ∃ t : TimerTable (Fin n), Matches s t

theorem view_eq_of_matches {n : Nat} {s : timers.TimerTable N} {t : TimerTable (Fin n)}
    (h : Matches s t) : view n s = t := by
  have hex : ∃ t, Matches s t := ⟨t, h⟩
  unfold view
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hc := Classical.choose_spec hex
  exact TimerTable.ext_of_valid hc.1 h.1 (hc.2.1.trans h.2.1.symm)
    (fun k => (hc.2.2.2 k).trans (h.2.2.2 k).symm)

theorem fin_compare_eq_lt_iff {n : Nat} (a b : Fin n) : compare a b = .lt ↔ a.val < b.val := by
  rw [Fin.compare_eq_compare_val]; exact Nat.compare_eq_lt

/-- The row in slot 0 holds the first timer of the spec table. -/
theorem timers_eq_root_cons {n : Nat} {s : timers.TimerTable N} {t : TimerTable (Fin n)}
    (hN : N.val = n) (hg : HeapInv s) (hm : Matches s t) (h0 : 0 < s.len.val) :
    t.timers = ⟨⟨rowAt s 0, hN ▸ (hg.1.2.1 0 h0).1⟩, deadlineOf s (rowAt s 0)⟩ :: t.timers.tail := by
  apply TimerTable.timers_eq_cons_of_first hm.1
  · rw [TimerTable.mem_iff_deadline hm.1, hm.2.2.2]
    unfold specDeadline
    simp [(hg.1.2.1 0 h0).2, h0]
  · intro x hx
    have hd := (TimerTable.mem_iff_deadline hm.1 x).mp hx
    rw [hm.2.2.2] at hd
    unfold specDeadline at hd
    split at hd
    · rename_i hin
      have hdx : deadlineOf s x.key.val = x.deadline := Option.some.inj hd
      have hrow := indexed_row hg.1 (hN ▸ x.key.isLt) hin
      have hroot := heap_root hg.2 _ hin
      rw [hrow] at hroot
      unfold Timer.Before
      rw [fin_compare_eq_lt_iff]
      unfold FiresBefore at hroot
      simp only [← hdx]
      exact hroot
    · cases hd

/-- After a state change that removes row `k`'s timer and keeps the other
deadlines, the state holds the spec's `cancel`. -/
theorem matches_cancel {n : Nat} {s s' : timers.TimerTable N} {t : TimerTable (Fin n)}
    (hN : N.val = n) (hm : Matches s t) (k : Fin n) (hd : s'.deadlines = s.deadlines)
    (hl : s'.len.val = if slotOf s k.val < s.len.val then s.len.val - 1 else s.len.val)
    (hpres : ∀ x, x < N.val → (slotOf s' x < s'.len.val ↔ slotOf s x < s.len.val ∧ x ≠ k.val)) :
    Matches s' (TimerTable.cancel t k) := by
  have hD : deadlineOf s' = deadlineOf s := by unfold deadlineOf; rw [hd]
  refine ⟨TimerTable.cancel_valid hm.1 k, hm.2.1, ?_, fun j => ?_⟩
  · have := TimerTable.len_cancel hm.1 k
    unfold TimerTable.len at this
    rw [this, hm.2.2.2 k, hm.2.2.1, hl]
    unfold specDeadline
    split <;> simp
  · rw [TimerTable.deadline_cancel hm.1, hm.2.2.2]
    unfold specDeadline
    have hp := hpres j.val (hN ▸ j.isLt)
    by_cases hjk : j = k
    · subst hjk; simp at hp; simp [hp]
    · have hjk' : j.val ≠ k.val := fun e => hjk (Fin.ext e)
      simp only [hjk, ↓reduceIte, hjk', ne_eq, not_false_eq_true, and_true] at hp ⊢
      rw [hD]
      by_cases h1 : slotOf s j.val < s.len.val
      · simp [h1, hp.mpr h1]
      · have : ¬ slotOf s' j.val < s'.len.val := fun h => h1 (hp.mp h)
        simp [h1, this]

/-- The translated table of `n` rows as the spec's `Implementation`. -/
noncomputable def implementation (n : Nat) : Implementation (Fin n) where
  State := timers.TimerTable (usizeOfCapacity n)
  Time := fictionet_core.Time
  ticks := fun (t : fictionet_core.Time) => t.val
  new := toOption (timers.TimerTable.new (usizeOfCapacity n))
  arm := fun s k d =>
    (toOption (timers.TimerTable.arm s (usizeOfRow k) d)).map fun p => (p.2, toArmOutcome p.1)
  cancel := fun s k => toOption (timers.TimerTable.cancel s (usizeOfRow k))
  len := fun s => (toOption (timers.TimerTable.impl.len s)).map (·.val)
  deadline := fun s k => toOption (timers.TimerTable.deadline s (usizeOfRow k))
  nextDeadline := fun s => toOption (timers.TimerTable.next_deadline s)
  popDue := fun s now => (toOption (timers.TimerTable.pop_due s now)).bind fun p =>
    match p.1 with
    | none => some (p.2, none)
    | some (r, t) => (rowOfUsize? n r).map fun k => (p.2, some (k, t))
  view := view n
  Inv := Inv n

private theorem refines_at (n : Nat) (hn : n < capacityLimit) :
    RequiredRefinement (compare : Fin n → Fin n → Ordering) n (implementation n) := by
  have hN : (usizeOfCapacity n).val = n := usizeOfCapacity_val hn
  have hrow : ∀ k : Fin n, (usizeOfRow k).val = k.val := fun k =>
    usizeOfCapacity_val (Nat.lt_trans k.isLt hn)
  have hkN : ∀ k : Fin n, (usizeOfRow k).val < (usizeOfCapacity n).val := fun k => by
    rw [hrow, hN]; exact k.isLt
  have hkn : ∀ k : Fin n, k.val < (usizeOfCapacity n).val := fun k => by
    rw [hN]; exact k.isLt
  exact {
  ticks_injective := fun a b h => (UScalar.eq_equiv a b).mpr h
  ticks_range := fun m => by
    constructor
    · intro h
      have hb : m < 2 ^ UScalarTy.U64.numBits := by simpa [tickLimit] using h
      exact ⟨UScalar.ofNatCore m hb, UScalar.ofNatCore_val_eq hb⟩
    · rintro ⟨t, rfl⟩
      have ht : (implementation n).ticks t = UScalar.val (ty := .U64) t := rfl
      rw [ht]
      simpa [tickLimit] using UScalar.hBounds (ty := .U64) t
  new_refines := by
    obtain ⟨s, hs, hl0, hP⟩ := new_spec (usizeOfCapacity n)
    have hm : Matches s (TimerTable.empty n : TimerTable (Fin n)) := by
      refine ⟨TimerTable.empty_valid n, rfl, by simp [TimerTable.empty, hl0], fun k => ?_⟩
      rw [TimerTable.deadline_empty]
      unfold specDeadline
      simp [hl0]
    refine ⟨s, by simp [implementation, hs], ⟨⟨⟨by omega, fun j hj => by omega, fun r hr => ?_⟩,
      fun j _ hj => by omega⟩, _, hm⟩, view_eq_of_matches hm⟩
    exact .inr (hP r hr)
  view_valid := fun s ⟨_, t, hm⟩ => by
    show (view n s).Valid compare ∧ (view n s).capacity = n
    rw [view_eq_of_matches hm]
    exact ⟨hm.1, hm.2.1⟩
  arm_refines := fun s k d ⟨hg, t, hm⟩ => by
    have h := arm_spec s hg (usizeOfRow k) d
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hkN k)), hrow] at h
    obtain ⟨s', harm, hg', hD', hl', hpres⟩ := h
    have harmed : (TimerTable.arm compare t k d.val).2 = .armed := by
      cases ho : (TimerTable.arm compare t k d.val).2 with
      | armed => rfl
      | full =>
        obtain ⟨hnone, hcap⟩ := (TimerTable.arm_full_iff k d.val).mp ho
        rw [hm.2.2.2] at hnone
        unfold specDeadline at hnone
        have hout : ¬ slotOf s k.val < s.len.val := fun h => by simp [h] at hnone
        have := indexed_len_lt hg.1 (hkn k) hout
        rw [hm.2.1, hm.2.2.1] at hcap
        omega
    have hm' : Matches s' (TimerTable.arm compare t k d.val).1 := by
      refine ⟨TimerTable.arm_valid hm.1 k d.val, (TimerTable.capacity_arm t k d.val).trans hm.2.1,
        ?_, fun j => ?_⟩
      · have := TimerTable.len_arm hm.1 harmed
        unfold TimerTable.len at this
        rw [this, hm.2.2.2 k, hm.2.2.1, hl']
        unfold specDeadline
        split <;> simp
      · rw [TimerTable.deadline_arm hm.1 harmed, hm.2.2.2]
        unfold specDeadline
        have hp := hpres j.val (hkn j)
        by_cases hjk : j = k
        · subst hjk
          simp only [or_true, iff_true] at hp
          simp [hp, hD', update]
        · have hjk' : j.val ≠ k.val := fun e => hjk (Fin.ext e)
          simp only [hjk, ↓reduceIte, hjk', or_false] at hp ⊢
          have hDj : deadlineOf s' j.val = deadlineOf s j.val := by rw [hD']; unfold update; simp [hjk']
          by_cases h1 : slotOf s j.val < s.len.val
          · simp [h1, hp.mpr h1, hDj]
          · have : ¬ slotOf s' j.val < s'.len.val := fun h => h1 (hp.mp h)
            simp [h1, this]
    refine ⟨s', .armed, by simp [implementation, harm, toArmOutcome], ⟨hg', _, hm'⟩, ?_⟩
    show (view n s', ArmOutcome.armed) = TimerTable.arm compare (view n s) k d.val
    rw [view_eq_of_matches hm', view_eq_of_matches hm, ← harmed]
  cancel_refines := fun s k ⟨hg, t, hm⟩ => by
    obtain ⟨s', hc, hg', hd', hl', hpres⟩ := cancel_spec s hg (usizeOfRow k)
    rw [hrow] at hl' hpres
    have hl2 : s'.len.val = if slotOf s k.val < s.len.val then s.len.val - 1 else s.len.val := by
      rw [hl']
      by_cases h : slotOf s k.val < s.len.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hkn k, h⟩), ite_eq_left_of_eq_true _ _ (eq_true h)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun c => h c.2)), ite_eq_right_of_eq_false _ _ (eq_false h)]
    have hm' := matches_cancel hN hm k hd' hl2 hpres
    refine ⟨s', by simp [implementation, hc], ⟨hg', _, hm'⟩, ?_⟩
    show view n s' = TimerTable.cancel (view n s) k
    rw [view_eq_of_matches hm', view_eq_of_matches hm]
  len_refines := fun s ⟨_, t, hm⟩ => by
    show (toOption (ok s.len)).map (·.val) = some (TimerTable.len (view n s))
    rw [view_eq_of_matches hm, toOption_ok]
    simp [TimerTable.len, hm.2.2.1]
  deadline_refines := fun s k ⟨_, t, hm⟩ => by
    obtain ⟨r, hr, hrv⟩ := deadline_spec s (usizeOfRow k)
    refine ⟨r, by simp [implementation, hr], ?_⟩
    show r.map (fun t : Time => t.val) = TimerTable.deadline (view n s) k
    rw [view_eq_of_matches hm, hm.2.2.2, hrv, hrow]
    unfold specDeadline
    simp [hkn k]
  nextDeadline_refines := fun s ⟨hg, t, hm⟩ => by
    obtain ⟨r, hr, hrv⟩ := next_deadline_spec s hg
    refine ⟨r, by simp [implementation, hr], ?_⟩
    show r.map (fun t : Time => t.val) = TimerTable.nextDeadline (view n s)
    rw [view_eq_of_matches hm, hrv]
    unfold TimerTable.nextDeadline
    by_cases h0 : s.len.val = 0
    · have : t.timers = [] := List.eq_nil_of_length_eq_zero (hm.2.2.1.trans h0)
      simp [h0, this]
    · rw [timers_eq_root_cons hN hg hm (Nat.pos_of_ne_zero h0)]
      simp [h0]
  popDue_refines := fun s now ⟨hg, t, hm⟩ => by
    obtain ⟨hz, hlate, hdue⟩ := pop_due_spec s hg now
    by_cases h0 : s.len.val = 0
    · have hnil : t.timers = [] := List.eq_nil_of_length_eq_zero (hm.2.2.1.trans h0)
      have hpop : TimerTable.popDue t now.val = (t, none) := by
        unfold TimerTable.popDue; rw [hnil]
      refine ⟨s, none, by simp [implementation, hz h0], ⟨hg, t, hm⟩, ?_, ?_⟩
      · show view n s = (TimerTable.popDue (view n s) now.val).1
        rw [view_eq_of_matches hm, hpop]
      · show none = (TimerTable.popDue (view n s) now.val).2
        rw [view_eq_of_matches hm, hpop]
    · have hpos := Nat.pos_of_ne_zero h0
      have hroot := timers_eq_root_cons hN hg hm hpos
      by_cases hle : deadlineOf s (rowAt s 0) ≤ now.val
      · obtain ⟨s', r, tm, hp, hrv, htv, hg', hd', hl', hpres⟩ := hdue hpos hle
        have hkey : rowAt s 0 < n := by have := (hg.1.2.1 0 hpos).1; omega
        have hfin : rowOfUsize? n r = some ⟨rowAt s 0, hkey⟩ := by
          unfold rowOfUsize?; rw [hrv]; simp [hkey]
        have hpop : TimerTable.popDue t now.val =
            ({ t with timers := t.timers.tail }, some ⟨⟨rowAt s 0, hkey⟩, deadlineOf s (rowAt s 0)⟩) := by
          unfold TimerTable.popDue; rw [hroot]; simp [hle]
        have hcancel := TimerTable.cancel_eq_of_cons hm.1 hroot
        have hm' : Matches s' (TimerTable.cancel t ⟨rowAt s 0, hkey⟩) :=
          matches_cancel hN hm ⟨rowAt s 0, hkey⟩ hd'
            (by simp only [(hg.1.2.1 0 hpos).2, hpos, ↓reduceIte]; omega) hpres
        rw [hcancel] at hm'
        refine ⟨s', some (⟨rowAt s 0, hkey⟩, tm), by simp [implementation, hp, hfin], ⟨hg', _, hm'⟩,
          ?_, ?_⟩
        · show view n s' = (TimerTable.popDue (view n s) now.val).1
          rw [view_eq_of_matches hm', view_eq_of_matches hm, hpop]
        · show some (Timer.mk ⟨rowAt s 0, hkey⟩ tm.val) = (TimerTable.popDue (view n s) now.val).2
          rw [view_eq_of_matches hm, hpop, htv]
      · have hpop : TimerTable.popDue t now.val = (t, none) := by
          unfold TimerTable.popDue; rw [hroot]; simp [hle]
        refine ⟨s, none, by simp [implementation, hlate hpos (by omega)], ⟨hg, t, hm⟩, ?_, ?_⟩
        · show view n s = (TimerTable.popDue (view n s) now.val).1
          rw [view_eq_of_matches hm, hpop]
        · show none = (TimerTable.popDue (view n s) now.val).2
          rw [view_eq_of_matches hm, hpop] }

/-- The translated timer table meets the spec's obligations at every
capacity a 32-bit `usize` holds, keyed by the rows of a table that size. -/
theorem timers_refines : RequiredRowKeysRefinementAtEveryCapacity implementation :=
  fun n hn => refines_at n hn

#print axioms timers_refines
end TimersProofs
