module

public import FictionetCore
public import FictionetNetwork
public import WireProofs.Lemmas.Basic
public import WireProofs.Lemmas.Heap

@[expose] public section

/-! # Pure ranked-heap invariants and lemmas

Definitions and pure lemmas for `Ranked` in `network/src/heap.rs`: `Rk`,
`Empty`, `u128Lt`, `keyOf`, `rowOf`, `ordAt`, `ks`, `Links`, `RInv`,
`HoleInv`, `RankedNewPost`, `UpLoopPost`, `exchange_post`, `hole_step`,
`hole_done`, `hole_of_change`, and `hole_of_push`. Translated function proofs
live under `WireProofs.Effect.Ranked`.
-/

open Aeneas Aeneas.Std
open fictionet_core NetBasic NetHeap

namespace NetRanked

/-- The `Ranked` of the network, over memory given as slices. -/
abbrev Rk := fictionet_network.heap.Ranked (Slice Usize) (Slice (Option Usize)) (Slice (Option U128))

/-- Every row of a list is empty. -/
def Empty {T : Type} (l : List (Option T)) : Prop := ∀ i : Nat, l[i]? = none ∨ l[i]? = some none

/-- Earlier first, the order of the network's due times. -/
def u128Lt (a b : U128) : Bool := decide (a.val < b.val)

theorem u128_order : Order u128Lt := by
  refine
    { irrefl := fun a => by simp [u128Lt]
      trans := fun a b c h1 h2 => by
        simp only [u128Lt, decide_eq_true_eq] at *
        omega
      ntrans := fun a b c h1 h2 => by
        simp only [u128Lt, decide_eq_false_iff_not, Nat.not_lt] at *
        omega }

/-- The key of `id`, if it has one. -/
def keyOf (r : Rk) (id : Nat) : Option U128 := (r.times.val[id]?).getD none

/-- The row of `id` in the heap, if it has one. -/
def rowOf (r : Rk) (id : Nat) : Option Nat := ((r.rows.val[id]?).getD none).map (·.val)

/-- The id in row `i`. -/
def ordAt (r : Rk) (i : Nat) : Nat := ((r.order.val[i]?).map (·.val)).getD 0

/-- The keys of the heap's rows, row by row. -/
def ks (r : Rk) : List (Option U128) :=
  (List.range r.len.val).map (fun i => keyOf r (ordAt r i))

theorem ks_length (r : Rk) : (ks r).length = r.len.val := by simp [ks]

theorem get_ks (r : Rk) (i : Nat) :
    get (ks r) i = if i < r.len.val then keyOf r (ordAt r i) else none := by
  unfold NetHeap.get ks
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

theorem list_ext_get {T : Type} {u v : List (Option T)} (hl : u.length = v.length)
    (h : ∀ i, get u i = get v i) : u = v := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i
  rwa [get_eq _ _ h1, get_eq _ _ h2] at this

/-- The rows, the ids' rows and the keys agree: each row's id has that row,
each id with a row is in it, and an id has a key exactly when it has a row.
The memory has a row for each id `0..n` in each part, and an id outside
`0..n` has no row. -/
structure Links (r : Rk) (n : Nat) : Prop where
  rows_len : r.rows.val.length = n
  times_len : r.times.val.length = n
  le : r.len.val ≤ r.order.val.length
  cap : r.order.val.length = n
  fwd : ∀ i, i < r.len.val → ordAt r i < n ∧ rowOf r (ordAt r i) = some i
  bwd : ∀ id i, rowOf r id = some i → i < r.len.val ∧ ordAt r i = id
  keyed : ∀ id, (keyOf r id).isSome = (rowOf r id).isSome
  outside : ∀ id, n ≤ id → rowOf r id = none

/-- A `Ranked` over the ids `0..n`, kept in a heap by `lt`. -/
structure RInv (lt : U128 → U128 → Bool) (r : Rk) (n : Nat) : Prop where
  links : Links r n
  heap : Heap lt (ks r) r.len.val

/-- Postcondition of `Ranked::new` on success. -/
structure RankedNewPost (order : Slice Usize) (rows : Slice (Option Usize))
    (times : Slice (Option U128)) (x : Rk) : Prop where
  len_zero : x.len.val = 0
  order_eq : x.order = order
  rows_len : x.rows.val.length = rows.val.length
  times_len : x.times.val.length = times.val.length
  rows_empty : Empty x.rows.val
  times_empty : Empty x.times.val

theorem Links.inj {r : Rk} {n : Nat} (h : Links r n) {i j : Nat} (hi : i < r.len.val)
    (hj : j < r.len.val) (e : ordAt r i = ordAt r j) : i = j := by
  have a := (h.fwd i hi).2
  have b := (h.fwd j hj).2
  rw [e] at a
  rw [a] at b
  cases b; rfl

theorem Links.key {r : Rk} {n : Nat} (h : Links r n) {i : Nat} (hi : i < r.len.val) :
    ∃ k, keyOf r (ordAt r i) = some k := by
  have := h.keyed (ordAt r i)
  rw [(h.fwd i hi).2] at this
  cases hk : keyOf r (ordAt r i) with
  | none => rw [hk] at this; cases this
  | some k => exact ⟨k, rfl⟩

theorem Links.full {r : Rk} {n : Nat} (h : Links r n) :
    ∀ i, i < r.len.val → (get (ks r) i).isSome := by
  intro i hi
  obtain ⟨k, hk⟩ := h.key hi
  rw [get_ks, iteT hi, hk]; rfl

/-- No id outside `0..n` has a key. -/
theorem Links.key_out {r : Rk} {n : Nat} (h : Links r n) {id : Nat} (hid : n ≤ id) :
    keyOf r id = none := by
  have := h.keyed id
  rw [h.outside id hid] at this
  cases hk : keyOf r id with
  | none => rfl
  | some k => rw [hk] at this; cases this

/-- The heap holds at most one row per id. -/
theorem Links.len_le {r : Rk} {n : Nat} (h : Links r n) : r.len.val ≤ n := by
  have hinj : ∀ i, i < r.len.val → ordAt r i < n := fun i hi => (h.fwd i hi).1
  have : ((List.range r.len.val).map (ordAt r)).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_range)]
    intro i hi j hj e
    simp only [List.mem_range] at hi hj
    exact h.inj hi hj e
  have hsub : ((List.range r.len.val).map (ordAt r)) ⊆ List.range n := by
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp [hinj i hi]
  have := List.Subperm.length_le (List.subperm_of_subset this hsub)
  simpa using this

/-- An id with no row leaves room in the heap for it. -/
theorem Links.len_lt {r : Rk} {n : Nat} (h : Links r n) {id : Nat} (hid : id < n)
    (hno : rowOf r id = none) : r.len.val < n := by
  have hinj : ∀ i, i < r.len.val → ordAt r i < n := fun i hi => (h.fwd i hi).1
  have hnd : ((List.range r.len.val).map (ordAt r)).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_range)]
    intro i hi j hj e
    simp only [List.mem_range] at hi hj
    exact h.inj hi hj e
  have hsub : ((List.range r.len.val).map (ordAt r)) ⊆ (List.range n).erase id := by
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.mem_erase_of_ne]
    · simp [hinj i hi]
    · intro e
      have := (h.fwd i hi).2
      rw [e, hno] at this
      cases this
  have := List.Subperm.length_le (List.subperm_of_subset hnd hsub)
  rw [List.length_map, List.length_range, List.length_erase_of_mem (by simp [hid]),
    List.length_range] at this
  omega

theorem keyOf_set (r : Rk) (id : Nat) (x : Option U128) (hid : id < r.times.val.length)
    (j : Nat) : ((r.times.val.set id x)[j]?).getD none = if j = id then x else keyOf r j := by
  unfold keyOf
  rw [List.getElem?_set]
  by_cases h : j = id
  · subst h; simp [hid]
  · simp [Ne.symm h, h]

theorem rowOf_set (r : Rk) (id : Nat) (x : Option Usize) (hid : id < r.rows.val.length)
    (j : Nat) : (((r.rows.val.set id x)[j]?).getD none).map (·.val) =
      if j = id then x.map (·.val) else rowOf r j := by
  unfold rowOf
  rw [List.getElem?_set]
  by_cases h : j = id
  · subst h; simp [hid]
  · simp [Ne.symm h, h]

theorem ordAt_set (r : Rk) (i : Nat) (x : Usize) (hi : i < r.order.val.length) (j : Nat) :
    (((r.order.val.set i x)[j]?).map (·.val)).getD 0 = if j = i then x.val else ordAt r j := by
  unfold ordAt
  rw [List.getElem?_set]
  by_cases h : j = i
  · subst h; simp [hi]
  · simp [Ne.symm h, h]

theorem ordAt_eq (r : Rk) (i : Nat) (hi : i < r.order.val.length) :
    (r.order.val[i]).val = ordAt r i := by
  simp [ordAt, List.getElem?_eq_getElem hi]

theorem rowOf_eq (r : Rk) (id : Nat) (hid : id < r.rows.val.length) :
    (r.rows.val[id]).map (·.val) = rowOf r id := by
  simp [rowOf, List.getElem?_eq_getElem hid]

theorem keyOf_eq (r : Rk) (id : Nat) (hid : id < r.times.val.length) :
    r.times.val[id] = keyOf r id := by
  simp [keyOf, List.getElem?_eq_getElem hid]

/-- The `Ranked` with rows `a` and `b` exchanged, as `exchange` leaves it. -/
def swapped (r : Rk) (a b first second : Usize) : Rk :=
  { r with
    order := (r.order.set a second).set b first
    rows := (r.rows.set second (some a)).set first (some b) }

/-- The rows after exchanging rows `a` and `b`. -/
theorem exchange_post (r : Rk) (n : Nat) (h : Links r n) (a b : Usize)
    (ha : a.val < r.len.val) (hb : b.val < r.len.val) (first second : Usize)
    (hf : first.val = ordAt r a.val) (hs : second.val = ordAt r b.val) :
    Links (swapped r a b first second) n ∧
      (∀ j, keyOf (swapped r a b first second) j = keyOf r j) ∧
      ks (swapped r a b first second) = sw (ks r) a.val b.val := by
  have hla := h.le
  have hrl := h.rows_len
  have hfa := h.fwd a.val ha
  have hfb := h.fwd b.val hb
  have hfa1 := hfa.1
  have hfb1 := hfb.1
  have hko : ∀ j, keyOf (swapped r a b first second) j = keyOf r j := fun _ => rfl
  have hord : ∀ j, ordAt (swapped r a b first second) j =
      if j = b.val then ordAt r a.val else if j = a.val then ordAt r b.val else ordAt r j := by
    intro j
    show ((((r.order.set a second).set b first).val[j]?).map (·.val)).getD 0 = _
    simp only [Slice.set_val_eq]
    rw [List.getElem?_set, List.getElem?_set]
    by_cases h1 : j = b.val
    · subst h1; simp [hf, show b.val < r.order.val.length by omega]
    · by_cases h2 : j = a.val
      · subst h2; simp [Ne.symm h1, hs, show a.val < r.order.val.length by omega]
        intro e; rw [e]
      · simp [Ne.symm h1, Ne.symm h2, h1, h2, ordAt]
  have hrow : ∀ id, rowOf (swapped r a b first second) id =
      if id = ordAt r a.val then some b.val
      else if id = ordAt r b.val then some a.val else rowOf r id := by
    intro id
    show ((((r.rows.set second (some a)).set first (some b)).val[id]?).getD none).map (·.val) = _
    simp only [Slice.set_val_eq]
    rw [List.getElem?_set, List.getElem?_set, hf, hs]
    by_cases h1 : id = ordAt r a.val
    · subst h1; simp [show ordAt r a.val < r.rows.val.length by omega]
    · by_cases h2 : id = ordAt r b.val
      · subst h2; simp [Ne.symm h1, h1, show ordAt r b.val < r.rows.val.length by omega]
      · simp [Ne.symm h1, Ne.symm h2, h1, h2, rowOf]
  have hab : ordAt r a.val = ordAt r b.val → a.val = b.val := fun e => h.inj ha hb e
  have hlinks : Links (swapped r a b first second) n :=
    { rows_len := by simp [swapped, hrl]
      times_len := h.times_len
      le := by simp [swapped]; omega
      cap := by have := h.cap; simpa [swapped] using this
      fwd := fun i hi => by
        have hi' : i < r.len.val := hi
        rw [hord]
        by_cases h1 : i = b.val
        · subst h1; rw [iteT rfl, hrow, iteT rfl]; exact ⟨hfa.1, rfl⟩
        · rw [iteF h1]
          by_cases h2 : i = a.val
          · subst h2
            rw [iteT rfl, hrow, iteF (fun e => h1 (hab (Eq.symm e))), iteT rfl]
            exact ⟨hfb.1, rfl⟩
          · rw [iteF h2, hrow, iteF (fun e => h2 (h.inj hi' ha e)),
              iteF (fun e => h1 (h.inj hi' hb e))]
            exact h.fwd i hi'
      bwd := fun id i e => by
        rw [hrow] at e
        show i < r.len.val ∧ _
        by_cases h1 : id = ordAt r a.val
        · rw [iteT h1] at e; cases e
          refine ⟨hb, ?_⟩
          rw [hord, iteT rfl, h1]
        · rw [iteF h1] at e
          by_cases h2 : id = ordAt r b.val
          · rw [iteT h2] at e; cases e
            refine ⟨ha, ?_⟩
            rw [hord]
            by_cases hab' : a.val = b.val
            · rw [iteT hab', h2, hab']
            · rw [iteF hab', iteT rfl, h2]
          · rw [iteF h2] at e
            obtain ⟨hi, ho⟩ := h.bwd id i e
            refine ⟨hi, ?_⟩
            rw [hord, iteF (fun e' => h2 (by rw [← ho, e'])),
              iteF (fun e' => h1 (by rw [← ho, e']))]
            exact ho
      keyed := fun id => by
        rw [hko, hrow]
        by_cases h1 : id = ordAt r a.val
        · rw [iteT h1, h1, h.keyed, hfa.2]; rfl
        · rw [iteF h1]
          by_cases h2 : id = ordAt r b.val
          · rw [iteT h2, h2, h.keyed, hfb.2]; rfl
          · rw [iteF h2]; exact h.keyed id
      outside := fun id hid => by
        rw [hrow, iteF (fun e => by have := hfa.1; omega),
          iteF (fun e => by have := hfb.1; omega)]
        exact h.outside id hid }
  refine ⟨hlinks, hko, ?_⟩
  apply list_ext_get (by rw [ks_length, length_sw, ks_length]; rfl)
  intro i
  rw [get_sw _ _ _ _ (by rw [ks_length]; exact ha) (by rw [ks_length]; exact hb)]
  rw [get_ks]
  show (if i < r.len.val then keyOf r (ordAt (swapped r a b first second) i) else none) = _
  rw [hord, get_ks, get_ks, get_ks, iteT ha, iteT hb]
  by_cases hi : i < r.len.val
  · rw [iteT hi, iteT hi]; split <;> (try split) <;> rfl
  · rw [iteF hi, iteF hi, iteF (by omega), iteF (by omega)]

/-- A heap of `len` rows but for row `a`, whose item may come out before its
parent or after its children; its children do not come out before its
parent. -/
structure HoleInv {T : Type} (lt : T → T → Bool) (rows : List (Option T)) (len a : Nat) : Prop where
  le : len ≤ rows.length
  full : ∀ i, i < len → (get rows i).isSome
  vacant : ∀ i, len ≤ i → get rows i = none
  order : ∀ i, i < len → 0 < i → i ≠ a → par i ≠ a → Ge lt rows i (par i)
  grand : 0 < a → ∀ c, c < len → 0 < c → par c = a → Ge lt rows c (par a)
  alt : a < len

/-- Postcondition of `Ranked::up_loop`. -/
structure UpLoopPost (n : Nat) (r r' : Rk) (at' : Usize) : Prop where
  links : Links r' n
  len_eq : r'.len = r.len
  keys_eq : ∀ j, keyOf r' j = keyOf r j
  down_inv : DownInv u128Lt (ks r') r.len.val at'.val
  at_lt : at'.val < r.len.val

theorem hole_step {T : Type} {lt : T → T → Bool} (o : Order lt) {rows : List (Option T)}
    {len a : Nat} (inv : HoleInv lt rows len a) (ha : 0 < a) (y : T)
    (hy : get rows (par a) = some y) :
    HoleInv lt (sw rows a (par a)) len (par a) := by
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
    rw [g, iteF (by omega), iteF (by omega)]
    exact inv.vacant i hi
  · intro i hi hi0 hip hpip
    rw [ge_iff, g, g, iteF hip, iteF hpip]
    by_cases hia : i = a
    · exact absurd (by rw [hia]) hpip
    · rw [iteF hia]
      by_cases hpa' : par i = a
      · rw [iteT hpa']
        exact inv.grand ha i hi hi0 hpa'
      · rw [iteF hpa']
        exact inv.order i hi hi0 hia hpa'
  · intro hp0 c hc hc0 hpc
    have hpp := par_lt (par a) hp0
    have hcp := par_lt c hc0
    rw [hpc] at hcp
    rw [ge_iff, g c, g (par (par a)), iteF (show par (par a) ≠ par a by omega),
      iteF (show par (par a) ≠ a by omega), iteF (show c ≠ par a by omega)]
    have hpar := inv.order (par a) (by omega) hp0 (by omega) (by omega)
    by_cases hca : c = a
    · rw [iteT hca]
      exact hpar
    · rw [iteF hca]
      intro u v hu hv
      have h1 := inv.order c hc hc0 hca (by omega) u y hu (by rw [hpc]; exact hy)
      exact o.ntrans u y v h1 (hpar y v hy hv)

theorem hole_done {T : Type} {lt : T → T → Bool} {rows : List (Option T)} {len a : Nat}
    (inv : HoleInv lt rows len a) (h : a = 0 ∨ Ge lt rows a (par a)) : DownInv lt rows len a := by
  refine
    { le := inv.le
      full := inv.full
      vacant := inv.vacant
      order := fun i hi hi0 hpi => ?_
      grand := inv.grand }
  by_cases hia : i = a
  · subst hia
    rcases h with h | h
    · omega
    · exact h
  · exact inv.order i hi hi0 hia hpi

/-- A heap with the item of row `a` replaced, and rows from `len'` on
dropped, is a heap but for row `a`. -/
theorem hole_of_change {T : Type} {lt : T → T → Bool} (o : Order lt)
    {rows rows' : List (Option T)} {len len' a : Nat} (h : Heap lt rows len) (hl : len' ≤ len)
    (hlen : len' ≤ rows'.length) (ha : a < len') (k : T)
    (hg : ∀ i, i < len' → get rows' i = if i = a then some k else get rows i)
    (hv : ∀ i, len' ≤ i → get rows' i = none) : HoleInv lt rows' len' a := by
  refine
    { le := hlen
      full := fun i hi => by
        rw [hg i hi]
        split
        · rfl
        · exact h.full i (by omega)
      vacant := hv
      order := fun i hi hi0 hia hpi => by
        have := par_lt i hi0
        rw [ge_iff, hg i hi, hg (par i) (by omega), iteF hia, iteF hpi]
        exact h.order i (by omega) hi0
      grand := fun ha0 c hc hc0 hpc => by
        have hpa := par_lt a ha0
        have hcp := par_lt c hc0
        rw [hpc] at hcp
        rw [ge_iff, hg c hc, hg (par a) (by omega), iteF (by omega), iteF (by omega)]
        intro u v hu hv'
        obtain ⟨w, hw⟩ := some_of_full h.full (show a < len by omega)
        have h1 := h.order c (by omega) hc0 u w hu (by rw [hpc]; exact hw)
        have h2 := h.order a (by omega) ha0 w v hw hv'
        exact o.ntrans u w v h1 h2
      alt := ha }

/-- A heap with one item added in row `len` is a heap but for that row. -/
theorem hole_of_push {T : Type} {lt : T → T → Bool} {rows rows' : List (Option T)} {len : Nat}
    (h : Heap lt rows len) (hlen : len + 1 ≤ rows'.length) (k : T)
    (hg : ∀ i, i < len + 1 → get rows' i = if i = len then some k else get rows i)
    (hv : ∀ i, len + 1 ≤ i → get rows' i = none) : HoleInv lt rows' (len + 1) len :=
  { le := hlen
    full := fun i hi => by
      rw [hg i hi]
      split
      · rfl
      · exact h.full i (by omega)
    vacant := hv
    order := fun i hi hi0 hia hpi => by
      have := par_lt i hi0
      rw [ge_iff, hg i hi, hg (par i) (by omega), iteF hia, iteF (by omega)]
      exact h.order i (by omega) hi0
    grand := fun _ c hc hc0 hpc => by
      have := par_eq c len hpc hc0
      omega
    alt := by omega }

#print axioms u128_order

end NetRanked
