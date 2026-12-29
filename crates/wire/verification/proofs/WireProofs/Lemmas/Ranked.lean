module

public import FictionetCore
public import FictionetWire
public import WireProofs.Lemmas.Basic
public import WireProofs.Lemmas.Heap

@[expose] public section

/-! # The ranking of the links

The heap in `crates/wire/src/rank.rs` lives in the links themselves: each
link's `rank` holds its own first due time and heap row, and the port of the
link in the heap row of its index. This file reads that heap off the list of
ranks: `keyOf`, `rowOf`, `ordAt` and `ks`, what makes it a heap (`RInv`), and
what a rank written by the code does to each of them. The heap steps are
those of `WireProofs.Lemmas.Heap`, with one row whose key changed
(`HoleInv`). The translated functions are in `WireProofs.Effect.Ranked`.
-/

open Aeneas Aeneas.Std
open fictionet_core NetBasic NetHeap

namespace NetRanked

abbrev Rank := fictionet_wire.rank.Rank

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

/-- The first due time of the link at port `id`, if it has one. -/
def keyOf (rs : List Rank) (id : Nat) : Option U128 := rs[id]?.bind (·.time)

/-- The heap row of the link at port `id`, if it has one. -/
def rowOf (rs : List Rank) (id : Nat) : Option Nat := rs[id]?.bind (·.row.map (·.val))

/-- The port in heap row `i`. -/
def ordAt (rs : List Rank) (i : Nat) : Nat := (rs[i]?.map (·.port.val)).getD 0

/-- The keys of the heap's rows, row by row. -/
def ks (rs : List Rank) (len : Nat) : List (Option U128) :=
  (List.range len).map (fun i => keyOf rs (ordAt rs i))

theorem ks_length (rs : List Rank) (len : Nat) : (ks rs len).length = len := by simp [ks]

theorem get_ks (rs : List Rank) (len i : Nat) :
    get (ks rs len) i = if i < len then keyOf rs (ordAt rs i) else none := by
  unfold NetHeap.get ks
  split <;> rename_i h <;> simp [h]

theorem list_ext_get {T : Type} {u v : List (Option T)} (hl : u.length = v.length)
    (h : ∀ i, get u i = get v i) : u = v := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i
  rwa [get_eq _ _ h1, get_eq _ _ h2] at this

/-- The heap's rows, the ports' rows and the keys agree: each row's port has
that row, each port with a row is in it, and a port has a key exactly when it
has a row. -/
structure Ranks (rs : List Rank) (len : Nat) : Prop where
  fwd : ∀ i, i < len → rowOf rs (ordAt rs i) = some i
  bwd : ∀ id i, rowOf rs id = some i → i < len ∧ ordAt rs i = id
  keyed : ∀ id, (keyOf rs id).isSome = (rowOf rs id).isSome

/-- The ranks keep the ports with a key in a heap by `lt`. -/
structure RInv (lt : U128 → U128 → Bool) (rs : List Rank) (len : Nat) : Prop where
  ranks : Ranks rs len
  heap : Heap lt (ks rs len) len

theorem rowOf_lt {rs : List Rank} {id i : Nat} (h : rowOf rs id = some i) : id < rs.length := by
  by_contra hge
  simp [rowOf, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h

/-- No port without a link has a key. -/
theorem keyOf_out {rs : List Rank} {id : Nat} (h : rs.length ≤ id) : keyOf rs id = none := by
  simp [keyOf, List.getElem?_eq_none h]

theorem Ranks.lt {rs : List Rank} {len i : Nat} (h : Ranks rs len) (hi : i < len) :
    ordAt rs i < rs.length := rowOf_lt (h.fwd i hi)

theorem Ranks.inj {rs : List Rank} {len i j : Nat} (h : Ranks rs len) (hi : i < len)
    (hj : j < len) (e : ordAt rs i = ordAt rs j) : i = j := by
  have a := h.fwd i hi
  rw [e, h.fwd j hj] at a
  cases a; rfl

theorem Ranks.key {rs : List Rank} {len i : Nat} (h : Ranks rs len) (hi : i < len) :
    ∃ k, keyOf rs (ordAt rs i) = some k := by
  have := h.keyed (ordAt rs i)
  rw [h.fwd i hi] at this
  exact Option.isSome_iff_exists.mp this

/-- A port with no row leaves room in the heap for it. -/
theorem Ranks.len_lt {rs : List Rank} {len id : Nat} (h : Ranks rs len) (hid : id < rs.length)
    (hno : rowOf rs id = none) : len < rs.length := by
  have hnd : ((List.range len).map (ordAt rs)).Nodup :=
    (List.nodup_map_iff_inj_on List.nodup_range).mpr fun i hi j hj e =>
      h.inj (List.mem_range.mp hi) (List.mem_range.mp hj) e
  have hsub : (List.range len).map (ordAt rs) ⊆ (List.range rs.length).erase id := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi := List.mem_range.mp hi
    refine (List.mem_erase_of_ne fun e => ?_).mpr (List.mem_range.mpr (h.lt hi))
    have := h.fwd i hi
    rw [e, hno] at this
    cases this
  have := (List.subperm_of_subset hnd hsub).length_le
  rw [List.length_map, List.length_range, List.length_erase_of_mem (by simp [hid]),
    List.length_range] at this
  omega

/-- The heap holds at most one row per port. -/
theorem Ranks.len_le {rs : List Rank} {len : Nat} (h : Ranks rs len) : len ≤ rs.length := by
  have hnd : ((List.range len).map (ordAt rs)).Nodup :=
    (List.nodup_map_iff_inj_on List.nodup_range).mpr fun i hi j hj e =>
      h.inj (List.mem_range.mp hi) (List.mem_range.mp hj) e
  have hsub : (List.range len).map (ordAt rs) ⊆ List.range rs.length := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (h.lt (List.mem_range.mp hi))
  simpa using (List.subperm_of_subset hnd hsub).length_le

/-! ## What a written rank changes -/

/-- The link at `port` put in heap row `row`, as `place` writes it. -/
def placed (rs : List Rank) (port row : Usize) : List Rank :=
  (rs.modify row.val ({ · with port := port })).modify port.val ({ · with row := some row })

/-- The link at `port` given the key `time`. -/
def timed (rs : List Rank) (port : Nat) (time : Option U128) : List Rank :=
  rs.modify port ({ · with time := time })

/-- The link at `port` taken out of the heap. -/
def cleared (rs : List Rank) (port : Nat) : List Rank :=
  rs.modify port ({ · with row := none, time := none })

theorem length_placed (rs : List Rank) (port row : Usize) :
    (placed rs port row).length = rs.length := by simp [placed]

theorem keyOf_placed (rs : List Rank) (port row : Usize) (j : Nat) :
    keyOf (placed rs port row) j = keyOf rs j := by
  simp only [keyOf, placed, List.getElem?_modify]
  cases rs[j]? <;> grind

theorem rowOf_placed (rs : List Rank) (port row : Usize) (h : port.val < rs.length) (j : Nat) :
    rowOf (placed rs port row) j = if j = port.val then some row.val else rowOf rs j := by
  simp only [rowOf, placed, List.getElem?_modify]
  grind

theorem ordAt_placed (rs : List Rank) (port row : Usize) (h : row.val < rs.length) (j : Nat) :
    ordAt (placed rs port row) j = if j = row.val then port.val else ordAt rs j := by
  simp only [ordAt, placed, List.getElem?_modify]
  grind

theorem keyOf_timed (rs : List Rank) (port : Nat) (time : Option U128) (h : port < rs.length)
    (j : Nat) : keyOf (timed rs port time) j = if j = port then time else keyOf rs j := by
  simp only [keyOf, timed, List.getElem?_modify]
  grind

theorem rowOf_timed (rs : List Rank) (port : Nat) (time : Option U128) (j : Nat) :
    rowOf (timed rs port time) j = rowOf rs j := by
  simp only [rowOf, timed, List.getElem?_modify]
  grind

theorem ordAt_timed (rs : List Rank) (port : Nat) (time : Option U128) (j : Nat) :
    ordAt (timed rs port time) j = ordAt rs j := by
  simp only [ordAt, timed, List.getElem?_modify]
  grind

theorem keyOf_cleared (rs : List Rank) (port j : Nat) :
    keyOf (cleared rs port) j = if j = port then none else keyOf rs j := by
  simp only [keyOf, cleared, List.getElem?_modify]
  grind

theorem rowOf_cleared (rs : List Rank) (port j : Nat) :
    rowOf (cleared rs port) j = if j = port then none else rowOf rs j := by
  simp only [rowOf, cleared, List.getElem?_modify]
  grind

theorem ordAt_cleared (rs : List Rank) (port j : Nat) :
    ordAt (cleared rs port) j = ordAt rs j := by
  simp only [ordAt, cleared, List.getElem?_modify]
  grind

/-- The ranks after heap rows `a` and `b` are exchanged, as `exchange`
leaves them; `first` and `second` are the ports the rows held. -/
def swapped (rs : List Rank) (a b first second : Usize) : List Rank :=
  placed (placed rs second a) first b

/-- Exchanging rows `a` and `b` swaps their keys and keeps every port's. -/
theorem exchange_post (rs : List Rank) (len : Nat) (h : Ranks rs len) (a b : Usize)
    (ha : a.val < len) (hb : b.val < len) (first second : Usize)
    (hf : first.val = ordAt rs a.val) (hs : second.val = ordAt rs b.val) :
    Ranks (swapped rs a b first second) len ∧
      (∀ j, keyOf (swapped rs a b first second) j = keyOf rs j) ∧
      ks (swapped rs a b first second) len = sw (ks rs len) a.val b.val := by
  have hle := h.len_le
  have hfl := h.lt ha
  have hsl := h.lt hb
  have hkey : ∀ j, keyOf (swapped rs a b first second) j = keyOf rs j := fun j => by
    rw [swapped, keyOf_placed, keyOf_placed]
  have hrow : ∀ j, rowOf (swapped rs a b first second) j =
      if j = ordAt rs a.val then some b.val
      else if j = ordAt rs b.val then some a.val else rowOf rs j := fun j => by
    rw [swapped, rowOf_placed _ _ _ (by rw [length_placed]; omega), rowOf_placed _ _ _ (by omega),
      hf, hs]
  have hord : ∀ j, ordAt (swapped rs a b first second) j =
      if j = b.val then ordAt rs a.val else if j = a.val then ordAt rs b.val else ordAt rs j :=
    fun j => by
      rw [swapped, ordAt_placed _ _ _ (by rw [length_placed]; omega), ordAt_placed _ _ _ (by omega),
        hf, hs]
  have inj := @h.inj
  have fwd := h.fwd
  have bwd := h.bwd
  have keyed := h.keyed
  refine ⟨{ fwd := by grind, bwd := by grind, keyed := by grind }, hkey, ?_⟩
  apply list_ext_get (by rw [ks_length, length_sw, ks_length])
  intro i
  rw [get_sw _ _ _ _ (by rw [ks_length]; exact ha) (by rw [ks_length]; exact hb)]
  simp only [get_ks, hkey, hord]
  grind

/-! ## One row whose key changed -/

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

end NetRanked
