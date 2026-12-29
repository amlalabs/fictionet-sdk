module

public import WireProofs.Lemmas.Ranked

@[expose] public section

/-! # One link's key set or taken away

What `set` and `clear` of `crates/wire/src/rank.rs` write before they move a
row to its place: the ranks agree again, and the heap is one but for the row
whose key changed.
-/

open Aeneas Aeneas.Std
open fictionet_core NetBasic NetHeap

namespace NetRanked

/-- A port with no row, given a key and the heap's next row. -/
theorem push_post {rs : List Rank} {len : Nat} (h : RInv u128Lt rs len) (port row len1 : Usize)
    (hp : port.val < rs.length) (hno : rowOf rs port.val = none) (hr : row.val = len)
    (hl : len1.val = len + 1) (time : U128) :
    let rs1 := placed (timed rs port.val (some time)) port row
    Ranks rs1 len1.val ∧ HoleInv u128Lt (ks rs1 len1.val) len1.val row.val := by
  intro rs1
  have hlt := h.ranks.len_lt hp hno
  have hkey : ∀ j, keyOf rs1 j = if j = port.val then some time else keyOf rs j := fun j => by
    rw [keyOf_placed, keyOf_timed _ _ _ hp]
  have hrow : ∀ j, rowOf rs1 j = if j = port.val then some len else rowOf rs j := fun j => by
    rw [rowOf_placed _ _ _ (by simpa [timed] using hp), rowOf_timed, hr]
  have hord : ∀ j, ordAt rs1 j = if j = len then port.val else ordAt rs j := fun j => by
    rw [ordAt_placed _ _ _ (by simp [timed]; omega), ordAt_timed, hr]
  have fwd := h.ranks.fwd
  have bwd := h.ranks.bwd
  have keyed := h.ranks.keyed
  refine ⟨{ fwd := by grind, bwd := by grind, keyed := by grind }, ?_⟩
  rw [hl, hr]
  refine hole_of_push h.heap (by rw [ks_length]) time (fun i hi => ?_) (fun i hi => ?_)
  · simp only [get_ks, hkey, hord]
    grind
  · rw [get_ks, iteF (by omega)]

/-- A port with a row, given another key. -/
theorem change_post {rs : List Rank} {len : Nat} (h : RInv u128Lt rs len) (port row : Nat)
    (hat : rowOf rs port = some row) (time : U128) :
    let rs1 := timed rs port (some time)
    Ranks rs1 len ∧ HoleInv u128Lt (ks rs1 len) len row := by
  intro rs1
  have hkey : ∀ j, keyOf rs1 j = if j = port then some time else keyOf rs j :=
    keyOf_timed _ _ _ (rowOf_lt hat)
  have hrow : ∀ j, rowOf rs1 j = rowOf rs j := rowOf_timed _ _ _
  have hord : ∀ j, ordAt rs1 j = ordAt rs j := ordAt_timed _ _ _
  have fwd := h.ranks.fwd
  have bwd := h.ranks.bwd
  have keyed := h.ranks.keyed
  refine ⟨{ fwd := by grind, bwd := by grind, keyed := by grind }, ?_⟩
  refine hole_of_change u128_order h.heap (le_refl _) (by rw [ks_length]) (bwd _ _ hat).1 time
    (fun i hi => ?_) (fun i hi => ?_)
  · simp only [get_ks, hkey, hord]
    grind
  · rw [get_ks, iteF (by omega)]

/-- The port in the heap's last row, taken out. -/
theorem pop_post {rs : List Rank} {len : Nat} (h : RInv u128Lt rs len) (port last : Nat)
    (hat : rowOf rs port = some last) (hl : last = len - 1) :
    RInv u128Lt (cleared rs port) last := by
  have hkey := keyOf_cleared rs port
  have hrow := rowOf_cleared rs port
  have hord := ordAt_cleared rs port
  have fwd := h.ranks.fwd
  have bwd := h.ranks.bwd
  have keyed := h.ranks.keyed
  have hks : ∀ i, get (ks (cleared rs port) last) i =
      if i < last then get (ks rs len) i else none := fun i => by
    simp only [get_ks, hkey, hord]
    grind
  refine
    { ranks := { fwd := by grind, bwd := by grind, keyed := by grind }
      heap :=
        { le := by rw [ks_length]
          full := fun i hi => by rw [hks, iteT hi]; exact h.heap.full i (by omega)
          vacant := fun i hi => by rw [hks, iteF (by omega)]
          order := fun i hi hi0 => by
            have := par_lt i hi0
            rw [ge_iff, hks, hks, iteT hi, iteT (by omega)]
            exact h.heap.order i (by omega) hi0 } }

/-- A port in another row, taken out, and the port of the last row put in
its row. -/
theorem fill_post {rs : List Rank} {len : Nat} (h : RInv u128Lt rs len) (port last : Nat)
    (moved row : Usize) (hat : rowOf rs port = some row.val) (hl : last = len - 1)
    (hne : row.val ≠ last) (hm : moved.val = ordAt rs last) :
    let rs1 := placed (cleared rs port) moved row
    Ranks rs1 last ∧ HoleInv u128Lt (ks rs1 last) last row.val := by
  intro rs1
  have fwd := h.ranks.fwd
  have bwd := h.ranks.bwd
  have keyed := h.ranks.keyed
  obtain ⟨hrl, hrp⟩ := bwd _ _ hat
  have hle := h.ranks.len_le
  have hml := h.ranks.lt (show last < len by omega)
  have hkey : ∀ j, keyOf rs1 j = if j = port then none else keyOf rs j := fun j => by
    rw [keyOf_placed, keyOf_cleared]
  have hrow : ∀ j, rowOf rs1 j = if j = moved.val then some row.val
      else if j = port then none else rowOf rs j := fun j => by
    rw [rowOf_placed _ _ _ (by simp [cleared]; omega), rowOf_cleared]
  have hord : ∀ j, ordAt rs1 j = if j = row.val then moved.val else ordAt rs j := fun j => by
    rw [ordAt_placed _ _ _ (by simp [cleared]; omega), ordAt_cleared]
  refine ⟨{ fwd := by grind, bwd := by grind, keyed := by grind }, ?_⟩
  obtain ⟨k, hk⟩ := h.ranks.key (show last < len by omega)
  refine hole_of_change u128_order h.heap (by omega) (by rw [ks_length]) (by omega) k
    (fun i hi => ?_) (fun i hi => ?_)
  · simp only [get_ks, hkey, hord]
    grind
  · rw [get_ks, iteF (by omega)]

end NetRanked
