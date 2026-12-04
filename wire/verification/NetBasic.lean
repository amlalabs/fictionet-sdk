module

public import Aeneas

@[expose] public section

/-! # Small facts the network proofs share

The proofs read the network over memory given as slices, each read and
written in place: `asRef` and `asMut` are a slice's own view of itself, as
for a boxed slice in Rust. -/

open Aeneas Aeneas.Std Result

namespace NetBasic

theorem iteT {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem iteF {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

/-- A slice read in place. -/
def asRef (T : Type) : core.convert.AsRef (Slice T) (Slice T) where
  as_ref s := ok s

/-- A slice written in place. -/
def asMut (T : Type) : core.convert.AsMut (Slice T) (Slice T) where
  as_mut s := ok (s, fun x => x)

@[simp] theorem asRef_ok {T : Type} (s : Slice T) : (asRef T).as_ref s = ok s := rfl

@[simp] theorem asMut_ok {T : Type} (s : Slice T) : (asMut T).as_mut s = ok (s, fun x => x) := rfl

/-- Reading a row in place, inside the slice. -/
theorem index_mut_eq {T : Type} (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_mut_usize v i = ok (v.val[i.val], Slice.set v i) := by
  simp [Slice.index_mut_usize, Slice.index_usize, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem h]

end NetBasic
