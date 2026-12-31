import NetProofs.Acceptance.Heap
import NetProofs.Lemmas.FiniteVec

/-! # A vector of octets that owns one block

It owns a block with as many places as it has octets. `Owns` goes by the value, and by its type only as far as Lean can
tell two types apart. It cannot tell most of them apart, so the proof goes by what is owned: a pair, a row, a
queue and a link own at least two blocks, and there are more rooms for octets than vectors of them. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace NetAccept

/-- Whatever owns blocks owns one at least. -/
theorem Owns.some {X : Type} {x : X} {a : Multiset (Type × Usize)} (owns : Owns x a) : 0 < a.card := by
  induction owns <;> simp <;> omega

/-- What owns one block and no more is a vector of its length, or a room. -/
theorem Owns.one {X T : Type} {x : X} {n : Usize} {a : Multiset (Type × Usize)} (owns : Owns x a)
    (one : a = {(T, n)}) :
    (∃ v : alloc.vec.Vec T, v.len = n ∧ HEq x v) ∨ ∃ A, X = fictionet_block.room.Room T A := by
  have card := congrArg Multiset.card one
  cases owns with
  | block _ block =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using one
    exact .inl ⟨block, rfl, .rfl⟩
  | @table _ table =>
    cases Multiset.mem_singleton.mp (one ▸ Multiset.mem_cons_self _ _)
    exact .inl ⟨table, rfl, .rfl⟩
  | room =>
    cases Multiset.mem_singleton.mp (one ▸ Multiset.mem_cons_self _ _)
    exact .inr ⟨_, rfl⟩
  | pair left right | queue left right | udpRow left right | tcpRow left right | memory left right =>
    have := left.some
    have := right.some
    simp at card
    omega
  | link | ip => simp at card
  | boxed _ _ _ more =>
    simp at card
    simp [card] at more

/-- Every vector is a room without places, and there are rooms with one. -/
private theorem room_ne_vec {A : Type} : alloc.vec.Vec U8 ≠ fictionet_block.room.Room U8 A := by
  intro same
  let bare (v : alloc.vec.Vec U8) : alloc.vec.Vec U8 := cast same.symm (⟨v, 0#usize⟩ : fictionet_block.room.Room U8 A)
  have injective : Function.Injective bare := fun v w is => by simpa [bare] using is
  obtain ⟨v, is⟩ := Finite.surjective_of_injective injective (cast same.symm ⟨.new U8, 1#usize⟩)
  simp [bare] at is

theorem Owns.octets {v : alloc.vec.Vec U8} {n : Usize} (owns : Owns v {(U8, n)}) : v.len = n := by
  rcases owns.one rfl with ⟨w, len, is⟩ | ⟨A, is⟩
  · exact eq_of_heq is ▸ len
  · exact absurd is room_ne_vec

end NetAccept
