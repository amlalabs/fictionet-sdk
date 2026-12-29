import Aeneas

/-! # Reading and building `Result` binds and scalar steps

The small facts every effect proof uses: a bind that answered `ok`, and the
`U64`/`Usize` additions and subtractions the translated code makes, both
ways (`*_iff`), so an effect lemma states a value by what it is, not by the
step that made it. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace DhcpEffect

theorem bind_eq_ok {α β : Type _} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]

theorem ok_inj {α : Type _} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  rw [Result.ok.injEq] at h; exact h

theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem add_val {ty : UScalarTy} {x y z : UScalar ty} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h, Result.match.ok] at this
  exact this.2.1

theorem sub_val {ty : UScalarTy} {x y z : UScalar ty} (h : x - y = ok z) :
    x.val = z.val + y.val := by
  have := UScalar.sub_equiv x y
  rw [h, Result.match.ok] at this
  exact this.2.1

theorem u64_add_iff (x y z : U64) : x + y = ok z ↔ z.val = x.val + y.val := by
  constructor
  · exact add_val
  · intro e
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (U64.add_spec (x := x) (y := y) (by scalar_tac))
    rw [hw, UScalar.eq_of_val_eq (show w.val = z.val by omega)]

theorem usize_add_iff (x y z : Usize) : x + y = ok z ↔ z.val = x.val + y.val := by
  constructor
  · exact add_val
  · intro e
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (Usize.add_spec (x := x) (y := y) (by scalar_tac))
    rw [hw, UScalar.eq_of_val_eq (show w.val = z.val by omega)]

theorem u64_sub_iff (x y z : U64) : x - y = ok z ↔ x.val = z.val + y.val := by
  constructor
  · exact sub_val
  · intro e
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (U64.sub_spec (x := x) (y := y) (by omega))
    rw [hw, UScalar.eq_of_val_eq (show w.val = z.val by omega)]

theorem u64_add_ok (x y : U64) (h : x.val + y.val ≤ U64.max) :
    ∃ z : U64, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (U64.add_spec (x := x) (y := y) h)

/-- A place in a slice that `Slice.index_usize` reads. -/
theorem index_ok {T : Type} {s : Slice T} {i : Usize} {x : T} (run : Slice.index_usize s i = ok x) :
    s.val[i.val]? = some x := by
  unfold Slice.index_usize at run
  split at run
  · simp at run
  · next at_ => rw [← ok_inj run]; exact at_

end DhcpEffect
