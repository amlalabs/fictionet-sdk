import StackProofs.Acceptance.Program

/-! # What a field of the ledger holds after a write for one socket (`put`) -/

set_option autoImplicit false

namespace StackAccept

variable {A B : Type} {f told : A → B} {a x : A} {v : B}

theorem put_here (f : A → B) (a : A) (b : B) : put f a b a = b := ite_eq_left rfl

theorem put_put (f : A → B) (a : A) (b c : B) : put (put f a b) a c = put f a c := by
  funext; simp only [put]; split <;> rfl

theorem put_same (f : A → B) (a : A) : put f a (f a) = f := by
  funext x; unfold put; split <;> simp_all

theorem read_of_put (is : told = put f a v) : (x = a → told x = v) ∧ (x ≠ a → told x = f x) := by
  subst is
  unfold put
  exact ⟨fun same => ite_eq_left same, fun other => ite_eq_right other⟩

end StackAccept
