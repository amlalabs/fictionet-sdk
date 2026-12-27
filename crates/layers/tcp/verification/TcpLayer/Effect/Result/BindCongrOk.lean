import Library

/-! # Two binds of one call that agree on every value it answers

`bind_congr_of_ok` is for an equation over a whole `Result`, failures
included, whose two sides run the same call first: the rests only have to
agree on a value the call answered.
-/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace TcpEffect

/-- Two binds of the same call are equal when their rests agree on every
value the call answers. -/
theorem bind_congr_of_ok {α β : Type _} (x : Result α) (f g : α → Result β)
    (h : ∀ a, x = ok a → f a = g a) :
    Aeneas.Std.bind x f = Aeneas.Std.bind x g := by
  cases x with
  | ret a =>
    simp only [bind_ok]
    exact h a rfl
  | vis i k =>
    cases i with
    | fail err =>
      simp only [bind_vis]
      congr 1
      funext e
      cases e
  | div =>
    simp only [bind_div]

end TcpEffect
