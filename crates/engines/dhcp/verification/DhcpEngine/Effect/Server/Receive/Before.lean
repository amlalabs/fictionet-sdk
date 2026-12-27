import FictionetEngineDhcp

/-! # `receive::before`, the one place proofs read it

`before a b`: time `a` comes strictly before time `b`, where `none` is a
time that never comes: never is before nothing, and every time is before
never.

Form: straight-line. `before_eq` is its equation lemma, with the answer
`beforeN` on the times' values. It is the only proof that unfolds
`receive::before`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

/-- `a` strictly before `b`, `none` being never. -/
def beforeN : Option Nat → Option Nat → Bool
  | none, _ => false
  | some _, none => true
  | some x, some y => decide (x < y)

/-- The effect lemma of `receive::before`. -/
theorem before_eq (a b : Option U64) :
    server.receive.before a b = ok (beforeN (a.map UScalar.val) (b.map UScalar.val)) := by
  unfold server.receive.before
  cases a with
  | none => rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      simp only [Option.map_some, beforeN, Result.ok.injEq]
      all_goals rfl

end DhcpServerRecv
