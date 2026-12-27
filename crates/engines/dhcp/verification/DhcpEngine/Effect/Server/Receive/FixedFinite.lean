import DhcpEngine.Effect.Server.Receive.Free

/-! # `receive::fixed_finite`, the one place proofs read it

`fixed_finite c2 b`: the finite T2 the reply carries that the server does
not pick, when it carries one (`free`): its seconds; none otherwise.

Form: straight-line. `fixed_finite_eq` is its equation lemma, with the
answer `fixedFiniteOf c2 b`. It is the only proof that unfolds
`receive::fixed_finite`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

/-- What `fixed_finite` answers. -/
def fixedFiniteOf (c2 : Bool) (b : server.select.Timer) : Option U32 :=
  if c2 = true then
    (if freeB b = true then none
     else match b.value with
       | some (.Seconds y) => some y
       | _ => none)
  else none

/-- The effect lemma of `receive::fixed_finite`. -/
theorem fixed_finite_eq (c2 : Bool) (b : server.select.Timer) :
    server.receive.fixed_finite c2 b = ok (fixedFiniteOf c2 b) := by
  unfold server.receive.fixed_finite fixedFiniteOf
  cases c2 with
  | false => rfl
  | true =>
    simp only [↓reduceIte, free_eq, bind_ok]
    rcases b with ⟨v, s, q⟩
    cases s <;> rcases v with _ | (y | _) <;> rfl

end DhcpServerRecv
