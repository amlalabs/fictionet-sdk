import FictionetEngineDhcp

/-! # `receive::carried`, the one place proofs read it

`carried c t`: the value a reply carries for timer `t`, its candidate when
the choice `c` carries it, none otherwise.

Form: straight-line. `carried_eq` is its equation lemma, with the answer
`pickT c t.value`. It is the only proof that unfolds `receive::carried`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

/-- The timer a choice carries: the candidate's value when chosen. -/
def pickT (c : Bool) (v : Option Duration) : Option Duration := if c = true then v else none

/-- The effect lemma of `receive::carried`. -/
theorem carried_eq (c : Bool) (t : server.select.Timer) :
    server.receive.carried c t = ok (pickT c t.value) := by
  unfold server.receive.carried pickT
  cases c <;> rfl

end DhcpServerRecv
