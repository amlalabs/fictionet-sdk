import FictionetEngineDhcp

/-! # `receive::free`, the one place proofs read it

`free t`: the server picks the value of timer `t`: no rule selects one, and
its candidate is the server's computed timer.

Form: a `Bool` check. `free_eq` is its equation lemma, with the answer
`freeB t`. It is the only proof that unfolds `receive::free`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

/-- The server picks the value of timer `t`. -/
def freeB (t : server.select.Timer) : Bool := !t.selected && t.value.isSome

/-- The effect lemma of `receive::free`. -/
theorem free_eq (t : server.select.Timer) : server.receive.free t = ok (freeB t) := by
  unfold server.receive.free
  rcases t with ⟨v, s, q⟩
  cases s <;> cases v <;> rfl

end DhcpServerRecv
