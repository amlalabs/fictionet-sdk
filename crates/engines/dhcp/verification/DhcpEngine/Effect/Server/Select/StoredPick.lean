import DhcpEngine.Lemmas.Server.Lib

/-! # `select::stored_pick`, the one place proofs read it

`stored_pick params code`: the binding's parameter of `code` (`param_of`),
as a start and a length in its octets, or nothing.

Form: straight-line (one outcome). `stored_pick_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerSelect

/-- The effect lemma of `select::stored_pick`, through `param_of`'s answer. -/
theorem stored_pick_eq (prm : server.Params) (code : U8) (o : Option (Usize × Usize))
    (h : server.table.param_of prm code = ok o) :
    server.select.stored_pick prm code =
      ok (o.elim .Nothing (fun p => .Stored p.1 p.2)) := by
  unfold server.select.stored_pick
  rw [h, bind_ok]
  rcases o with _ | ⟨s, l⟩ <;> rfl

end DhcpServerSelect
