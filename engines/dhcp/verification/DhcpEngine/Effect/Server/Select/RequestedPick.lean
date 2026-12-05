import DhcpEngine.Effect.Server.Select.Or

/-! # `select::requested_pick`, the one place proofs read it

`requested_pick ctx code`: the choice for a requested code, the first of
the client's, the class's, the subnet's, the binding's and the explicit
value, else the Host Requirements default (`orPick` of the six picks).

Form: straight-line (one outcome). `requested_pick_eq` is its equation
lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerChoice

set_option autoImplicit false

namespace DhcpServerSelect

/-- The effect lemma of `select::requested_pick`, through the six picks'
answers. -/
theorem requested_pick_eq (ctx : server.select.Context) (code : U8)
    (a1 a2 a3 a4 a5 a6 : server.select.Pick)
    (h1 : server.select.client_pick ctx.config ctx.pool ctx.key code = ok a1)
    (h2 : server.select.class_pick ctx.config ctx.request ctx.joined code = ok a2)
    (h3 : server.select.subnet_pick ctx.config ctx.pool code = ok a3)
    (h4 : server.select.stored_pick ctx.binding code = ok a4)
    (h5 : server.select.explicit_pick ctx.config code = ok a5)
    (h6 : server.select.default_pick ctx.config ctx.pool code = ok a6) :
    server.select.requested_pick ctx code =
      ok (orPick a1 (orPick a2 (orPick a3 (orPick a4 (orPick a5 a6))))) := by
  unfold server.select.requested_pick
  simp only [h1, h2, h3, h4, h5, h6, or_spec, bind_ok]

end DhcpServerSelect
