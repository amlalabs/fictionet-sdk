import DhcpEngine.Effect.Server.Select.Or

/-! # `select::later_pick`, the one place proofs read it

`later_pick ctx code`: the choice for a code not requested, the first of
the binding's value unless it is the Host Requirements default, the
client's, the class's, and the subnet's unless it is the default (`orPick`
of the picks, `differs`).

Form: straight-line (one outcome). `later_pick_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerChoice

set_option autoImplicit false

namespace DhcpServerSelect

/-- The effect lemma of `select::later_pick`, through the picks' answers. -/
theorem later_pick_eq (ctx : server.select.Context) (code : U8)
    (a4 d4 a1 a2 a3 d3 : server.select.Pick)
    (h4 : server.select.stored_pick ctx.binding code = ok a4)
    (hd4 : server.select.differs ctx a4 code = ok d4)
    (h1 : server.select.client_pick ctx.config ctx.pool ctx.key code = ok a1)
    (h2 : server.select.class_pick ctx.config ctx.request ctx.joined code = ok a2)
    (h3 : server.select.subnet_pick ctx.config ctx.pool code = ok a3)
    (hd3 : server.select.differs ctx a3 code = ok d3) :
    server.select.later_pick ctx code = ok (orPick d4 (orPick a1 (orPick a2 d3))) := by
  unfold server.select.later_pick
  simp only [h4, hd4, h1, h2, h3, hd3, or_spec, bind_ok]

end DhcpServerSelect
