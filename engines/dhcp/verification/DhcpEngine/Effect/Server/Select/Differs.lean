import DhcpEngine.Lemmas.Server.Lib

/-! # `select::differs`, the one place proofs read it

`differs ctx pick code`: the pick, or nothing when it holds the Host
Requirements default of `code` (`default_pick`, `is_default`).

Form: straight-line (one outcome). `differs_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerSelect

/-- The effect lemma of `select::differs`, through the answers of
`default_pick` and `is_default`. -/
theorem differs_eq (ctx : server.select.Context) (pk : server.select.Pick) (code : U8)
    (d : server.select.Pick) (b : Bool)
    (hd : server.select.default_pick ctx.config ctx.pool code = ok d)
    (hb : server.select.is_default ctx pk d = ok b) :
    server.select.differs ctx pk code = ok (if b then .Nothing else pk) := by
  unfold server.select.differs
  rw [hd, bind_ok, hb, bind_ok]
  cases b <;> rfl

end DhcpServerSelect
