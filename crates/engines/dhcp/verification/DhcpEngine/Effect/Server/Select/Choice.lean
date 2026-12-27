import DhcpEngine.Lemmas.Server.Lib

/-! # `select::choice`, the one place proofs read it

`choice ctx code`: `requested_pick` when the request asks for the code
(`Request::requests`), else `later_pick`.

Form: straight-line (one outcome). `choice_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerSelect

/-- The effect lemma of `select::choice`, through `requests`' answer. -/
theorem choice_eq (ctx : server.select.Context) (code : U8) (b : Bool)
    (h : server.request.Request.requests ctx.request ctx.joined code = ok b) :
    server.select.choice ctx code =
      if b then server.select.requested_pick ctx code else server.select.later_pick ctx code := by
  unfold server.select.choice
  rw [h, bind_ok]

end DhcpServerSelect
