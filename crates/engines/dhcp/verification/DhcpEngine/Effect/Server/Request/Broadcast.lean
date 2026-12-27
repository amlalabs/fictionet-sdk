import FictionetEngineDhcp

/-! # `request::Request::broadcast`, the one place proofs read it

`Request::broadcast`: the request's BROADCAST bit.

Form: straight-line (one outcome). `broadcast_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerReply


/-- The effect lemma of `request::Request::broadcast`. -/
theorem broadcast_eq (r : server.request.Request) :
    server.request.Request.broadcast r = ok (decide (r.header.flags ≥ 32768#u16)) := by
  unfold server.request.Request.broadcast
  rfl

end DhcpServerReply
