import DhcpEngine.Effect.Server.Request.AddressValid

/-! # `request::Request::request_address`, the one place proofs read it

`request_address request`: the address the client asks for: 'ciaddr' when
set, else the requested address option (`Address::valid`).

Form: straight-line (one outcome). `request_address_eq` is its equation
lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerReq

/-- The effect lemma of `request::Request::request_address`. -/
theorem request_address_eq (r : server.request.Request) :
    server.request.Request.request_address r =
      ok (if r.header.ciaddr != 0#u32 then some r.header.ciaddr else addressOf r.requested) := by
  unfold server.request.Request.request_address
  by_cases h : r.header.ciaddr != 0#u32
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, valid_eq]

end DhcpServerReq
