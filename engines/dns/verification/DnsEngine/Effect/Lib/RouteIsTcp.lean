import FictionetEngineDns

/-! # `Route::is_tcp`, the one place proofs read it

`is_tcp` holds for the TCP route of the connection with key `key`, and for
no UDP route. Its value is `routeIsTcp`. `route_is_tcp_eq` is the only proof
that unfolds `Route.is_tcp`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

/-- Whether a route is the TCP route of the connection with key `key`. -/
def routeIsTcp : Route → U64 → Bool
  | .Udp _ _, _ => false
  | .Tcp own, key => decide (own = key)

/-- The effect lemma of `Route::is_tcp`. -/
theorem route_is_tcp_eq (r : Route) (key : U64) :
    Route.is_tcp r key = ok (routeIsTcp r key) := by
  cases r <;> rfl

theorem routeIsTcp_udp (l r : Endpoint) (key : U64) : routeIsTcp (.Udp l r) key = false := rfl

theorem routeIsTcp_tcp (own key : U64) : routeIsTcp (.Tcp own) key = decide (own = key) := rfl

theorem routeIsTcp_iff (r : Route) (key : U64) : routeIsTcp r key = true ↔ r = .Tcp key := by
  cases r <;> simp [routeIsTcp]

end DnsEffect.Lib
