import FictionetEngineDns
import DnsEngine.Effect.Lib.EndpointSame
import DnsEngine.Effect.Lib.RouteIsTcp

/-! # `Route::same`, the one place proofs read it

`same` holds for two UDP routes whose local and remote endpoints are the
same (`Endpoint::same`), and for two TCP routes on one connection key; a UDP
and a TCP route are never the same. Its value is `routeSame`.
`route_same_eq` is the only proof that unfolds `Route.same`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

/-- Whether two routes are the same. -/
def routeSame : Route → Route → Bool
  | .Udp l r, .Udp l' r' => endpointSame l l' && endpointSame r r'
  | .Udp _ _, .Tcp _ => false
  | .Tcp key, other => routeIsTcp other key

/-- The effect lemma of `Route::same`. -/
theorem route_same_eq (a b : Route) : Route.same a b = ok (routeSame a b) := by
  cases a with
  | Udp l r =>
    cases b with
    | Udp l' r' =>
      unfold Route.same
      simp only [endpoint_same_eq, bind_ok]
      cases h : endpointSame l l' <;> simp [routeSame, h]
    | Tcp k => rfl
  | Tcp key =>
    unfold Route.same
    exact route_is_tcp_eq b key

theorem routeSame_udp (l r l' r' : Endpoint) :
    routeSame (.Udp l r) (.Udp l' r') = (endpointSame l l' && endpointSame r r') := rfl

theorem routeSame_udp_tcp (l r : Endpoint) (key : U64) : routeSame (.Udp l r) (.Tcp key) = false :=
  rfl

theorem routeSame_tcp (key : U64) (other : Route) :
    routeSame (.Tcp key) other = routeIsTcp other key := rfl

theorem routeSame_self (r : Route) : routeSame r r = true := by
  cases r with
  | Udp l r => simp [routeSame, endpointSame_self]
  | Tcp key => simp [routeSame, routeIsTcp]

end DnsEffect.Lib
