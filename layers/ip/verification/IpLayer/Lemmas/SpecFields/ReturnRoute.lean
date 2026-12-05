import Ip.Spec.ProtoSpec

/-! # A named view of a source-route case of `ReturnRouteRule`

`ReturnRouteRule req out` for a request whose first source route option is
loose or strict reads `ptr > routeLen route ∧ ∃ dst' route', …`, with the
option constructor `opt` of that case. This view names those facts, in the
definition's order and with its text. -/

set_option autoImplicit false

namespace FictionetSpec.Ip

/-- The facts of a source-route case of `ReturnRouteRule` (RFC 791 3.1, RFC 1122
3.2.1.8), with its witnesses, by name. -/
structure ReturnRouteCaseFields (src : BitVec 32) (ptr : Nat) (route : List (BitVec 32))
    (out : Ipv4Datagram) (opt : List (BitVec 32) → Ipv4Option) : Type where
  ptr_past : ptr > routeLen route
  dst' : BitVec 32
  route' : List (BitVec 32)
  return_route : ReturnSourceRoute src route dst' route'
  dst_eq : out.header.dst = dst'
  route_option : (route' = [] ∨ opt route' ∈ out.header.options)

/-- A source-route case of `ReturnRouteRule`, from its named facts. -/
theorem ReturnRouteCaseFields.spec {src : BitVec 32} {ptr : Nat} {route : List (BitVec 32)}
    {out : Ipv4Datagram} {opt : List (BitVec 32) → Ipv4Option}
    (hview : ReturnRouteCaseFields src ptr route out opt) :
    ptr > routeLen route ∧
    ∃ dst' route', ReturnSourceRoute src route dst' route' ∧
      out.header.dst = dst' ∧
      (route' = [] ∨ opt route' ∈ out.header.options) := by
  obtain ⟨x_ptr_past, x_dst', x_route', x_return_route, x_dst_eq, x_route_option⟩ := hview
  exact ⟨x_ptr_past, x_dst', x_route', x_return_route, x_dst_eq, x_route_option⟩

end FictionetSpec.Ip
