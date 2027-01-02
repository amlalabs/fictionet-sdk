import Udp.Spec.Host.Send

/-! # The bootstrap binding of `rfc/udp`'s host rules, by name

`Udp.Host.BootstrapBinding` (RFC 1122 3.2.1.3 (a), RFC 2131 4.1) as a
structure with one named field per fact, in the spec's order, and
`bootstrapBinding_iff` between the two; the spec is unchanged. -/

set_option autoImplicit false

namespace UdpClause

open Udp.Host

/-- The facts of `BootstrapBinding ports p`, by name. -/
@[mk_iff bootstrapBound_fields]
structure BootstrapBound (ports : List ReceivePort) (p : ReceivePort) : Prop where
  /-- Bound to a port. -/
  port_ne : p.port ≠ 0
  /-- To every IPv4 address: no address, or 0.0.0.0. -/
  address : p.address = none ∨ (∃ a, p.address = some a ∧ a.isV4 = true ∧ a.zero = true)
  /-- To no remote. -/
  remote : p.remote = none
  /-- No other receive port holds its port. -/
  alone : ∀ q ∈ ports, q ≠ p → q.port ≠ p.port

theorem bootstrapBinding_iff {ports : List ReceivePort} {p : ReceivePort} :
    BootstrapBinding ports p ↔ BootstrapBound ports p := by
  simp only [bootstrapBound_fields]
  exact Iff.rfl

end UdpClause
