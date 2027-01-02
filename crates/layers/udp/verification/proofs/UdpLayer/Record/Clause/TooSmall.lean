import Udp.Spec.Host.Arrival

/-! # A receive into too small a buffer, by name

The fact `rfc/udp`'s host `Step` asks of a receive answered
`receiveTooSmall needed` (RFC 1122 3.4 RECV): a datagram held for the port
needs `needed` octets, more than the buffer holds. `tooSmall_iff` turns it
into `TooSmall` and back; the spec is unchanged. -/

set_option autoImplicit false

namespace UdpClause

open Udp.Host

/-- The held datagram `h` that a buffer of `cap` octets is too small for, by name. -/
@[mk_iff tooSmall_fields]
structure TooSmall (held : List Held) (p : ReceivePort) (cap needed : Nat) (h : Held) : Prop where
  /-- It is held. -/
  mem : h ∈ held
  /-- For the port. -/
  port : h.port = p
  /-- It needs its data and options. -/
  needed_eq : needed = h.datagram.data.length + h.options.length
  /-- More than the buffer holds. -/
  short : cap < needed

theorem tooSmall_iff {held : List Held} {p : ReceivePort} {cap needed : Nat} :
    (∃ h ∈ held, h.port = p ∧ needed = h.datagram.data.length + h.options.length ∧ cap < needed) ↔
      ∃ h, TooSmall held p cap needed h := by
  simp only [tooSmall_fields]

end UdpClause
