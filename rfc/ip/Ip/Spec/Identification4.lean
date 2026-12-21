import Ip.Spec.ExtWire

section

/-! # Which Identifications an IPv4 sender may use (RFC 791 3.2; RFC 6864 4.3) -/

namespace FictionetSpec.Ip

/- RFC text (verbatim):
RFC 791 3.2:
  Identification

  The choice of the Identifier for a datagram is based on the need to
  provide a way to uniquely identify the fragments of a particular
  datagram.  The protocol module assembling fragments judges fragments
  to belong to the same datagram if they have the same source,
  destination, protocol, and Identifier.  Thus, the sender must choose
  the Identifier to be unique for this source, destination pair and
  protocol for the time the datagram (or any fragment of it) could be
  alive in the internet.

RFC 6864 4.3:
  >> Sources emitting non-atomic datagrams MUST NOT repeat IPv4 ID
     values within one MDL for a given source address/destination
     address/protocol tuple.
-/
def Ipv4IdentificationUniqueEach (sent : List (Nat × Nat × Ipv4Datagram)) : Prop :=
  (∀ t l d, (t, l, d) ∈ sent → 0 < l) ∧
  ∀ (i j t1 t2 l1 l2 : Nat) (d1 d2 : Ipv4Datagram), i ≠ j →
    sent[i]? = some (t1, l1, d1) → sent[j]? = some (t2, l2, d2) →
    ¬ Ipv4Atomic d1 → ¬ Ipv4Atomic d2 → t1 ≤ t2 → t2 < t1 + l1 →
    ¬ SameIpv4Datagram d1 d2

/- RFC text (verbatim):
  None: `Ipv4IdentificationUniqueEach` (above) with one lifetime for every datagram sent.
-/
def Ipv4IdentificationUnique (lifetime : Nat) (sent : List (Nat × Ipv4Datagram)) : Prop :=
  lifetime > 0 ∧ Ipv4IdentificationUniqueEach (sent.map fun (t, d) => (t, lifetime, d))

/-- The wrapping counter profile permits identification reuse after a full
counter cycle in the same bucket. Only non-atomic datagrams draw from it. -/
def Ipv4IdentificationByBucket (bucket : BitVec 32 → BitVec 32 → Nat → Nat)
    (sent : List (Nat × Ipv4Datagram)) : Prop :=
  ∀ (i j t1 t2 : Nat) (d1 d2 : Ipv4Datagram), i < j →
    sent[i]? = some (t1, d1) → sent[j]? = some (t2, d2) →
    ¬ Ipv4Atomic d1 → ¬ Ipv4Atomic d2 →
    d1.header.identification = d2.header.identification →
    let firstBucket := bucket d1.header.src d1.header.dst d1.header.protocol.toNat
    bucket d2.header.src d2.header.dst d2.header.protocol.toNat = firstBucket →
    let between := (sent.drop (i + 1)).take (j - (i + 1))
    65535 ≤ (between.filter fun entry =>
      let h := entry.2.header
      !(h.df && !h.mf && h.fragmentOffset.toNat == 0) &&
        bucket h.src h.dst h.protocol.toNat == firstBucket).length

end FictionetSpec.Ip

end
