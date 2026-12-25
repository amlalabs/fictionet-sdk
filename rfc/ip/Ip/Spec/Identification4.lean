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

/- RFC text (verbatim):
  None: not an RFC rule. It is where this host departs from RFC 6864 4.3
  (and RFC 791 3.2), as Linux chooses IPv4 Identifications: the source draws
  each non-atomic datagram's ID from a counter that `counter` picks for its
  source, destination and protocol, and past 65,536 draws within one MDL the
  counter wraps and the ID repeats (rfc/ip/DEVIATIONS.md). It is named only with
  the rule it replaces (`Whole.wholeExceptIds4`, `IpLayerTop.ipRoutedExceptIds4`).
-/
/-- RFC 6864 4.3 until a counter wraps, over the IDs the source drew. `drawn`
is every datagram whose ID was drawn, in the order drawn, whether or not it
left; `sent` is every datagram that left, with its time of leaving, the
lifetime in force then, and its place in `drawn`. Two non-atomic datagrams
that left with one identity, the later while the earlier may be alive, have
at least 65,535 non-atomic draws of the same counter between their draws. -/
def Ipv4IdentificationCounted (counter : BitVec 32 → BitVec 32 → Nat → Nat)
    (drawn : List Ipv4Datagram) (sent : List (Nat × Nat × Nat)) : Prop :=
  (∀ t l p, (t, l, p) ∈ sent → 0 < l) ∧
  ∀ (i j t1 t2 l1 l2 p1 p2 : Nat) (d1 d2 : Ipv4Datagram), i ≠ j →
    sent[i]? = some (t1, l1, p1) → sent[j]? = some (t2, l2, p2) →
    drawn[p1]? = some d1 → drawn[p2]? = some d2 →
    ¬ Ipv4Atomic d1 → ¬ Ipv4Atomic d2 → t1 ≤ t2 → t2 < t1 + l1 →
    SameIpv4Datagram d1 d2 →
    let lo := min p1 p2
    let hi := max p1 p2
    65535 ≤ (((drawn.drop (lo + 1)).take (hi - (lo + 1))).filter fun d =>
      let h := d.header
      !(h.df && !h.mf && h.fragmentOffset.toNat == 0) &&
        counter h.src h.dst h.protocol.toNat ==
          counter d1.header.src d1.header.dst d1.header.protocol.toNat).length

end FictionetSpec.Ip

end
