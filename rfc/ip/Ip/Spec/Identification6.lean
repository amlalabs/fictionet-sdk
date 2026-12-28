import Ip.Spec.ExtWire

section

/-! # How soon an IPv6 source may use an Identification again (RFC 8200 4.5) -/

namespace FictionetSpec.Ip

/- RFC text (verbatim):
RFC 8200 4.5:
  For every packet that is to be fragmented, the source node generates
  an Identification value.  The Identification must be different than
  that of any other fragmented packet sent recently* with the same
  Source Address and Destination Address.

  However, it is not required that a source node knows
  the maximum packet lifetime.  Rather, it is assumed that the
  requirement can be met by implementing an algorithm that results
  in a low identification reuse frequency.
-/
/-- The reuse frequency of a source with one 32-bit counter for all its fragmented packets. `sent` is
every packet the source sent in fragments, to any destination, in the order in which their
Identifications were chosen: time, source, final destination, Identification, original packet. Two of
them with one source, destination and Identification, less than `lifetime` apart, are at least 2^32
places apart in it. A fixed value, or a random one that comes again sooner, does not meet this. -/
def Ipv6IdentificationCounted (lifetime : Nat)
    (sent : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)) : Prop :=
  lifetime > 0 ∧
  ∀ (a b : Nat) t1 t2 source destination identification p1 p2, a < b →
    sent[a]? = some (t1, source, destination, identification, p1) →
    sent[b]? = some (t2, source, destination, identification, p2) →
    t2 < t1 + lifetime → 2 ^ 32 ≤ b - a

end FictionetSpec.Ip
