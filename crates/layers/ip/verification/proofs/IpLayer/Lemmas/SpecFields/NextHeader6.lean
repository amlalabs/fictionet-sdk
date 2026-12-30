import Ip.Facts.Padding

/-! # The next header of an IPv6 packet without extension headers -/

open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerWireFacts

/-- The fixed header of a packet without extension headers names what comes behind it. -/
theorem encodes6_next {c : Ipv6Config} {p : Ipv6Packet} {out : List UInt8} {protocol offset : Nat}
    (encodes : Ipv6Encodes c p out) (plain : p.exts = []) (tail : p.tail = .upper protocol offset) : v6NextHeader out =
        protocol := by
  have meaning := encodes.2.2.1
  unfold ipv6Meaning at meaning
  split at meaning
  · split at meaning
    · rename_i walked
      cases meaning
      dsimp only at plain tail
      subst tail
      unfold ipv6Walk at plain walked
      split at plain
      · simp_all only [and_self, ↓reduceIte]
        grind
      · rename_i usual
        rw [ite_eq_right usual] at walked
        unfold walkChain at plain walked
        grind
    · cases meaning
  · cases meaning

end IpLayerWireFacts
