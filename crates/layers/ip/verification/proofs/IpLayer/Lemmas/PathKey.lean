import Ip.Spec.HostRules

/-! # The path of a datagram, from the numbers in its header -/

namespace FictionetSpec.Ip.Host

/-- The path from `source` to `destination` with the octet `tos`, over IPv4. -/
abbrev PathKey.v4 (source destination tos : Nat) : PathKey := ⟨false, natBytes 4 source, natBytes 4 destination, tos⟩

/-- The path from `source` to `destination` with the Traffic Class `tos`, over IPv6. -/
abbrev PathKey.v6 (source destination tos : Nat) : PathKey := ⟨true, natBytes 16 source, natBytes 16 destination, tos⟩

end FictionetSpec.Ip.Host
