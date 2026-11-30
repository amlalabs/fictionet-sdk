import Link.Witnesses.Fixtures
import StackBoundary

section

namespace Link
namespace Nd
/-- RFC 8200 section 4.7: No Next Header cannot carry ND. -/
example : ¬ ExtensionChain layer packet icmp sending first 59 wire headers extra route := by
  intro h
  cases h; simp_all

/-- RFC 8200 section 4.1: Hop-by-Hop cannot appear later in the chain. -/
example : ¬ ExtensionChain layer packet icmp sending false 0 wire headers extra route := by
  intro h
  cases h; simp_all

/-- RFC 4861 section 11.2: failed AH authentication cannot deliver ND. -/
example (failed : layer.openSecurity packet 51 wire = none) :
    ¬ ExtensionChain layer packet icmp sending first 51 wire headers extra route := by
  intro h
  cases h <;> simp_all

/-- RFC 4861 section 11.2: failed ESP authentication cannot deliver ND. -/
example (failed : layer.openSecurity packet 50 wire = none) :
    ¬ ExtensionChain layer packet icmp sending first 50 wire headers extra route := by
  intro h
  cases h <;> simp_all

/-- RFC 8200 section 4.1 permits repeated Destination Options headers. -/
example (layer : Ipv6Layer) (packet icmp : Bytes) (sending : Bool) :
    ExtensionChain layer packet icmp sending true 0
      ([60, 0, 0, 0, 0, 0, 0, 0] ++ [60, 0, 0, 0, 0, 0, 0, 0] ++
        [58, 0, 0, 0, 0, 0, 0, 0] ++ icmp)
      ([60, 0, 0, 0, 0, 0, 0, 0] ++ [60, 0, 0, 0, 0, 0, 0, 0] ++
        [58, 0, 0, 0, 0, 0, 0, 0]) 0 none := by
  have pads : ∀ x : UInt8, optionsSkip ([x, 0, 0, 0, 0, 0, 0, 0].drop 2) = true :=
    fun _ => optionsSkip_replicate_zero 6
  have last := @ExtensionChain.options layer packet icmp sending false 60
    [58, 0, 0, 0, 0, 0, 0, 0] icmp [] 0 none (Or.inr rfl) (by decide) (by decide)
    (fun _ => pads _) (ExtensionChain.upper false)
  have middle := @ExtensionChain.options layer packet icmp sending false 60
    [60, 0, 0, 0, 0, 0, 0, 0] _ _ 0 none (Or.inr rfl) (by decide) (by decide)
    (fun _ => pads _) last
  simpa [List.append_assoc] using @ExtensionChain.options layer packet icmp sending true 0
    [60, 0, 0, 0, 0, 0, 0, 0] _ _ 0 none (Or.inl rfl) (by decide) (by decide)
    (fun _ => pads _) middle

end Nd
end Link

#print axioms Link.Nd.hopByHop_skip_binds
#print axioms Link.Nd.hopByHop_discard_unbound

end

section

namespace Link
namespace Arp
end Arp
namespace Eth
end Eth
namespace Eth
end Eth
namespace Nd
namespace AuthenticationExamples
/-- A failed verification cannot build the actual AH chain (RFC 4302
section 3.4.4); recognizing the Next Header number alone is insufficient. -/
example {packet icmp wire headers : Bytes} {sending first : Bool} {extra : Nat}
    {route : Option Ip6} :
    ¬ Link.Nd.ExtensionChain ({} : Ipv6Layer) packet icmp sending first 51
      wire headers extra route := by
  intro chain
  cases chain <;> simp_all

end AuthenticationExamples
end Nd
end Link

end
