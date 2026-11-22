import RfcAcceptance
import IpLayerReassemble

/-! # RFC acceptance: the IP layer

The top theorems of `layers/ip`, each checked against the IP spec (`rfc/ip`,
`IpProtoSpec`). See `core/verification/README.md`, "The RFC acceptance
test". -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

namespace IpLayerAcceptance

-- RFC 3168 section 5.3. The witness: one fragment, Not-ECT. The mutant
-- keeps the offset-zero fragment's codepoint even when another fragment
-- carried CE; the claim refutes it on ECT(0) and CE, where RFC 3168
-- requires CE.
#rfc_acceptance IpLayerReassemble.ecn_rfc
  (witness := ⟨[0], 1#u8, 0#u8, by decide, by decide, by decide, trivial⟩)
  (mutant reasm.ecn_of := fun _ first => ok (first &&& 3#u8))
  (refutes := fun claim => by
    obtain ⟨r, hr, _, ce, _⟩ := claim [2, 3] 12#u8 2#u8 (by decide) (by decide) (by decide)
    have h := (ce (by decide)).2
    rw [Result.ok.injEq] at hr
    subst hr
    revert h
    decide)
  (pin := 9800907475279527712)

#rfc_coverage (spec := IpProtoSpec)
  FictionetSpec.Ip.EcnReassembly => IpLayerReassemble.ecn_rfc
  FictionetSpec.Ip.Ipv4Reassembly => not covered
  FictionetSpec.Ip.Ipv4FragmentsComplete => not covered
  FictionetSpec.Ip.Ipv4ReassemblyContract => not covered
  FictionetSpec.Ip.Ipv4TimedReassemblyContract => not covered
  FictionetSpec.Ip.Ipv4ReassemblyTimeoutReport => not covered
  FictionetSpec.Ip.Ipv6Reassembly => not covered
  FictionetSpec.Ip.Ipv6Overlap => not covered
  FictionetSpec.Ip.Ipv6ReassemblyContract => not covered
  FictionetSpec.Ip.Ipv6ReassemblyReport => not covered
  FictionetSpec.Ip.Icmp6RateLimited => not covered

end IpLayerAcceptance
