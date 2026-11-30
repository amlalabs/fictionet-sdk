import Asn1.Witnesses.Fixtures
import X509.Witnesses.Fixtures

section

namespace X509Spec.Path.Examples
/-- An all-ASCII reference identifier is compared as it is: its labels have
no U-label to convert (RFC 9525 §6.3). -/
theorem matches_dns_san (U : Charsets.Idna.Ucd) :
    (TlsCertificate.Peer.serverDns "www.example.com".toUTF8.toList).matches U dnsLeaf := by
  refine ⟨[46].intercalate exampleLabels, [46].intercalate exampleLabels, dnsName,
    by decide +kernel, by decide +kernel, ⟨exampleLabels, exampleLabels, by decide +kernel, rfl, rfl, rfl, ?_⟩,
    dnsLeafName, ?_⟩
  · intro i l s hl hs
    rw [hl] at hs
    cases hs
    have member : l ∈ exampleLabels := List.mem_of_getElem? hl
    simp only [exampleLabels, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;>
      exact Or.inr ⟨by unfold AsciiOnly; decide +kernel, rfl⟩
  · have presented : TlsCertificate.dnsBytes dnsName = DomainNames.text "WWW.Example.Com" := by
      decide +kernel
    have reference : ([46].intercalate exampleLabels).map Wire.byte =
        DomainNames.text "www.example.com" := by decide +kernel
    rw [presented, reference]
    exact DomainNames.exact_dnsId_example

end X509Spec.Path.Examples

end
