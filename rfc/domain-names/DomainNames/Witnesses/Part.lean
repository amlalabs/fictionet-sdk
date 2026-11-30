import DomainNames.Witnesses.Fixtures

section

namespace DomainNamesSatisfiable
open DomainNames Wire
/-- RFC 6125 section 6.4.3: a whole leftmost wildcard matches one label, not two. -/
example : (model recommended).dnsIdMatch (text "*.example.com") (text "foo.example.com") =
      some true ∧
    (model recommended).dnsIdMatch (text "*.example.com") (text "bar.foo.example.com") =
      some false :=
  ⟨congrArg some (model_decides _ wildcard_dnsId_example),
    congrArg some (model_refuses _ wildcard_does_not_span_labels)⟩

/-- RFC 6125 section 6.4.4: fallback is used without other identifiers and
refused when an SRV-ID is present. -/
example : (model recommended).commonNameMatch ⟨false, false, false, false⟩
      (text "WWW.Example.Com") (text "www.example.com") = some true ∧
    (model recommended).commonNameMatch ⟨false, true, false, false⟩
      (text "WWW.Example.Com") (text "www.example.com") = some false :=
  ⟨congrArg some (model_decides _ ⟨rfl, rfl, exact_dnsId_example⟩),
    congrArg some (model_refuses _ (no_commonName_with_srvId _ _ _ _ _ _ _))⟩

/-- RFC 5280 section 4.2.1.6: a host dNSName is accepted, a mailbox is not, and the
selected wildcard extension accepts a pattern with a hostname expansion. -/
example : (model recommended).certificateDnsName .host .dnsName (text "example.com") =
      some true ∧
    (model recommended).certificateDnsName .mailbox .dnsName (text "example.com") =
      some false ∧
    (model recommended).certificateDnsName .host .dnsName (text "*.example.com") =
      some true := by
  refine ⟨congrArg some (model_decides _ ⟨rfl, rfl, Or.inl (by decide +kernel)⟩),
    congrArg some (model_refuses _ (fun h => nomatch h.1)), congrArg some (model_decides _ ?_)⟩
  refine ⟨rfl, rfl, Or.inr ⟨rfl, by decide +kernel, text "a.example.com", ?_, by decide +kernel⟩⟩
  exact StarExpansion.single [] (text ".example.com") (text "a")
    (by decide +kernel) (by decide +kernel)

/-- RFC 1123 section 2.1: the dotted-decimal check comes before the lookup.
An address is an address, with or without leading zeros; a string of the
form #.#.#.# with a number above 255 is neither an address nor a name to
look up; three or five numbers, and names with a letter, are host names. -/
example : hostIdentity (text "192.0.2.1") = .address ∧
    hostIdentity (text "010.0.02.1") = .address ∧
    hostIdentity (text "256.0.0.1") = .neither ∧
    hostIdentity (text "1.2.3") = .name ∧
    hostIdentity (text "1.2.3.4.5") = .name ∧
    hostIdentity (text "3com.example.") = .name ∧
    hostIdentity (text "1.2.3.4.") = .neither ∧
    hostIdentity (text "exa mple.com") = .neither := by decide +kernel

end DomainNamesSatisfiable

end
