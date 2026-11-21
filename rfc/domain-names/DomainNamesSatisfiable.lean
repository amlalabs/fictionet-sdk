import DomainNames

/-!
# All obligations at once

A plain model meets every field of `DomainNames.Conforms` together, for every
choice of policy: the obligations do not conflict. The model answers with the
spec's own definitions and decides the relational rules classically. It imports
no translation; the translated `fictionet_proto_domain_names` discharges the same
structure in `protocols/domain-names/verification/DomainNameConforms.lean`.

The examples after the theorem show each relational rule both accepting and
rejecting, so no obligation is met by a model that always says no.
-/

namespace DomainNamesSatisfiable

open DomainNames Wire

/-- The spec's own values as inputs; every view is the identity. -/
def modelInputs : Inputs := ⟨Bytes, Name, List ServerName, id, id, id⟩

/-- Answers from the spec's definitions; relational rules are decided classically. -/
noncomputable def model (choices : Choices) : Implementation modelInputs where
  labelValid l := some (labelValid l)
  nameValid n := some (nameValid n)
  uncompressed n := some (uncompressed n)
  foldCase b := some (foldCase b)
  caseEqual a b := some (caseEqual a b)
  sameName a b := some (sameName a b)
  preferredLabel l := some (preferredLabel l)
  preferredName s := some (preferredName s)
  hostLabel l := some (hostLabel l)
  hostName s := some (hostName s)
  absoluteHostName s := some (absoluteHostName s)
  sniHostName s := some (sniHostName s)
  sniListValid ns := some (sniListValid ns)
  certificateDnsName i e s :=
    some (@decide (certificateDnsName choices.certificateWildcard i e s) (Classical.dec _))
  dnsIdMatch p r := some (@decide (dnsIdMatch choices.wildcard p r) (Classical.dec _))
  commonNameMatch ids cn r := some (@decide
    (commonNameMatch choices.wildcard choices.commonNameFallback ids cn r) (Classical.dec _))
  regName s := some (regName s)
  uriHost s := some (uriHost s)
  httpHost s := some (httpHost s)
  httpUriHost s := some (httpUriHost s)
  sameRegName a b := some (sameRegName choices.regNameComparison a b)

/-- Every obligation holds for every input and every policy choice. -/
theorem satisfiable (choices : Choices) : Conforms modelInputs choices (model choices) where
  labelSyntax _ := rfl
  nameSyntax _ := rfl
  directEncoding _ := rfl
  octetCase _ := rfl
  byteComparison _ _ := rfl
  labelComparison _ _ := rfl
  originalLabel _ := rfl
  originalName _ := rfl
  hostLabelSyntax _ := rfl
  hostNameSyntax _ := rfl
  absoluteNameSyntax _ := rfl
  sniSyntax _ := rfl
  sniListSyntax _ := rfl
  certificateSyntax _ _ _ := ⟨_, rfl, @decide_eq_true_iff _ (Classical.dec _)⟩
  certificateMatching _ _ := ⟨_, rfl, @decide_eq_true_iff _ (Classical.dec _)⟩
  commonNameFallback _ _ _ := ⟨_, rfl, @decide_eq_true_iff _ (Classical.dec _)⟩
  regNameSyntax _ := rfl
  uriHostSyntax _ := rfl
  hostFieldSyntax _ := rfl
  httpUriSyntax _ := rfl
  regNameComparison _ _ := rfl

#print axioms satisfiable

/-- The recommended policy: whole-leftmost wildcards, wildcard certificate
names, Common Name fallback allowed and case-only reg-name comparison. -/
def recommended : Choices := ⟨wholeLeftmost, true, true, .caseOnly⟩

theorem model_decides (p : Prop) (h : p) : @decide p (Classical.dec _) = true :=
  @decide_eq_true _ (Classical.dec _) h

theorem model_refuses (p : Prop) (h : ¬ p) : @decide p (Classical.dec _) = false :=
  @decide_eq_false _ (Classical.dec _) h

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

#print axioms model_decides
#print axioms model_refuses

end DomainNamesSatisfiable
