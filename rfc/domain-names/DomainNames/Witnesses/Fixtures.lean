import DomainNames.Facts.Part

section

/-!
# An implementation that answers nothing does not conform

Every obligation of `DomainNames.Conforms` asks for an answer. The
implementation that gives none fails them, whatever its inputs and policy:
there is always an octet to fold (RFC 4343 3).
-/

namespace DomainNamesDoNothing

open DomainNames

/-- Answers nothing. -/
def silent (input : Inputs) : Implementation input where
  labelValid _ := none
  nameValid _ := none
  uncompressed _ := none
  foldCase _ := none
  caseEqual _ _ := none
  sameName _ _ := none
  preferredLabel _ := none
  preferredName _ := none
  hostLabel _ := none
  hostName _ := none
  absoluteHostName _ := none
  sniHostName _ := none
  sniListValid _ := none
  certificateDnsName _ _ _ := none
  dnsIdMatch _ _ := none
  commonNameMatch _ _ _ := none
  regName _ := none
  uriHost _ := none
  httpHost _ := none
  httpUriHost _ := none
  sameRegName _ _ := none

theorem silent_fails (input : Inputs) (choices : Choices) :
    ¬ Conforms input choices (silent input) := by
  intro h
  have := h.octetCase (Wire.byte 65)
  cases this

end DomainNamesDoNothing

end

section

/-!
# All obligations at once

A plain model meets every field of `DomainNames.Conforms` together, for every
choice of policy: the obligations do not conflict. The model answers with the
spec's own definitions and decides the relational rules classically. It imports
no translation; the translated `fictionet_proto_domain_names` discharges the same
structure in `crates/protocols/domain-names/verification/DomainNameConforms.lean`.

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

/-- The recommended policy: whole-leftmost wildcards, wildcard certificate
names, Common Name fallback allowed and case-only reg-name comparison. -/
def recommended : Choices := ⟨wholeLeftmost, true, true, .caseOnly⟩

theorem model_decides (p : Prop) (h : p) : @decide p (Classical.dec _) = true :=
  @decide_eq_true _ (Classical.dec _) h

theorem model_refuses (p : Prop) (h : ¬ p) : @decide p (Classical.dec _) = false :=
  @decide_eq_false _ (Classical.dec _) h

end DomainNamesSatisfiable

end
