module

public import DomainNamesProofs.Effect.Match
public import DomainNamesProofs.Lemmas.Syntax
public import DomainNamesProofs.Lemmas.MatchFacts

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names
open DomainNamesProofs.Effect

namespace DomainNameMatch

set_option backward.isDefEq.respectTransparency false

theorem certLabelMatch_eq (leftmost : Bool) (p r : List U8) :
    certLabelMatch leftmost p r = DomainNameMatchFacts.labelMatch leftmost p r := rfl

theorem certNamesMatch_eq (leftmost : Bool) (ps rs : List (List U8)) :
    certNamesMatch leftmost ps rs = DomainNameMatchFacts.namesMatch leftmost ps rs := by
  induction ps generalizing leftmost rs with
  | nil => cases rs <;> rfl
  | cons p ps ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      simp only [certNamesMatch, DomainNameMatchFacts.namesMatch, certLabelMatch_eq, ih]

theorem dns_id_match_spec (p r : Slice U8) :
    ∃ answer, fictionet_proto_domain_names.dns_id_match p r = ok answer ∧
      (answer = true ↔ DomainNames.dnsIdMatch DomainNames.wholeLeftmost p.val r.val) := by
  refine ⟨dnsIdMatchEval p.val r.val, dns_id_match_effect p r, ?_⟩
  simp only [dnsIdMatchEval, DomainNameSyntax.isHostName_eq,
    DomainNameSyntax.splitByte_dot_eq_labels, certNamesMatch_eq, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]
  exact (DomainNameMatchFacts.dnsIdMatch_wholeLeftmost p.val r.val).symm

theorem matching_obligation : ∀ p r : Slice U8,
    ∃ answer, Option.ofResult (fictionet_proto_domain_names.dns_id_match p r) = some answer ∧
      (answer = true ↔ DomainNames.dnsIdMatch DomainNames.wholeLeftmost p.val r.val) := by
  intro p r
  obtain ⟨answer, he, hs⟩ := dns_id_match_spec p r
  exact ⟨answer, by rw [he]; rfl, hs⟩

/-- The spec presence fact a translated `Presence` stands for. -/
def presenceView : fictionet_proto_domain_names.Presence → Bool
  | .Absent => false
  | .Present => true

def identifiersView (ids : fictionet_proto_domain_names.PresentedIdentifiers) : DomainNames.PresentedIdentifiers :=
  ⟨presenceView ids.dns_id, presenceView ids.srv_id, presenceView ids.uri_id,
    presenceView ids.supported_application_id⟩

theorem anySanPresent_eq (ids : fictionet_proto_domain_names.PresentedIdentifiers) :
    anySanPresent ids = DomainNames.prohibitsCommonNameFallback (identifiersView ids) := by
  obtain ⟨dns, srv, uri, application⟩ := ids
  cases dns <;> cases srv <;> cases uri <;> cases application <;> rfl

theorem common_name_match_spec (allow : Bool) (ids : fictionet_proto_domain_names.PresentedIdentifiers)
    (cn reference : Slice U8) :
    ∃ answer, fictionet_proto_domain_names.common_name_match allow ids cn reference = ok answer ∧
      (answer = true ↔ DomainNames.commonNameMatch DomainNames.wholeLeftmost allow
        (identifiersView ids) cn.val reference.val) := by
  refine ⟨allow && !anySanPresent ids && dnsIdMatchEval cn.val reference.val,
    common_name_match_effect allow ids cn reference, ?_⟩
  obtain ⟨ans, hans, hspec⟩ := dns_id_match_spec cn reference
  rw [dns_id_match_effect] at hans
  have heq : dnsIdMatchEval cn.val reference.val = ans := by simpa using hans
  rw [heq, anySanPresent_eq]
  simp only [DomainNames.commonNameMatch, Bool.and_eq_true, Bool.not_eq_true', hspec, and_assoc]

theorem fallback_obligation (allow : Bool) : ∀ (ids : fictionet_proto_domain_names.PresentedIdentifiers)
    (cn reference : Slice U8),
    ∃ answer, Option.ofResult (fictionet_proto_domain_names.common_name_match allow ids cn reference) = some answer ∧
      (answer = true ↔ DomainNames.commonNameMatch DomainNames.wholeLeftmost allow
        (identifiersView ids) cn.val reference.val) := by
  intro ids cn reference
  obtain ⟨answer, he, hs⟩ := common_name_match_spec allow ids cn reference
  exact ⟨answer, by rw [he]; rfl, hs⟩

#print axioms dns_id_match_spec
#print axioms matching_obligation
#print axioms common_name_match_spec
#print axioms fallback_obligation

end DomainNameMatch
