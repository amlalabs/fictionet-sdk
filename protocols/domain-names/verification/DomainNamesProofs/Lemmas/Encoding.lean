module

public import DomainNamesProofs.Effect.Encoding
public import DomainNamesProofs.Lemmas.Proofs
public import DomainNamesProofs.Lemmas.EncodingFacts

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names
open DomainNamesProofs.Effect

namespace DomainNameEncoding

set_option backward.isDefEq.respectTransparency false

local notation "labelInst" => fictionet_proto_domain_names.Label.Insts.Fictionet_proto_domain_namesLabelBytes

theorem uncompressed_spec (labels : Slice fictionet_proto_domain_names.Label) :
    ∃ answer, fictionet_proto_domain_names.uncompressed labelInst labels = ok answer ∧
      answer.map (fun entry => entry.1.val.take entry.2.val) =
        DomainNames.uncompressed (DomainNameProofs.nameView labels) ∧
      ∀ output used, answer = some (output, used) → used.val ≤ 255 := by
  obtain ⟨u⟩ := uncompressed_effect labels
  refine ⟨u.answer, u.call, ?_, u.bound⟩
  rw [u.bytesEq, DomainNameProofs.nameOk_eq]
  rfl

#print axioms uncompressed_spec

end DomainNameEncoding
