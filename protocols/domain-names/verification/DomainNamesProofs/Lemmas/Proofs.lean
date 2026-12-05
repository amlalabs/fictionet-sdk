module

public import DomainNamesProofs.Effect.Base
public import DomainNames.Facts.Part

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names
open DomainNamesProofs.Effect

namespace DomainNameProofs

set_option backward.isDefEq.respectTransparency false

theorem foldByte_eq (b : U8) : foldByte b = DomainNames.foldCase b := rfl

theorem labelOk_eq (l : List U8) : labelOk l = DomainNames.labelValid l := by
  simp [labelOk, DomainNames.labelValid]

theorem caseEq_eq (a b : List U8) : caseEq a b = DomainNames.caseEqual a b := rfl

theorem nameOk_eq (ls : List (List U8)) : nameOk ls = DomainNames.nameValid ls := by
  have hfun : labelOk = DomainNames.labelValid := funext labelOk_eq
  simp [nameOk, DomainNames.nameValid, DomainNames.wireLength, hfun]

theorem sameNameOk_eq (a b : List (List U8)) : sameNameOk a b = DomainNames.sameName a b := rfl

theorem fold_case_spec (b : U8) :
    fictionet_proto_domain_names.fold_case b = ok (DomainNames.foldCase b) :=
  fold_case_effect b

theorem label_valid_spec (l : Slice U8) :
    fictionet_proto_domain_names.label_valid l = ok (DomainNames.labelValid l.val) := by
  rw [label_valid_effect, labelOk_eq]

theorem case_equal_spec (a b : Slice U8) :
    fictionet_proto_domain_names.case_equal a b = ok (DomainNames.caseEqual a.val b.val) :=
  case_equal_effect a b

/-- The labelSyntax, octetCase and byteComparison obligations, with only
structural slice projection and Result-to-Option conversion at the boundary. -/
theorem comparison_obligations :
    (∀ l : Slice U8, Option.ofResult (fictionet_proto_domain_names.label_valid l) =
      some (DomainNames.labelValid l.val)) ∧
    (∀ b : U8, Option.ofResult (fictionet_proto_domain_names.fold_case b) =
      some (DomainNames.foldCase b)) ∧
    (∀ a b : Slice U8, Option.ofResult (fictionet_proto_domain_names.case_equal a b) =
      some (DomainNames.caseEqual a.val b.val)) := by
  exact ⟨fun l => by rw [label_valid_spec]; rfl,
    fun b => by rw [fold_case_spec]; rfl,
    fun a b => by rw [case_equal_spec]; rfl⟩

#print axioms fold_case_spec
#print axioms label_valid_spec
#print axioms case_equal_spec
#print axioms comparison_obligations

local notation "labelInst" => fictionet_proto_domain_names.Label.Insts.Fictionet_proto_domain_namesLabelBytes

def nameView (ls : Slice fictionet_proto_domain_names.Label) : DomainNames.Name :=
  labelList ls

theorem name_valid_spec (ls : Slice fictionet_proto_domain_names.Label) :
    fictionet_proto_domain_names.name_valid labelInst ls = ok (DomainNames.nameValid (nameView ls)) := by
  rw [name_valid_effect, nameOk_eq]; rfl

theorem same_name_spec (a b : Slice fictionet_proto_domain_names.Label) :
    fictionet_proto_domain_names.same_name labelInst a b = ok (DomainNames.sameName (nameView a) (nameView b)) :=
  same_name_effect a b

#print axioms name_valid_spec
#print axioms same_name_spec

end DomainNameProofs
