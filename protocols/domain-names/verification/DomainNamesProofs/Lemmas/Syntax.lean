module

public import DomainNamesProofs.Effect.Quad
public import DomainNamesProofs.Lemmas.Proofs
public import DomainNamesProofs.Lemmas.SyntaxFacts

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names
open DomainNamesProofs.Effect

namespace DomainNameSyntax

set_option backward.isDefEq.respectTransparency false

theorem isLetter_eq (b : U8) : isLetter b = DomainNames.letter b := rfl

theorem isDigit_eq (b : U8) : isDigit b = DomainNames.digit b := rfl

theorem isAlnum_eq (b : U8) : isAlnum b = DomainNames.alnum b := rfl

theorem isHostLabel_eq (l : List U8) : isHostLabel l = DomainNames.hostLabel l := by
  have ha : isAlnum = DomainNames.alnum := funext isAlnum_eq
  simp only [isHostLabel, DomainNames.hostLabel, DomainNameProofs.labelOk_eq, ha]
  cases DomainNames.labelValid l <;> cases l.head?.any DomainNames.alnum <;>
    cases l.getLast?.any DomainNames.alnum <;>
    cases l.all (fun b => DomainNames.alnum b || b.val == 45) <;> rfl

theorem isPreferredLabel_eq (l : List U8) : isPreferredLabel l = DomainNames.preferredLabel l := by
  have hl : isLetter = DomainNames.letter := funext isLetter_eq
  simp only [isPreferredLabel, DomainNames.preferredLabel, isHostLabel_eq, hl]

theorem isTextLabel_eq (preferred : Bool) (l : List U8) :
    isTextLabel preferred l = DomainNameSyntaxFacts.textLabel preferred l := by
  cases preferred <;> simp [isTextLabel, DomainNameSyntaxFacts.textLabel, isPreferredLabel_eq, isHostLabel_eq]

theorem splitByte_eq_split (sep : U8) (s : List U8) :
    splitByte sep s = DomainNames.split sep s := by
  induction s with
  | nil => rfl
  | cons b rest ih =>
    simp only [splitByte, DomainNames.split, List.foldr_cons]
    have hbeq : (b.val == sep.val) = (b == sep) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
    rw [hbeq]
    split
    · exact congrArg ([] :: ·) ih
    · change (match splitByte sep rest with | [] => [[b]] | first :: others => (b :: first) :: others) =
        (match DomainNames.split sep rest with | [] => [[b]] | x :: xs => (b :: x) :: xs)
      rw [ih]
      cases DomainNames.split sep rest <;> rfl

theorem splitByte_dot_eq_labels (s : List U8) :
    splitByte 46#u8 s = DomainNames.labels s := by
  induction s with
  | nil => rfl
  | cons b rest ih =>
    simp only [splitByte, DomainNames.labels, List.foldr_cons, show (46#u8).val = 46 from rfl]
    split
    · exact congrArg ([] :: ·) ih
    · change (match splitByte 46#u8 rest with | [] => [[b]] | first :: others => (b :: first) :: others) =
        (match DomainNames.labels rest with | [] => [[b]] | first :: others => (b :: first) :: others)
      rw [ih]
      cases DomainNames.labels rest <;> rfl

theorem isTextName_eq (preferred : Bool) (s : List U8) :
    isTextName preferred s =
      (decide (s.length ≤ 253) && (DomainNames.labels s).all (DomainNameSyntaxFacts.textLabel preferred)) := by
  have ht : isTextLabel preferred = DomainNameSyntaxFacts.textLabel preferred := funext (isTextLabel_eq preferred)
  simp only [isTextName, splitByte_dot_eq_labels, ht]

theorem isHostName_eq (s : List U8) : isHostName s = DomainNames.hostName s := by
  rw [isHostName, isTextName_eq, DomainNameSyntaxFacts.host_name]

theorem isPreferredName_eq (s : List U8) : isPreferredName s = DomainNames.preferredName s := by
  rw [isPreferredName, isTextName_eq, DomainNameSyntaxFacts.preferred_name]
  rfl

theorem isDecimalLabel_eq (s : List U8) : isDecimalLabel s = DomainNameSyntaxFacts.decimalLabel s := rfl

theorem isDecOctet_eq (s : List U8) : isDecOctet s = DomainNames.decOctet s := by
  rw [DomainNameSyntaxFacts.decOctet_decimal]
  rfl

theorem isDottedQuad_address_eq (s : List U8) :
    isDottedQuad .Address s = DomainNames.dottedIPv4 s := by
  have hd : isDecimalLabel = DomainNameSyntaxFacts.decimalLabel := funext isDecimalLabel_eq
  rw [DomainNameSyntaxFacts.quad_dotted]
  simp only [isDottedQuad, quadPred, splitByte_dot_eq_labels, hd]

theorem isDottedQuad_uri_eq (s : List U8) :
    isDottedQuad .UriOctet s = DomainNames.ipv4 s := by
  have hd : isDecOctet = DomainNames.decOctet := funext isDecOctet_eq
  rw [DomainNameSyntaxFacts.quad_ipv4]
  simp only [isDottedQuad, quadPred, splitByte_dot_eq_labels, hd]

theorem isDottedQuad_form_eq (s : List U8) :
    isDottedQuad .Form s = DomainNames.dottedDecimalForm s := by
  simp only [isDottedQuad, quadPred, splitByte_dot_eq_labels]
  rfl

theorem isSniHostName_eq (s : List U8) : isSniHostName s = DomainNames.sniHostName s := by
  simp only [isSniHostName, DomainNames.sniHostName, isHostName_eq, isDottedQuad_address_eq]

theorem letter_spec (b : U8) : fictionet_proto_domain_names.letter b = ok (DomainNames.letter b) :=
  letter_effect b

theorem digit_spec (b : U8) : fictionet_proto_domain_names.digit b = ok (DomainNames.digit b) :=
  digit_effect b

theorem alnum_spec (b : U8) : fictionet_proto_domain_names.alnum b = ok (DomainNames.alnum b) :=
  alnum_effect b

theorem host_label_spec (s : Slice U8) :
    fictionet_proto_domain_names.host_label s = ok (DomainNames.hostLabel s.val) := by
  rw [host_label_effect, isHostLabel_eq]

theorem preferred_label_spec (s : Slice U8) :
    fictionet_proto_domain_names.preferred_label s = ok (DomainNames.preferredLabel s.val) := by
  rw [preferred_label_effect, isPreferredLabel_eq]

#print axioms host_label_spec
#print axioms preferred_label_spec

theorem host_name_spec (s : Slice U8) :
    fictionet_proto_domain_names.host_name s = ok (DomainNames.hostName s.val) := by
  rw [host_name_effect, isHostName_eq]

#print axioms host_name_spec

theorem preferred_name_spec (s : Slice U8) :
    fictionet_proto_domain_names.preferred_name s = ok (DomainNames.preferredName s.val) := by
  rw [preferred_name_effect, isPreferredName_eq]

theorem root_dot_start_spec (s : Slice U8) :
    ∃ i, fictionet_proto_domain_names.root_dot_start s = ok i ∧ i.val ≤ s.val.length ∧
      s.val.take i.val = DomainNames.withoutRootDot s.val :=
  root_dot_start_effect s

theorem absolute_host_name_spec (s : Slice U8) :
    fictionet_proto_domain_names.absolute_host_name s = ok (DomainNames.absoluteHostName s.val) := by
  rw [absolute_host_name_effect, isHostName_eq]; rfl

#print axioms preferred_name_spec
#print axioms absolute_host_name_spec

theorem dec_octet_spec (s : Slice U8) :
    fictionet_proto_domain_names.dec_octet s = ok (DomainNames.decOctet s.val) := by
  rw [dec_octet_effect, isDecOctet_eq]

theorem sni_host_name_spec (s : Slice U8) :
    fictionet_proto_domain_names.sni_host_name s = ok (DomainNames.sniHostName s.val) := by
  rw [sni_host_name_effect, isSniHostName_eq]

#print axioms sni_host_name_spec

end DomainNameSyntax
