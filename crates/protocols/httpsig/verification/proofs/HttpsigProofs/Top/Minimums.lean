module

public import HttpsigProofs.Lemmas.RoundTrip

@[expose] public section

/-! RFC 9651 §§3.1–3.3.7: the sizes every parser must support. The translated
parser sets no limit of its own. Its only bound is the caller's arena, and
one node per input octet plus two is always enough. -/

namespace HttpsigInterface

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

def BareWithin (c : Limits) : StructuredFields.Bare → Prop
  | .string value => value.length ≤ c.stringChars
  | .token value => value.length ≤ c.tokenChars
  | .bytes value => value.length ≤ c.decodedBytes
  | .date seconds => c.earliestDate ≤ seconds ∧ seconds ≤ c.latestDate
  | _ => True

def ParametersWithin (c : Limits) (parameters : StructuredFields.Parameters) : Prop :=
  parameters.length ≤ c.parameters ∧
    ∀ entry ∈ parameters, entry.1.length ≤ c.keyChars ∧ BareWithin c entry.2

def ItemWithin (c : Limits) (item : StructuredFields.Item) : Prop :=
  BareWithin c item.bare ∧ ParametersWithin c item.parameters

def MemberWithin (c : Limits) : StructuredFields.Member → Prop
  | .item value => ItemWithin c value
  | .inner values parameters =>
    values.length ≤ c.innerMembers ∧ (∀ value ∈ values, ItemWithin c value) ∧
      ParametersWithin c parameters

/-- A field value whose every size is within the limits `c`. -/
def FieldWithin (c : Limits) : StructuredFields.Field → Prop
  | .item value => ItemWithin c value
  | .list values => values.length ≤ c.listMembers ∧ ∀ member ∈ values, MemberWithin c member
  | .dictionary entries =>
    entries.length ≤ c.dictionaryMembers ∧
      ∀ entry ∈ entries, entry.1.length ≤ c.keyChars ∧ MemberWithin c entry.2

/-- The translated parser supports the domain `c`: it accepts every field
    value of the RFC grammar whose sizes are within `c` and represents its
    value, given an arena of the input length plus two nodes. -/
def Supports (c : Limits) : Prop :=
  ∀ (input : Slice U8) (nodes : Slice sf.Node) (kind : StructuredFields.Kind)
    (value : StructuredFields.Field),
    StructuredFields.parse kind (input.val.map charOf) = some value → FieldWithin c value →
    input.val.length + 1 < nodes.val.length →
    ∃ used out, sf.parse input (translatedKind kind) nodes = .ok (.Ok used, out) ∧
      FieldRepresents input used out 0#usize value

/-- The translated parser has no size limit of its own, so it supports every
    domain. -/
theorem supports_every_domain (c : Limits) : Supports c := by
  intro input nodes kind value accepted _ room
  obtain ⟨out, _, agrees⟩ := translated_field_grammar input nodes kind room
  rw [accepted] at agrees
  obtain ⟨used, run, _, _, model⟩ := agrees
  exact ⟨used, out, run, model⟩

/-- The sizes RFC 9651 names: 1024 List members (§3.1), 256 Inner List
    members (§3.1.1), 256 parameters and 64-character keys (§3.1.2), 1024
    Dictionary members (§3.2), 1024-character Strings (§3.3.3), 512-character
    Tokens (§3.3.4), 16384-octet Byte Sequences (§3.3.5) and Dates from year 1
    to year 9999 (§3.3.7). -/
def rfcMinimum : Limits where
  listMembers := 1024
  innerMembers := 256
  parameters := 256
  dictionaryMembers := 1024
  keyChars := 64
  stringChars := 1024
  tokenChars := 512
  decodedBytes := 16384
  earliestDate := -62135596800
  latestDate := 253402214400

theorem rfcMinimum_meets : MeetsMinimum rfcMinimum := by
  simp [MeetsMinimum, rfcMinimum]

/-- RFC 9651 §§3.1–3.3.7 "Parsers MUST support ...": the translated parser's
    supported domain meets every minimum. -/
theorem minimum_supported : ∃ c, MeetsMinimum c ∧ Supports c :=
  ⟨rfcMinimum, rfcMinimum_meets, supports_every_domain rfcMinimum⟩

end HttpsigInterface
