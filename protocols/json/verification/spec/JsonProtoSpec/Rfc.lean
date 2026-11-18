module

public import JsonProtoSpec.Lexical

public section

namespace JsonProtoSpec.Rfc

/-- RFC 8259 §§2–8 and §10. The wire grammar permits duplicate object names,
unpaired escaped surrogate code units, and numbers of arbitrary magnitude.
UTF-8 decoding states the encoding for exchange between open systems. -/
def JsonText (wire : ByteArray) (value : RfcValue) : Prop :=
  ∃ text tokens, String.fromUTF8? wire = some text ∧
    rfcTokens text.toList = some tokens ∧ DocumentOf tokens value

/-- RFC 8259 §8.1 permits receivers to disregard one initial BOM.
`JsonText` also gives the generator rule, which omits that BOM. -/
def AfterIgnoringBom (wire : ByteArray) (value : RfcValue) : Prop :=
  ∃ text tokens, String.fromUTF8? wire = some text ∧
    ∃ body, text.toList = '\ufeff' :: body ∧ rfcTokens body = some tokens ∧
      DocumentOf tokens value

@[expose] def InteroperableScalar (scalar : Char) : Prop :=
  let code := scalar.toNat
  ¬(0xfdd0 ≤ code ∧ code ≤ 0xfdef) ∧ code % 0x10000 < 0xfffe

/-- Resolve escaped code units to scalars for RFC 7493 §§2.1 and 2.3. -/
def decodeAtoms : List StringAtom → Option (List Char)
  | [] => some []
  | .scalar scalar :: tail => (decodeAtoms tail).map (scalar :: ·)
  | .codeUnit unit :: tail =>
    if unit < 0xd800 || (0xe000 ≤ unit && unit < 0x10000) then
      (decodeAtoms tail).map (Char.ofNat unit :: ·)
    else if unit < 0xdc00 then
      match tail with
      | .codeUnit low :: rest =>
        if 0xdc00 ≤ low && low < 0xe000 then
          let scalar := Char.ofNat (0x10000 + (unit - 0xd800) * 1024 + (low - 0xdc00))
          (decodeAtoms rest).map (scalar :: ·)
        else none
      | _ => none
    else none

def InteroperableText (atoms : List StringAtom) (scalars : List Char) : Prop :=
  decodeAtoms atoms = some scalars ∧ ∀ c ∈ scalars, InteroperableScalar c

inductive StringPosition where
  | root
  | element

mutual

/-- RFC 7493 §2.1 applies its string restrictions to names and to string
values inside arrays and objects. §2.3 compares names after unescaping. -/
inductive IJsonValue : StringPosition → RfcValue → Prop where
  | null : IJsonValue position .null
  | boolean : IJsonValue position (.boolean value)
  | number : IJsonValue position (.number value)
  | rootString : IJsonValue .root (.string atoms)
  | elementString : InteroperableText atoms scalars → IJsonValue .element (.string atoms)
  | array : IJsonItems items → IJsonValue position (.array items)
  | object : IJsonMembers members names → names.Nodup → IJsonValue position (.object members)

inductive IJsonItems : List RfcValue → Prop where
  | nil : IJsonItems []
  | cons : IJsonValue .element value → IJsonItems tail → IJsonItems (value :: tail)

inductive IJsonMembers : List (List StringAtom × RfcValue) → List (List Char) → Prop where
  | nil : IJsonMembers [] []
  | cons : InteroperableText atoms name → IJsonValue .element value → IJsonMembers tail names →
      IJsonMembers ((atoms, value) :: tail) (name :: names)

end

/-- The mandatory I-JSON wire and value requirements in RFC 7493 §2.
The numeric guidance in §2.2 is a separate sender recommendation. -/
def IJsonText (wire : ByteArray) (value : RfcValue) : Prop :=
  JsonText wire value ∧ IJsonValue .root value

/-- RFC 7493 §4.1 recommends a top-level object or array for legacy peers. -/
def RecommendedRoot : RfcValue → Prop
  | .object _ | .array _ => True
  | _ => False

theorem ijson_is_json (accepted : IJsonText wire value) : JsonText wire value := accepted.1

theorem ijson_names_distinct (object : IJsonValue position (.object members)) :
    ∃ names, IJsonMembers members names ∧ names.Nodup := by
  cases object with
  | object members distinct => exact ⟨_, members, distinct⟩

end JsonProtoSpec.Rfc
