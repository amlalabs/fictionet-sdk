module

public import JsonProtoSpec.Lexical

/-!
# JSON and I-JSON wire requirements

| RFC section | Requirement | Definition |
| --- | --- | --- |
| 8259 §§2–5 | A text is one value with the specified whitespace. Objects and arrays use the prescribed separators. Only the three lowercase literal names are allowed. | `JsonText`, `rfcTokens`, `ReadsOf` |
| 8259 §4 | Object names should be unique. | `RecommendedUniqueNames` |
| 8259 §6 | Numbers obey the decimal grammar, which excludes leading zeros, infinity and NaN. | `rfcNumber` |
| 8259 §7 | String quotes, backslash and U+0000–U+001F must be escaped within string contents. | `rfcTokens`, `rfcQuoted` |
| 8259 §8.1 | Open-system JSON uses UTF-8 and senders omit a byte-order mark. Receivers may ignore one initial mark. | `JsonText`, `AfterIgnoringBom` |
| 8259 §§9–10 | Receivers must accept the grammar subject to the stated implementation limits. Senders must conform to the grammar. | `JsonText` |
| 7493 §2.1 | I-JSON uses UTF-8. Names and strings inside containers must exclude surrogates and noncharacters after unescaping. | `IJsonText`, `InteroperableText`, `decodeAtoms` |
| 7493 §2.3 | Object names must be distinct after escape processing. | `IJsonMembers`, `IJsonValue.object` |
| 7493 §4.1 | Prefer array and object roots for legacy receivers. | `RecommendedRoot` |

RFC 7493 §2.2 gives guidance to senders about binary64 magnitude and precision.
RFC 8259 §9 permits receiver extensions and implementation limits. The
bounded interface specifies this codec's choices separately.
-/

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

private def utf16Units (value : Char) : List Nat :=
  let code := value.toNat
  if code < 0x10000 then [code]
  else [0xd800 + (code - 0x10000) / 1024, 0xdc00 + (code - 0x10000) % 1024]

/-- The code-unit comparison described by RFC 8259 §8.3 resolves escapes
before comparing names. A lone escaped code unit remains in the sequence. -/
def NameCodeUnits (atoms : List StringAtom) : List Nat :=
  atoms.flatMap fun atom => match atom with
    | .scalar value => utf16Units value
    | .codeUnit unit => [unit]

/-- RFC 8259 §4 recommends distinct names within each object. -/
def RecommendedUniqueNames (members : List (List StringAtom × RfcValue)) : Prop :=
  (members.map (fun member => NameCodeUnits member.1)).Nodup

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
