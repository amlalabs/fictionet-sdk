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
| 8259 §9 | A parser must accept every conforming text, within the limits it sets on size, depth, numbers and strings. | `ParserMust`, `Limits`, `WithinLimits` |
| 8259 §10 | A generator's output must conform to the grammar. | `GeneratorMust` |
| 7493 §2.1 | I-JSON uses UTF-8. Names and strings inside containers must exclude surrogates and noncharacters after unescaping. | `IJsonText`, `InteroperableText`, `decodeAtoms` |
| 7493 §2.3 | Object names must be distinct after escape processing. | `IJsonMembers`, `IJsonValue.object` |
| 7493 §4.1 | Prefer array and object roots for legacy receivers. | `RecommendedRoot` |

RFC 7493 §2.2 gives guidance to senders about binary64 magnitude and precision.
RFC 8259 §9 permits receiver extensions and implementation limits.
-/

public section

namespace JsonProtoSpec.Rfc

/- RFC text (verbatim):
RFC 8259 2:
     A JSON text is a serialized value.  Note that certain previous
     specifications of JSON constrained a JSON text to be an object or an
     array.  Implementations that generate only objects or arrays where a
     JSON text is called for will be interoperable in the sense that all
     implementations will accept these as conforming JSON texts.

        JSON-text = ws value ws

RFC 8259 8.1:
     JSON text exchanged between systems that are not part of a closed
     ecosystem MUST be encoded using UTF-8 [RFC3629].

RFC 8259 9:
     A JSON parser transforms a JSON text into another representation.  A
     JSON parser MUST accept all texts that conform to the JSON grammar.
     A JSON parser MAY accept non-JSON forms or extensions.

RFC 8259 10:
     A JSON generator produces JSON text.  The resulting text MUST
     strictly conform to the JSON grammar.

RFC 8259 8.2:
     However, the ABNF in this specification allows member names and
     string values to contain bit sequences that cannot encode Unicode
     characters; for example, "\uDEAD" (a single unpaired UTF-16
     surrogate).  Instances of this have been observed, for example, when
-/
/-- RFC 8259 §§2–8 and §10. The wire grammar permits duplicate object names,
unpaired escaped surrogate code units, and numbers of arbitrary magnitude.
UTF-8 decoding states the encoding for exchange between open systems. -/
def JsonText (wire : ByteArray) (value : RfcValue) : Prop :=
  ∃ text tokens, String.fromUTF8? wire = some text ∧
    rfcTokens text.toList = some tokens ∧ DocumentOf tokens value

/- RFC text (verbatim):
RFC 8259 9:
     An implementation may set limits on the size of texts that it
     accepts.  An implementation may set limits on the maximum depth of
     nesting.  An implementation may set limits on the range and precision
     of numbers.  An implementation may set limits on the length and
     character contents of strings.
-/
/-- The four kinds of limit RFC 8259 §9 lets a parser set. `none` sets no
limit on size or depth. -/
structure Limits where
  size : Option Nat
  depth : Option Nat
  number : Decimal → Prop
  string : List StringAtom → Prop

/- RFC text (verbatim):
RFC 8259 9:
     An implementation may set limits on the maximum depth of
     nesting.
-/
mutual
/-- Nesting depth: a scalar has depth 0, a container one more than its
deepest element. -/
def depth : RfcValue → Nat
  | .array items => depthItems items + 1
  | .object members => depthMembers members + 1
  | _ => 0

def depthItems : List RfcValue → Nat
  | [] => 0
  | value :: tail => max (depth value) (depthItems tail)

def depthMembers : List (List StringAtom × RfcValue) → Nat
  | [] => 0
  | (_, value) :: tail => max (depth value) (depthMembers tail)
end

/- RFC text (verbatim):
RFC 8259 9:
     An implementation may set limits on the range and precision
     of numbers.  An implementation may set limits on the length and
     character contents of strings.
-/
/-- Every number in the value meets `number` and every string, member names
included, meets `string`. -/
inductive Every (number : Decimal → Prop) (string : List StringAtom → Prop) : RfcValue → Prop where
  | null : Every number string .null
  | boolean : Every number string (.boolean value)
  | number : number value → Every number string (.number value)
  | string : string value → Every number string (.string value)
  | array : (∀ item ∈ items, Every number string item) → Every number string (.array items)
  | object : (∀ member ∈ members, string member.1) → (∀ member ∈ members, Every number string member.2) →
      Every number string (.object members)

/- RFC text (verbatim):
RFC 8259 9:
     An implementation may set limits on the size of texts that it
     accepts.  An implementation may set limits on the maximum depth of
     nesting.  An implementation may set limits on the range and precision
     of numbers.  An implementation may set limits on the length and
     character contents of strings.
-/
/-- A text and its value fall within a parser's limits. -/
def WithinLimits (limits : Limits) (wire : ByteArray) (value : RfcValue) : Prop :=
  (∀ size, limits.size = some size → wire.size ≤ size) ∧
  (∀ bound, limits.depth = some bound → depth value ≤ bound) ∧
  Every limits.number limits.string value

/- RFC text (verbatim):
RFC 8259 9:
     A JSON parser transforms a JSON text into another representation.  A
     JSON parser MUST accept all texts that conform to the JSON grammar.
     A JSON parser MAY accept non-JSON forms or extensions.

     An implementation may set limits on the size of texts that it
     accepts.  An implementation may set limits on the maximum depth of
     nesting.  An implementation may set limits on the range and precision
     of numbers.  An implementation may set limits on the length and
     character contents of strings.
-/
/-- RFC 8259 §9, the parser's obligation: every conforming text within the
parser's limits is accepted, and transformed into the value it denotes.
What the parser does with other input is its choice ("MAY accept non-JSON
forms or extensions"). -/
def ParserMust (limits : Limits) (parse : ByteArray → Option RfcValue) : Prop :=
  ∀ wire value, JsonText wire value → WithinLimits limits wire value → parse wire = some value

/- RFC text (verbatim):
RFC 8259 10:
     A JSON generator produces JSON text.  The resulting text MUST
     strictly conform to the JSON grammar.

RFC 8259 8.1:
     JSON text exchanged between systems that are not part of a closed
     ecosystem MUST be encoded using UTF-8 [RFC3629].

     Implementations MUST NOT add a byte order mark (U+FEFF) to the
     beginning of a networked-transmitted JSON text.
-/
/-- RFC 8259 §10, the generator's obligation: whatever it is given, its
output is a JSON text (UTF-8, no byte order mark, the grammar). -/
def GeneratorMust (generate : α → ByteArray) : Prop :=
  ∀ input, ∃ value, JsonText (generate input) value

/- RFC text (verbatim):
RFC 8259 8.1:
     Implementations MUST NOT add a byte order mark (U+FEFF) to the
     beginning of a networked-transmitted JSON text.  In the interests of
     interoperability, implementations that parse JSON texts MAY ignore
     the presence of a byte order mark rather than treating it as an
     error.
-/
/-- RFC 8259 §8.1 permits receivers to disregard one initial BOM.
`JsonText` also gives the generator rule, which omits that BOM. -/
def AfterIgnoringBom (wire : ByteArray) (value : RfcValue) : Prop :=
  ∃ text tokens, String.fromUTF8? wire = some text ∧
    ∃ body, text.toList = '\ufeff' :: body ∧ rfcTokens body = some tokens ∧
      DocumentOf tokens value

/- RFC text (verbatim):
RFC 8259 7:
     To escape an extended character that is not in the Basic Multilingual
     Plane, the character is represented as a 12-character sequence,
     encoding the UTF-16 surrogate pair.  So, for example, a string
     containing only the G clef character (U+1D11E) may be represented as
     "\uD834\uDD1E".
-/
private def utf16Units (value : Char) : List Nat :=
  let code := value.toNat
  if code < 0x10000 then [code]
  else [0xd800 + (code - 0x10000) / 1024, 0xdc00 + (code - 0x10000) % 1024]

/- RFC text (verbatim):
RFC 8259 8.3:
     Software implementations are typically required to test names of
     object members for equality.  Implementations that transform the
     textual representation into sequences of Unicode code units and then
     perform the comparison numerically, code unit by code unit, are
     interoperable in the sense that implementations will agree in all
     cases on equality or inequality of two strings.  For example,
     implementations that compare strings with escaped characters
     unconverted may incorrectly find that "a\\b" and "a\u005Cb" are not
     equal.
-/
/-- The code-unit comparison described by RFC 8259 §8.3 resolves escapes
before comparing names. A lone escaped code unit remains in the sequence. -/
def NameCodeUnits (atoms : List StringAtom) : List Nat :=
  atoms.flatMap fun atom => match atom with
    | .scalar value => utf16Units value
    | .codeUnit unit => [unit]

/- RFC text (verbatim):
RFC 8259 4:
     An object structure is represented as a pair of curly brackets
     surrounding zero or more name/value pairs (or members).  A name is a
     string.  A single colon comes after each name, separating the name
     from the value.  A single comma separates a value from a following
     name.  The names within an object SHOULD be unique.

        object = begin-object [ member *( value-separator member ) ]
                 end-object

        member = string name-separator value

     An object whose names are all unique is interoperable in the sense
     that all software implementations receiving that object will agree on
     the name-value mappings.  When the names within an object are not
     unique, the behavior of software that receives such an object is
     unpredictable.  Many implementations report the last name/value pair
     only.  Other implementations report an error or fail to parse the
-/
/-- RFC 8259 §4 recommends distinct names within each object. -/
def RecommendedUniqueNames (members : List (List StringAtom × RfcValue)) : Prop :=
  (members.map (fun member => NameCodeUnits member.1)).Nodup

/- RFC text (verbatim):
RFC 7493 2.1:
     Object member names, and string values in arrays and object members,
     MUST NOT include code points that identify Surrogates or
     Noncharacters as defined by [UNICODE].
-/
@[expose] def InteroperableScalar (scalar : Char) : Prop :=
  let code := scalar.toNat
  ¬(0xfdd0 ≤ code ∧ code ≤ 0xfdef) ∧ code % 0x10000 < 0xfffe

/- RFC text (verbatim):
RFC 7493 2.1:
     Object member names, and string values in arrays and object members,
     MUST NOT include code points that identify Surrogates or
     Noncharacters as defined by [UNICODE].

     This applies both to characters encoded directly in UTF-8 and to
     those which are escaped; thus, "\uDEAD" is invalid because it is an
     unpaired surrogate, while "\uD800\uDEAD" would be legal.

RFC 7493 2.3:
     Objects in I-JSON messages MUST NOT have members with duplicate
     names.  In this context, "duplicate" means that the names, after
     processing any escaped characters, are identical sequences of Unicode
     characters.

RFC 8259 7:
     To escape an extended character that is not in the Basic Multilingual
     Plane, the character is represented as a 12-character sequence,
     encoding the UTF-16 surrogate pair.  So, for example, a string
     containing only the G clef character (U+1D11E) may be represented as
     "\uD834\uDD1E".
-/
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

/- RFC text (verbatim):
RFC 7493 2.1:
     Object member names, and string values in arrays and object members,
     MUST NOT include code points that identify Surrogates or
     Noncharacters as defined by [UNICODE].

     This applies both to characters encoded directly in UTF-8 and to
     those which are escaped; thus, "\uDEAD" is invalid because it is an
     unpaired surrogate, while "\uD800\uDEAD" would be legal.
-/
def InteroperableText (atoms : List StringAtom) (scalars : List Char) : Prop :=
  decodeAtoms atoms = some scalars ∧ ∀ c ∈ scalars, InteroperableScalar c

/- RFC text (verbatim):
RFC 7493 2.1:
     Object member names, and string values in arrays and object members,
     MUST NOT include code points that identify Surrogates or
     Noncharacters as defined by [UNICODE].
-/
inductive StringPosition where
  | root
  | element

mutual

/- RFC text (verbatim):
RFC 7493 2.1:
     Object member names, and string values in arrays and object members,
     MUST NOT include code points that identify Surrogates or
     Noncharacters as defined by [UNICODE].

     This applies both to characters encoded directly in UTF-8 and to
     those which are escaped; thus, "\uDEAD" is invalid because it is an
     unpaired surrogate, while "\uD800\uDEAD" would be legal.

RFC 7493 2.3:
     Objects in I-JSON messages MUST NOT have members with duplicate
     names.  In this context, "duplicate" means that the names, after
     processing any escaped characters, are identical sequences of Unicode
     characters.
-/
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

/- RFC text (verbatim):
RFC 7493 2.1:
     Object member names, and string values in arrays and object members,
     MUST NOT include code points that identify Surrogates or
     Noncharacters as defined by [UNICODE].
-/
inductive IJsonItems : List RfcValue → Prop where
  | nil : IJsonItems []
  | cons : IJsonValue .element value → IJsonItems tail → IJsonItems (value :: tail)

/- RFC text (verbatim):
RFC 7493 2.1:
     Object member names, and string values in arrays and object members,
     MUST NOT include code points that identify Surrogates or
     Noncharacters as defined by [UNICODE].

RFC 7493 2.3:
     Objects in I-JSON messages MUST NOT have members with duplicate
     names.  In this context, "duplicate" means that the names, after
     processing any escaped characters, are identical sequences of Unicode
     characters.
-/
inductive IJsonMembers : List (List StringAtom × RfcValue) → List (List Char) → Prop where
  | nil : IJsonMembers [] []
  | cons : InteroperableText atoms name → IJsonValue .element value → IJsonMembers tail names →
      IJsonMembers ((atoms, value) :: tail) (name :: names)

end

/- RFC text (verbatim):
RFC 7493 2:
     An I-JSON message is a JSON text, as defined by RFC 7159.

RFC 7493 2.1:
     I-JSON messages MUST be encoded using UTF-8 [RFC3629].
-/
/-- The mandatory I-JSON wire and value requirements in RFC 7493 §2.
The numeric guidance in §2.2 is a separate sender recommendation. -/
def IJsonText (wire : ByteArray) (value : RfcValue) : Prop :=
  JsonText wire value ∧ IJsonValue .root value

/- RFC text (verbatim):
RFC 7493 4.1:
     An I-JSON message can be any JSON value.  However, there are software
     implementations, coded to the older specification [RFC4627], which
     only accept JSON objects or JSON arrays at the top level of JSON
     texts.  For maximum interoperability with such implementations,
     protocol designers SHOULD NOT use top-level JSON texts that are
     neither objects nor arrays.
-/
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
