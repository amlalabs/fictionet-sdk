module

public import JsonProofs.Lemmas.Interface
public import JsonProofs.Lemmas.CanonicalRfcLexical
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar
import all JsonProofs.Lemmas.Interface
import all JsonProofs.Lemmas.RfcLexical
import all JsonProtoSpec.Rfc

public section

namespace JsonProtoSpec

mutual

/-- The interface value has the same decimal meanings and source order as
the RFC value, with UTF-16 escape units resolved to Unicode scalars. -/
inductive RfcMeaning : Value → RfcValue → Prop where
  | null : RfcMeaning .null .null
  | boolean : RfcMeaning (.boolean value) (.boolean value)
  | number : RfcMeaning (.number value) (.number value)
  | string : Rfc.decodeAtoms atoms = some text → RfcMeaning (.string text) (.string atoms)
  | array : RfcItems items rfc → RfcMeaning (.array items) (.array rfc)
  | object : RfcMembers members rfc → RfcMeaning (.object members) (.object rfc)

inductive RfcItems : List Value → List RfcValue → Prop where
  | nil : RfcItems [] []
  | cons : RfcMeaning value rfc → RfcItems tail rfcTail →
      RfcItems (value :: tail) (rfc :: rfcTail)

inductive RfcMembers : List (List Char × Value) → List (List StringAtom × RfcValue) → Prop where
  | nil : RfcMembers [] []
  | cons : Rfc.decodeAtoms atoms = some name → RfcMeaning value rfc → RfcMembers tail rfcTail →
      RfcMembers ((name, value) :: tail) ((atoms, rfc) :: rfcTail)

end

private def RfcPhrase : (phrase : Phrase) → Meaning phrase →
    MeaningOf (List StringAtom) Decimal phrase → Prop
  | .value => RfcMeaning
  | .items | .afterItem => RfcItems
  | .members | .afterMember => RfcMembers

private theorem decode_null (decoded : decodeRfcToken rfc = some .null) : rfc = .null := by
  cases rfc <;> simp_all [decodeRfcToken]

private theorem decode_boolean (decoded : decodeRfcToken rfc = some (.boolean value)) :
    rfc = .boolean value := by
  cases rfc <;> simp_all [decodeRfcToken]

private theorem decode_number (decoded : decodeRfcToken rfc = some (.number value)) :
    rfc = .number value := by
  cases rfc <;> simp_all [decodeRfcToken]

private theorem decode_string (decoded : decodeRfcToken rfc = some (.string text)) :
    ∃ atoms, rfc = .string atoms ∧ Rfc.decodeAtoms atoms = some text := by
  cases rfc <;> simp_all [decodeRfcToken]

private theorem decode_leftBracket (decoded : decodeRfcToken rfc = some .leftBracket) :
    rfc = .leftBracket := by
  cases rfc <;> simp_all [decodeRfcToken]

private theorem decode_rightBracket (decoded : decodeRfcToken rfc = some .rightBracket) :
    rfc = .rightBracket := by
  cases rfc <;> simp_all [decodeRfcToken]

private theorem decode_leftBrace (decoded : decodeRfcToken rfc = some .leftBrace) :
    rfc = .leftBrace := by
  cases rfc <;> simp_all [decodeRfcToken]

private theorem decode_rightBrace (decoded : decodeRfcToken rfc = some .rightBrace) :
    rfc = .rightBrace := by
  cases rfc <;> simp_all [decodeRfcToken]

private theorem decode_comma (decoded : decodeRfcToken rfc = some .comma) :
    rfc = .comma := by
  cases rfc <;> simp_all [decodeRfcToken]

private theorem decode_colon (decoded : decodeRfcToken rfc = some .colon) :
    rfc = .colon := by
  cases rfc <;> simp_all [decodeRfcToken]

private structure ReadsRefinesRfc (phrase : Phrase) (wireTokens : List RfcToken) (value : Meaning phrase)
    (rest : List Token) (work : Nat) (rfcValue : MeaningOf (List StringAtom) Decimal phrase)
    (rfcRest : List RfcToken) : Prop where
  read : ReadsOf phrase wireTokens rfcValue rfcRest work
  meaning : RfcPhrase phrase value rfcValue
  aligned : RfcTokens rfcRest rest

private theorem reads_refines_rfc (parsed : Reads phrase tokens value rest work)
    (aligned : RfcTokens wireTokens tokens) :
    ∃ rfcValue rfcRest, ReadsRefinesRfc phrase wireTokens value rest work rfcValue rfcRest := by
  induction parsed generalizing wireTokens with
  | null =>
    cases aligned with
    | cons terminal tail =>
      cases decode_null terminal
      exact ⟨_, _, { read := .null, meaning := RfcMeaning.null, aligned := tail }⟩
  | boolean =>
    cases aligned with
    | cons terminal tail =>
      cases decode_boolean terminal
      exact ⟨_, _, { read := .boolean, meaning := RfcMeaning.boolean, aligned := tail }⟩
  | number =>
    cases aligned with
    | cons terminal tail =>
      cases decode_number terminal
      exact ⟨_, _, { read := .number, meaning := RfcMeaning.number, aligned := tail }⟩
  | string =>
    cases aligned with
    | cons terminal tail =>
      obtain ⟨atoms, rfl, decoded⟩ := decode_string terminal
      exact ⟨_, _, { read := .string, meaning := RfcMeaning.string decoded, aligned := tail }⟩
  | array _ ih =>
    cases aligned with
    | cons terminal tail =>
      cases decode_leftBracket terminal
      obtain ⟨items, remainder, h⟩ := ih tail
      exact ⟨_, _, { read := .array h.read, meaning := RfcMeaning.array h.meaning, aligned := h.aligned }⟩
  | object _ ih =>
    cases aligned with
    | cons terminal tail =>
      cases decode_leftBrace terminal
      obtain ⟨members, remainder, h⟩ := ih tail
      exact ⟨_, _, { read := .object h.read, meaning := RfcMeaning.object h.meaning, aligned := h.aligned }⟩
  | emptyItems =>
    cases aligned with
    | cons terminal tail =>
      cases decode_rightBracket terminal
      exact ⟨_, _, { read := .emptyItems, meaning := RfcItems.nil, aligned := tail }⟩
  | firstItem _ _ ihHead ihTail =>
    obtain ⟨item, suffix, hHead⟩ := ihHead aligned
    obtain ⟨items, remainder, hTail⟩ := ihTail hHead.aligned
    exact ⟨_, _, {
      read := .firstItem hHead.read hTail.read
      meaning := RfcItems.cons hHead.meaning hTail.meaning
      aligned := hTail.aligned
    }⟩
  | closeItems =>
    cases aligned with
    | cons terminal tail =>
      cases decode_rightBracket terminal
      exact ⟨_, _, { read := .closeItems, meaning := RfcItems.nil, aligned := tail }⟩
  | moreItems _ _ ihHead ihTail =>
    cases aligned with
    | cons terminal aligned =>
      cases decode_comma terminal
      obtain ⟨item, suffix, hHead⟩ := ihHead aligned
      obtain ⟨items, remainder, hTail⟩ := ihTail hHead.aligned
      exact ⟨_, _, {
        read := .moreItems hHead.read hTail.read
        meaning := RfcItems.cons hHead.meaning hTail.meaning
        aligned := hTail.aligned
      }⟩
  | emptyMembers =>
    cases aligned with
    | cons terminal tail =>
      cases decode_rightBrace terminal
      exact ⟨_, _, { read := .emptyMembers, meaning := RfcMembers.nil, aligned := tail }⟩
  | firstMember _ _ ihHead ihTail =>
    cases aligned with
    | cons name aligned =>
      obtain ⟨atoms, rfl, decodedName⟩ := decode_string name
      cases aligned with
      | cons colon aligned =>
        cases decode_colon colon
        obtain ⟨value, suffix, hHead⟩ := ihHead aligned
        obtain ⟨members, remainder, hTail⟩ := ihTail hHead.aligned
        exact ⟨_, _, {
          read := .firstMember hHead.read hTail.read
          meaning := RfcMembers.cons decodedName hHead.meaning hTail.meaning
          aligned := hTail.aligned
        }⟩
  | closeMembers =>
    cases aligned with
    | cons terminal tail =>
      cases decode_rightBrace terminal
      exact ⟨_, _, { read := .closeMembers, meaning := RfcMembers.nil, aligned := tail }⟩
  | moreMembers _ _ ihHead ihTail =>
    cases aligned with
    | cons comma aligned =>
      cases decode_comma comma
      cases aligned with
      | cons name aligned =>
        obtain ⟨atoms, rfl, decodedName⟩ := decode_string name
        cases aligned with
        | cons colon aligned =>
          cases decode_colon colon
          obtain ⟨value, suffix, hHead⟩ := ihHead aligned
          obtain ⟨members, remainder, hTail⟩ := ihTail hHead.aligned
          exact ⟨_, _, {
            read := .moreMembers hHead.read hTail.read
            meaning := RfcMembers.cons decodedName hHead.meaning hTail.meaning
            aligned := hTail.aligned
          }⟩

mutual

private theorem fits_ijson (fits : Fits limits canonical depth value count)
    (meaning : RfcMeaning value rfc) : Rfc.IJsonValue position rfc := by
  cases fits with
  | null => cases meaning; exact .null
  | boolean => cases meaning; exact .boolean
  | number => cases meaning; exact .number
  | string stringFits =>
    cases meaning with
    | string decoded =>
      cases position with
      | root => exact .rootString
      | element => exact .elementString ⟨decoded, stringFits.2⟩
  | array _ items =>
    cases meaning with
    | array meaning => exact .array (fits_items_ijson items meaning)
  | object _ _ distinct _ members =>
    cases meaning with
    | object meaning => exact .object (fits_members_ijson members meaning) distinct

private theorem fits_items_ijson (fits : FitsItems limits canonical depth items count)
    (meaning : RfcItems items rfc) : Rfc.IJsonItems rfc := by
  cases fits with
  | nil => cases meaning; exact .nil
  | cons child tail =>
    cases meaning with
    | cons head rest => exact .cons (fits_ijson child head) (fits_items_ijson tail rest)

private theorem fits_members_ijson (fits : FitsMembers limits canonical depth members count)
    (meaning : RfcMembers members rfc) : Rfc.IJsonMembers rfc (members.map Prod.fst) := by
  cases fits with
  | nil => cases meaning; exact .nil
  | cons nameFits child tail =>
    cases meaning with
    | cons decoded head rest =>
      exact .cons ⟨decoded, nameFits.2⟩ (fits_ijson child head) (fits_members_ijson tail rest)

end

structure DocumentRefinesIjson (limits : Limits) (canonical : Bool) (wireTokens : List RfcToken)
    (value : Value) (position : Rfc.StringPosition) (rfc : RfcValue) : Prop where
  derived : DocumentOf wireTokens rfc
  meaning : RfcMeaning value rfc
  conforms : Rfc.IJsonValue position rfc

theorem document_refines_ijson (within : Within limits canonical value)
    (document : Document tokens value) (aligned : RfcTokens wireTokens tokens) :
    ∃ rfc, DocumentRefinesIjson limits canonical wireTokens value position rfc := by
  obtain ⟨_, _, fits⟩ := within
  change ∃ work, Reads .value tokens value [] work at document
  obtain ⟨work, parsed⟩ := document
  obtain ⟨rfc, remainder, h⟩ := reads_refines_rfc parsed aligned
  cases h.aligned
  exact ⟨rfc, { derived := ⟨work, h.read⟩, meaning := h.meaning, conforms := fits_ijson fits h.meaning }⟩

theorem jsonText_of {wire : ByteArray} {value : RfcValue} (text : String) (tokens : List RfcToken)
    (utf8 : String.fromUTF8? wire = some text) (lexed : rfcTokens text.toList = some tokens)
    (derived : DocumentOf tokens value) : Rfc.JsonText wire value := by
  have body : String.fromUTF8? wire = some text ∧ rfcTokens text.toList = some tokens ∧
      DocumentOf tokens value := ⟨utf8, lexed, derived⟩
  exact ⟨text, tokens, body⟩

structure JsonTextWitness (wire : ByteArray) (value : RfcValue) (text : String)
    (tokens : List RfcToken) : Prop where
  utf8 : String.fromUTF8? wire = some text
  lexed : rfcTokens text.toList = some tokens
  derived : DocumentOf tokens value

private theorem jsonTextWitness_of_tail {wire : ByteArray} {value : RfcValue} {text : String}
    {tokens : List RfcToken}
    (rest : String.fromUTF8? wire = some text ∧ rfcTokens text.toList = some tokens ∧
      DocumentOf tokens value) : JsonTextWitness wire value text tokens := by
  obtain ⟨utf8, lexed, derived⟩ := rest
  exact { utf8 := utf8, lexed := lexed, derived := derived }

theorem jsonText_witness {wire : ByteArray} {value : RfcValue} (h : Rfc.JsonText wire value) :
    ∃ text tokens, JsonTextWitness wire value text tokens := by
  obtain ⟨text, tokens, rest⟩ := h
  exact ⟨text, tokens, jsonTextWitness_of_tail rest⟩

/-- Every bounded document in either mode is an I-JSON message with the
same value, including the meanings of escaped names and number lexemes. -/
theorem accepts_refines_ijson (accepted : Accepts limits canonical wire value) :
    ∃ rfc, Rfc.IJsonText wire rfc ∧ RfcMeaning value rfc := by
  obtain ⟨text, tokens, wireDecoded⟩ := accepted.decoded
  have lexical : ∃ wireTokens, rfcTokens text.toList = some wireTokens ∧
      RfcTokens wireTokens tokens := by
    cases canonical
    · exact generalTokens_refines_rfc wireDecoded.lexed
    · exact canonicalTokens_refines_rfc wireDecoded.lexed
  obtain ⟨wireTokens, lexed, aligned⟩ := lexical
  obtain ⟨rfc, refined⟩ :=
    document_refines_ijson accepted.within wireDecoded.document aligned
  exact ⟨rfc,
    ⟨jsonText_of text wireTokens wireDecoded.utf8 lexed refined.derived, refined.conforms⟩,
    refined.meaning⟩

end JsonProtoSpec
