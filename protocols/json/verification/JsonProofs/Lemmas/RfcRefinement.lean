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

private theorem reads_refines_rfc (parsed : Reads phrase tokens value rest work)
    (aligned : RfcTokens wireTokens tokens) :
    ∃ rfcValue rfcRest, ReadsOf phrase wireTokens rfcValue rfcRest work ∧
      RfcPhrase phrase value rfcValue ∧ RfcTokens rfcRest rest := by
  induction parsed generalizing wireTokens with
  | null =>
    cases aligned with
    | cons terminal tail =>
      cases decode_null terminal
      exact ⟨_, _, .null, RfcMeaning.null, tail⟩
  | boolean =>
    cases aligned with
    | cons terminal tail =>
      cases decode_boolean terminal
      exact ⟨_, _, .boolean, RfcMeaning.boolean, tail⟩
  | number =>
    cases aligned with
    | cons terminal tail =>
      cases decode_number terminal
      exact ⟨_, _, .number, RfcMeaning.number, tail⟩
  | string =>
    cases aligned with
    | cons terminal tail =>
      obtain ⟨atoms, rfl, decoded⟩ := decode_string terminal
      exact ⟨_, _, .string, RfcMeaning.string decoded, tail⟩
  | array _ ih =>
    cases aligned with
    | cons terminal tail =>
      cases decode_leftBracket terminal
      obtain ⟨items, remainder, read, meaning, alignedRest⟩ := ih tail
      exact ⟨_, _, .array read, RfcMeaning.array meaning, alignedRest⟩
  | object _ ih =>
    cases aligned with
    | cons terminal tail =>
      cases decode_leftBrace terminal
      obtain ⟨members, remainder, read, meaning, alignedRest⟩ := ih tail
      exact ⟨_, _, .object read, RfcMeaning.object meaning, alignedRest⟩
  | emptyItems =>
    cases aligned with
    | cons terminal tail =>
      cases decode_rightBracket terminal
      exact ⟨_, _, .emptyItems, RfcItems.nil, tail⟩
  | firstItem _ _ ihHead ihTail =>
    obtain ⟨item, suffix, readHead, head, alignedSuffix⟩ := ihHead aligned
    obtain ⟨items, remainder, readTail, tail, alignedRest⟩ := ihTail alignedSuffix
    exact ⟨_, _, .firstItem readHead readTail, RfcItems.cons head tail, alignedRest⟩
  | closeItems =>
    cases aligned with
    | cons terminal tail =>
      cases decode_rightBracket terminal
      exact ⟨_, _, .closeItems, RfcItems.nil, tail⟩
  | moreItems _ _ ihHead ihTail =>
    cases aligned with
    | cons terminal aligned =>
      cases decode_comma terminal
      obtain ⟨item, suffix, readHead, head, alignedSuffix⟩ := ihHead aligned
      obtain ⟨items, remainder, readTail, tail, alignedRest⟩ := ihTail alignedSuffix
      exact ⟨_, _, .moreItems readHead readTail, RfcItems.cons head tail, alignedRest⟩
  | emptyMembers =>
    cases aligned with
    | cons terminal tail =>
      cases decode_rightBrace terminal
      exact ⟨_, _, .emptyMembers, RfcMembers.nil, tail⟩
  | firstMember _ _ ihHead ihTail =>
    cases aligned with
    | cons name aligned =>
      obtain ⟨atoms, rfl, decodedName⟩ := decode_string name
      cases aligned with
      | cons colon aligned =>
        cases decode_colon colon
        obtain ⟨value, suffix, readHead, head, alignedSuffix⟩ := ihHead aligned
        obtain ⟨members, remainder, readTail, tail, alignedRest⟩ := ihTail alignedSuffix
        exact ⟨_, _, .firstMember readHead readTail,
          RfcMembers.cons decodedName head tail, alignedRest⟩
  | closeMembers =>
    cases aligned with
    | cons terminal tail =>
      cases decode_rightBrace terminal
      exact ⟨_, _, .closeMembers, RfcMembers.nil, tail⟩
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
          obtain ⟨value, suffix, readHead, head, alignedSuffix⟩ := ihHead aligned
          obtain ⟨members, remainder, readTail, tail, alignedRest⟩ := ihTail alignedSuffix
          exact ⟨_, _, .moreMembers readHead readTail,
            RfcMembers.cons decodedName head tail, alignedRest⟩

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

theorem document_refines_ijson (within : Within limits canonical value)
    (document : Document tokens value) (aligned : RfcTokens wireTokens tokens) :
    ∃ rfc, DocumentOf wireTokens rfc ∧ RfcMeaning value rfc ∧ Rfc.IJsonValue position rfc := by
  obtain ⟨_, _, fits⟩ := within
  change ∃ work, Reads .value tokens value [] work at document
  obtain ⟨work, parsed⟩ := document
  obtain ⟨rfc, remainder, read, meaning, alignedRest⟩ := reads_refines_rfc parsed aligned
  cases alignedRest
  exact ⟨rfc, ⟨work, read⟩, meaning, fits_ijson fits meaning⟩

/-- Every bounded document in either mode is an I-JSON message with the
same value, including the meanings of escaped names and number lexemes. -/
theorem accepts_refines_ijson (accepted : Accepts limits canonical wire value) :
    ∃ rfc, Rfc.IJsonText wire rfc ∧ RfcMeaning value rfc := by
  obtain ⟨_, text, tokens, utf8, parsed, document, within⟩ := accepted
  have lexical : ∃ wireTokens, rfcTokens text.toList = some wireTokens ∧
      RfcTokens wireTokens tokens := by
    cases canonical
    · exact generalTokens_refines_rfc parsed
    · exact canonicalTokens_refines_rfc parsed
  obtain ⟨wireTokens, lexed, aligned⟩ := lexical
  obtain ⟨rfc, derived, meaning, conforms⟩ := document_refines_ijson within document aligned
  exact ⟨rfc, ⟨⟨text, wireTokens, utf8, lexed, derived⟩, conforms⟩, meaning⟩

end JsonProtoSpec
