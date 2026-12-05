module

public import JsonProofs.Lemmas.RfcLexicalComplete
public import JsonProofs.Lemmas.RfcRefinement
public import JsonProofs.Lemmas.ParserReplay
public import JsonProofs.Lemmas.ParserSourceReadiness
public import JsonProofs.Lemmas.IndexedFits
import all JsonProtoSpec.Lexical
import all JsonProtoSpec.Rfc
import all JsonProtoSpec.Grammar
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProofs.Lemmas.RfcLexical
import all JsonProofs.Lemmas.Interface
import all JsonProofs.Lemmas.CanonicalWireTrace
import all JsonProofs.Lemmas.IndexedFits

/-! # The general decoder accepts every I-JSON text within its limits

RFC 8259 §9: a parser accepts every conforming text, within the limits it
sets on size, nesting, numbers and strings. The proof goes from the RFC side
to the profile (`General`), whose acceptance by the translated decoder is
`Runtime.general_decode_complete`. -/

@[expose] public section

namespace JsonProtoSpec

/-! ## Tokens of a document -/

/-- A token whose string or number meets the given limits. -/
def TokenWithin (number : Decimal → Prop) (string : List StringAtom → Prop) : RfcToken → Prop
  | .number value => number value
  | .string atoms => string atoms
  | _ => True

/-- `Rfc.Every` for each nonterminal's meaning. -/
def EveryPhrase (number : Decimal → Prop) (string : List StringAtom → Prop) :
    (phrase : Phrase) → MeaningOf (List StringAtom) Decimal phrase → Prop
  | .value => Rfc.Every number string
  | .items | .afterItem => fun items => ∀ item ∈ items, Rfc.Every number string item
  | .members | .afterMember => fun members =>
      ∀ member ∈ members, string member.1 ∧ Rfc.Every number string member.2

private theorem every_array {number string} {items : List RfcValue}
    (h : Rfc.Every number string (.array items)) : ∀ item ∈ items, Rfc.Every number string item := by
  cases h with
  | array h => exact h

private theorem every_object {number string} {members : List (List StringAtom × RfcValue)}
    (h : Rfc.Every number string (.object members)) :
    ∀ member ∈ members, string member.1 ∧ Rfc.Every number string member.2 := by
  cases h with
  | object names values => exact fun member m => ⟨names member m, values member m⟩

/-- Every token a derivation consumes meets the limits its meaning meets. -/
theorem reads_tokens_within {number string}
    (read : ReadsOf phrase input value rest work)
    (every : EveryPhrase number string phrase value) :
    ∃ consumed, input = consumed ++ rest ∧ ∀ token ∈ consumed, TokenWithin number string token := by
  induction read with
  | null => exact ⟨[.null], rfl, by simp [TokenWithin]⟩
  | boolean => exact ⟨[.boolean _], rfl, by simp [TokenWithin]⟩
  | number =>
    cases every with
    | number h => exact ⟨[.number _], rfl, by simpa [TokenWithin] using h⟩
  | string =>
    cases every with
    | string h => exact ⟨[.string _], rfl, by simpa [TokenWithin] using h⟩
  | array _ ih =>
    obtain ⟨consumed, rfl, within⟩ := ih (every_array every)
    exact ⟨.leftBracket :: consumed, rfl, by simpa [TokenWithin] using within⟩
  | object _ ih =>
    obtain ⟨consumed, rfl, within⟩ := ih (every_object every)
    exact ⟨.leftBrace :: consumed, rfl, by simpa [TokenWithin] using within⟩
  | emptyItems => exact ⟨[.rightBracket], rfl, by simp [TokenWithin]⟩
  | firstItem _ _ ihHead ihTail =>
    simp only [EveryPhrase, List.mem_cons, forall_eq_or_imp] at every
    obtain ⟨head, rfl, headWithin⟩ := ihHead every.1
    obtain ⟨tail, rfl, tailWithin⟩ := ihTail every.2
    exact ⟨head ++ tail, by simp, by
      intro token m
      rcases List.mem_append.mp m with m | m
      · exact headWithin token m
      · exact tailWithin token m⟩
  | closeItems => exact ⟨[.rightBracket], rfl, by simp [TokenWithin]⟩
  | moreItems _ _ ihHead ihTail =>
    simp only [EveryPhrase, List.mem_cons, forall_eq_or_imp] at every
    obtain ⟨head, rfl, headWithin⟩ := ihHead every.1
    obtain ⟨tail, rfl, tailWithin⟩ := ihTail every.2
    exact ⟨.comma :: (head ++ tail), by simp, by
      intro token m
      simp only [List.mem_cons, List.mem_append] at m
      rcases m with rfl | m | m
      · trivial
      · exact headWithin token m
      · exact tailWithin token m⟩
  | emptyMembers => exact ⟨[.rightBrace], rfl, by simp [TokenWithin]⟩
  | firstMember _ _ ihHead ihTail =>
    rename_i nm _ _
    simp only [EveryPhrase, List.mem_cons, forall_eq_or_imp] at every
    obtain ⟨⟨nameWithin, valueEvery⟩, restEvery⟩ := every
    obtain ⟨head, rfl, headWithin⟩ := ihHead valueEvery
    obtain ⟨tail, rfl, tailWithin⟩ := ihTail restEvery
    exact ⟨.string nm :: .colon :: (head ++ tail), by simp, by
      intro token m
      simp only [List.mem_cons, List.mem_append] at m
      rcases m with rfl | rfl | m | m
      · exact nameWithin
      · trivial
      · exact headWithin token m
      · exact tailWithin token m⟩
  | closeMembers => exact ⟨[.rightBrace], rfl, by simp [TokenWithin]⟩
  | moreMembers _ _ ihHead ihTail =>
    rename_i nm _ _
    simp only [EveryPhrase, List.mem_cons, forall_eq_or_imp] at every
    obtain ⟨⟨nameWithin, valueEvery⟩, restEvery⟩ := every
    obtain ⟨head, rfl, headWithin⟩ := ihHead valueEvery
    obtain ⟨tail, rfl, tailWithin⟩ := ihTail restEvery
    exact ⟨.comma :: .string nm :: .colon :: (head ++ tail), by simp, by
      intro token m
      simp only [List.mem_cons, List.mem_append] at m
      rcases m with rfl | rfl | rfl | m | m
      · trivial
      · exact nameWithin
      · trivial
      · exact headWithin token m
      · exact tailWithin token m⟩

/-- Tokens whose strings resolve have decoded counterparts. -/
theorem rfcTokens_resolve {string : List StringAtom → Prop}
    (resolves : ∀ atoms, string atoms → ∃ scalars, Rfc.decodeAtoms atoms = some scalars)
    (rfcs : List RfcToken) (within : ∀ token ∈ rfcs, TokenWithin number string token) :
    ∃ tokens, RfcTokens rfcs tokens := by
  induction rfcs with
  | nil => exact ⟨[], .nil⟩
  | cons rfc rest ih =>
    obtain ⟨tokens, tail⟩ := ih (fun token m => within token (by simp [m]))
    have head := within rfc (by simp)
    cases rfc with
    | string atoms =>
      obtain ⟨scalars, decoded⟩ := resolves atoms head
      exact ⟨.string scalars :: tokens, .cons (by simp [decodeRfcToken, decoded]) tail⟩
    | null => exact ⟨.null :: tokens, .cons rfl tail⟩
    | boolean b => exact ⟨.boolean b :: tokens, .cons rfl tail⟩
    | number n => exact ⟨.number n :: tokens, .cons rfl tail⟩
    | leftBracket => exact ⟨.leftBracket :: tokens, .cons rfl tail⟩
    | rightBracket => exact ⟨.rightBracket :: tokens, .cons rfl tail⟩
    | leftBrace => exact ⟨.leftBrace :: tokens, .cons rfl tail⟩
    | rightBrace => exact ⟨.rightBrace :: tokens, .cons rfl tail⟩
    | colon => exact ⟨.colon :: tokens, .cons rfl tail⟩
    | comma => exact ⟨.comma :: tokens, .cons rfl tail⟩

theorem RfcTokens.length_eq (aligned : RfcTokens rfcs tokens) : rfcs.length = tokens.length := by
  induction aligned with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-! ## The grammar, from RFC tokens to decoded tokens -/

/-- `RfcMeaning` for each nonterminal. -/
def MeaningPhrase : (phrase : Phrase) → Meaning phrase →
    MeaningOf (List StringAtom) Decimal phrase → Prop
  | .value => RfcMeaning
  | .items | .afterItem => RfcItems
  | .members | .afterMember => RfcMembers

private theorem decoded_terminal {rfc : RfcToken} {token : Token}
    (h : decodeRfcToken rfc = some token) :
    (rfc = .null → token = .null) ∧ (∀ b, rfc = .boolean b → token = .boolean b) ∧
    (∀ n, rfc = .number n → token = .number n) ∧
    (∀ atoms, rfc = .string atoms → ∃ s, Rfc.decodeAtoms atoms = some s ∧ token = .string s) ∧
    (rfc = .leftBracket → token = .leftBracket) ∧ (rfc = .rightBracket → token = .rightBracket) ∧
    (rfc = .leftBrace → token = .leftBrace) ∧ (rfc = .rightBrace → token = .rightBrace) ∧
    (rfc = .comma → token = .comma) ∧ (rfc = .colon → token = .colon) := by
  cases rfc <;> simp_all [decodeRfcToken]
  · obtain ⟨s, hs, rfl⟩ := h
    exact ⟨s, hs, rfl⟩

/-- The structural grammar reads the decoded tokens to the decoded value. -/
theorem reads_complete (read : ReadsOf phrase wire rfcValue rfcRest work)
    (aligned : RfcTokens wire tokens) :
    ∃ value rest, Reads phrase tokens value rest work ∧
      MeaningPhrase phrase value rfcValue ∧ RfcTokens rfcRest rest := by
  induction read generalizing tokens with
  | null =>
    cases aligned with
    | cons terminal tail =>
      cases (decoded_terminal terminal).1 rfl
      exact ⟨_, _, .null, RfcMeaning.null, tail⟩
  | boolean =>
    cases aligned with
    | cons terminal tail =>
      cases (decoded_terminal terminal).2.1 _ rfl
      exact ⟨_, _, .boolean, RfcMeaning.boolean, tail⟩
  | number =>
    cases aligned with
    | cons terminal tail =>
      cases (decoded_terminal terminal).2.2.1 _ rfl
      exact ⟨_, _, .number, RfcMeaning.number, tail⟩
  | string =>
    cases aligned with
    | cons terminal tail =>
      obtain ⟨s, decoded, rfl⟩ := (decoded_terminal terminal).2.2.2.1 _ rfl
      exact ⟨_, _, .string, RfcMeaning.string decoded, tail⟩
  | array _ ih =>
    cases aligned with
    | cons terminal tail =>
      cases (decoded_terminal terminal).2.2.2.2.1 rfl
      obtain ⟨items, remainder, read, meaning, alignedRest⟩ := ih tail
      exact ⟨_, _, .array read, RfcMeaning.array meaning, alignedRest⟩
  | object _ ih =>
    cases aligned with
    | cons terminal tail =>
      cases (decoded_terminal terminal).2.2.2.2.2.2.1 rfl
      obtain ⟨members, remainder, read, meaning, alignedRest⟩ := ih tail
      exact ⟨_, _, .object read, RfcMeaning.object meaning, alignedRest⟩
  | emptyItems =>
    cases aligned with
    | cons terminal tail =>
      cases (decoded_terminal terminal).2.2.2.2.2.1 rfl
      exact ⟨_, _, .emptyItems, RfcItems.nil, tail⟩
  | firstItem _ _ ihHead ihTail =>
    obtain ⟨item, suffix, readHead, head, alignedSuffix⟩ := ihHead aligned
    obtain ⟨items, remainder, readTail, tail, alignedRest⟩ := ihTail alignedSuffix
    exact ⟨_, _, .firstItem readHead readTail, RfcItems.cons head tail, alignedRest⟩
  | closeItems =>
    cases aligned with
    | cons terminal tail =>
      cases (decoded_terminal terminal).2.2.2.2.2.1 rfl
      exact ⟨_, _, .closeItems, RfcItems.nil, tail⟩
  | moreItems _ _ ihHead ihTail =>
    cases aligned with
    | cons terminal aligned =>
      cases (decoded_terminal terminal).2.2.2.2.2.2.2.2.1 rfl
      obtain ⟨item, suffix, readHead, head, alignedSuffix⟩ := ihHead aligned
      obtain ⟨items, remainder, readTail, tail, alignedRest⟩ := ihTail alignedSuffix
      exact ⟨_, _, .moreItems readHead readTail, RfcItems.cons head tail, alignedRest⟩
  | emptyMembers =>
    cases aligned with
    | cons terminal tail =>
      cases (decoded_terminal terminal).2.2.2.2.2.2.2.1 rfl
      exact ⟨_, _, .emptyMembers, RfcMembers.nil, tail⟩
  | firstMember _ _ ihHead ihTail =>
    cases aligned with
    | cons nameTerm aligned =>
      obtain ⟨s, decodedName, rfl⟩ := (decoded_terminal nameTerm).2.2.2.1 _ rfl
      cases aligned with
      | cons colon aligned =>
        cases (decoded_terminal colon).2.2.2.2.2.2.2.2.2 rfl
        obtain ⟨value, suffix, readHead, head, alignedSuffix⟩ := ihHead aligned
        obtain ⟨members, remainder, readTail, tail, alignedRest⟩ := ihTail alignedSuffix
        exact ⟨_, _, .firstMember readHead readTail,
          RfcMembers.cons decodedName head tail, alignedRest⟩
  | closeMembers =>
    cases aligned with
    | cons terminal tail =>
      cases (decoded_terminal terminal).2.2.2.2.2.2.2.1 rfl
      exact ⟨_, _, .closeMembers, RfcMembers.nil, tail⟩
  | moreMembers _ _ ihHead ihTail =>
    cases aligned with
    | cons comma aligned =>
      cases (decoded_terminal comma).2.2.2.2.2.2.2.2.1 rfl
      cases aligned with
      | cons nameTerm aligned =>
        obtain ⟨s, decodedName, rfl⟩ := (decoded_terminal nameTerm).2.2.2.1 _ rfl
        cases aligned with
        | cons colon aligned =>
          cases (decoded_terminal colon).2.2.2.2.2.2.2.2.2 rfl
          obtain ⟨value, suffix, readHead, head, alignedSuffix⟩ := ihHead aligned
          obtain ⟨members, remainder, readTail, tail, alignedRest⟩ := ihTail alignedSuffix
          exact ⟨_, _, .moreMembers readHead readTail,
            RfcMembers.cons decodedName head tail, alignedRest⟩

/-! ## The profile's budgets -/

/-- What the profile's budgets need of each nonterminal: the decoded value
fits at nesting `depth`, with no more value nodes, and for objects no more
members, than the tokens the derivation consumes. -/
def FitsMotive (limits : Limits) (bound : Nat) (number : Decimal → Prop)
    (string : List StringAtom → Prop) :
    (phrase : Phrase) → Meaning phrase → List Token → List Token → Prop
  | .value => fun value input rest =>
      ∀ rfc depth position, RfcMeaning value rfc → Rfc.IJsonValue position rfc →
        Rfc.Every number string rfc → depth + Rfc.depth rfc ≤ limits.depthMax →
        input.length ≤ bound →
        ∃ count, Fits limits false depth value count ∧ count + rest.length ≤ input.length
  | .items | .afterItem => fun items input rest =>
      ∀ rfcs depth, RfcItems items rfcs → Rfc.IJsonItems rfcs →
        (∀ item ∈ rfcs, Rfc.Every number string item) →
        depth + Rfc.depthItems rfcs ≤ limits.depthMax → input.length ≤ bound →
        ∃ count, FitsItems limits false depth items count ∧ count + rest.length ≤ input.length
  | .members | .afterMember => fun members input rest =>
      ∀ rfcs names depth, RfcMembers members rfcs → Rfc.IJsonMembers rfcs names →
        (∀ member ∈ rfcs, string member.1 ∧ Rfc.Every number string member.2) →
        depth + Rfc.depthMembers rfcs ≤ limits.depthMax → input.length ≤ bound →
        ∃ count, FitsMembers limits false depth members count ∧
          count + rest.length ≤ input.length ∧ members.length + rest.length ≤ input.length ∧
          members.map Prod.fst = names

theorem reads_fit {limits : Limits} {bound : Nat} {number : Decimal → Prop}
    {string : List StringAtom → Prop}
    (strings : ∀ atoms scalars, string atoms → Rfc.decodeAtoms atoms = some scalars →
      FitsString limits scalars)
    (members : bound ≤ limits.objectMembersMax)
    (read : Reads phrase input value rest work) :
    FitsMotive limits bound number string phrase value input rest := by
  induction read with
  | null =>
    intro rfc depth position meaning _ _ _ _
    exact ⟨1, .null, by simp only [List.length_cons]; omega⟩
  | boolean =>
    intro rfc depth position meaning _ _ _ _
    exact ⟨1, .boolean, by simp only [List.length_cons]; omega⟩
  | number =>
    intro rfc depth position meaning _ _ _ _
    exact ⟨1, .number, by simp only [List.length_cons]; omega⟩
  | string =>
    intro rfc depth position meaning _ every _ _
    cases meaning with
    | string decoded =>
      cases every with
      | string within =>
        exact ⟨1, .string (strings _ _ within decoded), by simp only [List.length_cons]; omega⟩
  | array _ ih =>
    intro rfc depth position meaning ijson every deep room
    cases meaning with
    | array items =>
      cases ijson with
      | array conforming =>
        simp only [Rfc.depth] at deep
        simp only [List.length_cons] at room
        obtain ⟨count, fits, used⟩ :=
          ih _ (depth + 1) items conforming (every_array every) (by omega) (by omega)
        exact ⟨count + 1, .array (by omega) fits, by simp; omega⟩
  | object _ ih =>
    intro rfc depth position meaning ijson every deep room
    cases meaning with
    | object entries =>
      cases ijson with
      | object conforming distinct =>
        simp only [Rfc.depth] at deep
        simp only [List.length_cons] at room
        obtain ⟨count, fits, used, length, names⟩ :=
          ih _ _ (depth + 1) entries conforming (every_object every) (by omega) (by omega)
        exact ⟨count + 1, .object (by omega) (by omega) (names ▸ distinct) (fun h => by cases h) fits,
          by simp; omega⟩
  | emptyItems =>
    intro rfcs depth meaning _ _ _ _
    cases meaning
    exact ⟨0, .nil, by simp⟩
  | firstItem _ _ ihHead ihTail =>
    intro rfcs depth meaning ijson every deep room
    cases meaning with
    | cons head tail =>
      cases ijson with
      | cons headConforms tailConforms =>
        simp only [Rfc.depthItems] at deep
        simp only [List.mem_cons, forall_eq_or_imp] at every
        obtain ⟨headCount, headFits, headUsed⟩ :=
          ihHead _ depth .element head headConforms every.1 (by omega) room
        obtain ⟨tailCount, tailFits, tailUsed⟩ :=
          ihTail _ depth tail tailConforms every.2 (by omega) (by omega)
        exact ⟨headCount + tailCount, .cons headFits tailFits, by omega⟩
  | closeItems =>
    intro rfcs depth meaning _ _ _ _
    cases meaning
    exact ⟨0, .nil, by simp⟩
  | moreItems _ _ ihHead ihTail =>
    intro rfcs depth meaning ijson every deep room
    cases meaning with
    | cons head tail =>
      cases ijson with
      | cons headConforms tailConforms =>
        simp only [Rfc.depthItems] at deep
        simp only [List.mem_cons, forall_eq_or_imp] at every
        simp only [List.length_cons] at room ⊢
        obtain ⟨headCount, headFits, headUsed⟩ :=
          ihHead _ depth .element head headConforms every.1 (by omega) (by omega)
        obtain ⟨tailCount, tailFits, tailUsed⟩ :=
          ihTail _ depth tail tailConforms every.2 (by omega) (by omega)
        exact ⟨headCount + tailCount, .cons headFits tailFits, by omega⟩
  | emptyMembers =>
    intro rfcs names depth meaning ijson _ _ _
    cases meaning
    cases ijson
    exact ⟨0, .nil, by simp, by simp, rfl⟩
  | firstMember _ _ ihHead ihTail =>
    intro rfcs names depth meaning ijson every deep room
    cases meaning with
    | cons decoded head tail =>
      cases ijson with
      | cons interoperable headConforms tailConforms =>
        obtain ⟨sameName, _⟩ := interoperable
        rw [decoded] at sameName
        cases sameName
        simp only [Rfc.depthMembers] at deep
        simp only [List.mem_cons, forall_eq_or_imp] at every
        simp only [List.length_cons] at room ⊢
        obtain ⟨headCount, headFits, headUsed⟩ :=
          ihHead _ depth .element head headConforms every.1.2 (by omega) (by omega)
        obtain ⟨tailCount, tailFits, tailUsed, tailLength, tailNames⟩ :=
          ihTail _ _ depth tail tailConforms every.2 (by omega) (by omega)
        exact ⟨headCount + tailCount,
          .cons (strings _ _ every.1.1 decoded) headFits tailFits, by omega,
          by omega,
          by simp [tailNames]⟩
  | closeMembers =>
    intro rfcs names depth meaning ijson _ _ _
    cases meaning
    cases ijson
    exact ⟨0, .nil, by simp, by simp, rfl⟩
  | moreMembers _ _ ihHead ihTail =>
    intro rfcs names depth meaning ijson every deep room
    cases meaning with
    | cons decoded head tail =>
      cases ijson with
      | cons interoperable headConforms tailConforms =>
        obtain ⟨sameName, _⟩ := interoperable
        rw [decoded] at sameName
        cases sameName
        simp only [Rfc.depthMembers] at deep
        simp only [List.mem_cons, forall_eq_or_imp] at every
        simp only [List.length_cons] at room ⊢
        obtain ⟨headCount, headFits, headUsed⟩ :=
          ihHead _ depth .element head headConforms every.1.2 (by omega) (by omega)
        obtain ⟨tailCount, tailFits, tailUsed, tailLength, tailNames⟩ :=
          ihTail _ _ depth tail tailConforms every.2 (by omega) (by omega)
        exact ⟨headCount + tailCount,
          .cons (strings _ _ every.1.1 decoded) headFits tailFits, by omega,
          by omega,
          by simp [tailNames]⟩

end JsonProtoSpec
