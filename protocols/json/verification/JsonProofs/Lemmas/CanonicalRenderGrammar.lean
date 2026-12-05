module

public import JsonProofs.Lemmas.CanonicalStringRender
public import JsonProofs.Lemmas.CanonicalTokenGrammar
public import JsonProofs.Lemmas.OrderedRender
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar
import all JsonProofs.Lemmas.Interface
import all JsonProofs.Lemmas.Render
import Mathlib.Data.List.Forall2

public section

namespace JsonProtoSpec

open JsonProtoSpec.Runtime

/-- Each decimal in the value is recovered by reading its canonical rendering. -/
inductive RenderableDecimals : Value → Prop where
  | null : RenderableDecimals .null
  | boolean : RenderableDecimals (.boolean value)
  | number (read : canonicalNumber (renderDecimal decimal) = some decimal) :
      RenderableDecimals (.number decimal)
  | string : RenderableDecimals (.string chars)
  | array (readable : ∀ child ∈ items, RenderableDecimals child) :
      RenderableDecimals (.array items)
  | object (readable : ∀ entry ∈ members, RenderableDecimals entry.2) :
      RenderableDecimals (.object members)

private theorem read_append (read : Reads phrase tokens meaning rest work) (suffix : List Token) :
    Reads phrase (tokens ++ suffix) meaning (rest ++ suffix) work := by
  induction read <;> constructor <;> assumption

private theorem escaped_length (chars : List Char) :
    chars.length ≤ (chars.flatMap escapeScalar).length := by
  induction chars with
  | nil => simp
  | cons c tail ih =>
    have positive : 0 < (escapeScalar c).length := by
      unfold escapeScalar
      split <;> first | decide | (split <;> simp)
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

private theorem render_string_word (chars : List Char) :
    CanonicalWord (.string chars) (renderString chars) := by
  apply CanonicalWord.string
  intro rest fuel enough
  obtain ⟨body, shape, reads⟩ := render_string_readable chars rest
  have same := List.cons.inj shape |>.2
  change _ ++ ['"'] = body at same
  rw [← List.singleton_append (x := '"'), ← List.append_assoc, same]
  exact reads fuel ((escaped_length chars).trans_lt enough)

private def afterSeparator (entries : List α) (separator : β) : List β :=
  if entries.isEmpty then [] else [separator]

private theorem intercalate_cons (word : List Char) (words : List (List Char)) :
    List.intercalate [','] (word :: words) =
      word ++ afterSeparator words ',' ++ List.intercalate [','] words := by
  cases words <;> simp [afterSeparator, List.intercalate_cons_cons, List.append_assoc]

private theorem separator_words (entries : List α) :
    List.Forall₂ CanonicalWord (afterSeparator entries .comma) (afterSeparator entries [',']) := by
  cases entries
  · exact .nil
  · exact .cons .comma .nil

mutual

private theorem render_value_words {limits : Limits} {depth count : Nat} {value : Value}
    (fits : Fits limits true depth value count) (decimals : RenderableDecimals value) :
    ∃ tokens words, words.flatten = renderValue value ∧ List.Forall₂ CanonicalWord tokens words ∧
      Document tokens value := by
  cases fits with
  | null => exact ⟨[.null], [['n', 'u', 'l', 'l']], by rw [renderValue]; rfl, .cons .null .nil, ⟨1, .null⟩⟩
  | @boolean _ b =>
    cases b
    · exact ⟨[.boolean false], [['f', 'a', 'l', 's', 'e']], by rw [renderValue]; rfl, .cons .false .nil, ⟨1, .boolean⟩⟩
    · exact ⟨[.boolean true], [['t', 'r', 'u', 'e']], by rw [renderValue]; rfl, .cons .true .nil, ⟨1, .boolean⟩⟩
  | @number _ decimal =>
    cases decimals with
    | number read =>
      exact ⟨[.number decimal], [renderDecimal decimal], by rw [renderValue]; simp, .cons (.number read) .nil,
        ⟨1, .number⟩⟩
  | @string chars _ =>
    exact ⟨[.string chars], [renderString chars], by rw [renderValue]; simp,
      .cons (render_string_word chars) .nil, ⟨1, .string⟩⟩
  | @array _ items _ _ children =>
    cases decimals with
    | array readable =>
      obtain ⟨tokens, words, text, spelling, ⟨work, first⟩, _⟩ := render_item_words children readable
      exact ⟨.leftBracket :: tokens, ['['] :: words, by simp [render_array_ordered, text],
        .cons .arrayOpen spelling, ⟨work + 1, .array first⟩⟩
  | @object _ entries _ _ _ _ sorted children =>
    cases decimals with
    | object readable =>
      have ordered := sorted rfl
      obtain ⟨tokens, words, text, spelling, ⟨work, first⟩, _⟩ := render_member_words children readable
      exact ⟨.leftBrace :: tokens, ['{'] :: words, by simp [render_object_ordered ordered, text],
        .cons .objectOpen spelling, ⟨work + 1, .object first⟩⟩
termination_by sizeOf value

private theorem render_item_words {limits : Limits} {depth count : Nat} {items : List Value}
    (fits : FitsItems limits true depth items count)
    (readable : ∀ child ∈ items, RenderableDecimals child) :
    ∃ tokens words, words.flatten = List.intercalate [','] (items.map renderValue) ++ [']'] ∧
      List.Forall₂ CanonicalWord tokens words ∧
      (∃ work, Reads .items tokens items [] work) ∧
      (∃ work, Reads .afterItem (afterSeparator items .comma ++ tokens) items [] work) := by
  cases fits with
  | nil => exact ⟨[.rightBracket], [[']']], rfl, .cons .arrayClose .nil, ⟨1, .emptyItems⟩, ⟨1, .closeItems⟩⟩
  | @cons _ child _ tail _ headFit tailFit =>
    obtain ⟨tokens, words, text, spelling, ⟨work, read⟩⟩ :=
      render_value_words headFit (readable child (by simp))
    obtain ⟨tailTokens, tailWords, tailText, tailSpelling, _, ⟨extra, after⟩⟩ :=
      render_item_words tailFit (fun item member => readable item (by simp [member]))
    let next := afterSeparator tail .comma ++ tailTokens
    have first := read_append read next
    change Reads .value _ _ next _ at first
    refine ⟨tokens ++ next, words ++ (afterSeparator tail [','] ++ tailWords), ?_,
      List.rel_append spelling (List.rel_append (separator_words tail) tailSpelling), ⟨_, .firstItem first after⟩,
      ⟨_, .moreItems first after⟩⟩
    simp [List.flatten_append, intercalate_cons, text, ← tailText, afterSeparator, List.append_assoc]
    cases tail <;> rfl
termination_by sizeOf items

private theorem render_member_words {limits : Limits} {depth count : Nat} {entries : List (List Char × Value)}
    (fits : FitsMembers limits true depth entries count)
    (readable : ∀ entry ∈ entries, RenderableDecimals entry.2) :
    ∃ tokens words, words.flatten = List.intercalate [','] (entries.map renderMember) ++ ['}'] ∧
      List.Forall₂ CanonicalWord tokens words ∧
      (∃ work, Reads .members tokens entries [] work) ∧
      (∃ work, Reads .afterMember (afterSeparator entries .comma ++ tokens) entries [] work) := by
  cases fits with
  | nil => exact ⟨[.rightBrace], [['}']], rfl, .cons .objectClose .nil, ⟨1, .emptyMembers⟩, ⟨1, .closeMembers⟩⟩
  | @cons key _ child _ tail _ _ headFit tailFit =>
    obtain ⟨tokens, words, text, spelling, ⟨work, read⟩⟩ :=
      render_value_words headFit (readable (key, child) (by simp))
    obtain ⟨tailTokens, tailWords, tailText, tailSpelling, _, ⟨extra, after⟩⟩ :=
      render_member_words tailFit (fun entry member => readable entry (by simp [member]))
    let next := afterSeparator tail .comma ++ tailTokens
    have first := read_append read next
    change Reads .value _ _ next _ at first
    refine ⟨.string key :: .colon :: (tokens ++ next),
      renderString key :: [':'] :: (words ++ (afterSeparator tail [','] ++ tailWords)), ?_,
      .cons (render_string_word key) (.cons .colon (List.rel_append spelling (List.rel_append (separator_words tail) tailSpelling))),
      ⟨_, .firstMember first after⟩, ⟨_, .moreMembers first after⟩⟩
    simp [List.flatten_append, intercalate_cons, renderMember, text, ← tailText, afterSeparator, List.append_assoc]
    cases tail <;> rfl
termination_by sizeOf entries

end

/-- A bounded value with canonical member order and readable decimals is
recovered by tokenizing and reading its canonical rendering. -/
theorem canonical_render_document {limits : Limits} {depth count : Nat} {value : Value}
    (fits : Fits limits true depth value count) (decimals : RenderableDecimals value) :
    ∃ tokens, canonicalTokens (renderValue value) = some tokens ∧ Document tokens value := by
  obtain ⟨tokens, words, text, spelling, document⟩ := render_value_words fits decimals
  exact ⟨tokens, text ▸ canonical_tokens_of_words spelling document, document⟩

end JsonProtoSpec
