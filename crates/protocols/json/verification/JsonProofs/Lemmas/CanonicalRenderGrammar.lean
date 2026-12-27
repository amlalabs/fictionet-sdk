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

private structure RenderValueWords (value : Value) where
  tokens : List Token
  words : List (List Char)
  flatten_eq : words.flatten = renderValue value
  spelling : List.Forall₂ CanonicalWord tokens words
  document : Document tokens value

private structure RenderItemsWords (items : List Value) where
  tokens : List Token
  words : List (List Char)
  flatten_eq : words.flatten = List.intercalate [','] (items.map renderValue) ++ [']']
  spelling : List.Forall₂ CanonicalWord tokens words
  reads_items : ∃ work, Reads .items tokens items [] work
  reads_after : ∃ work, Reads .afterItem (afterSeparator items .comma ++ tokens) items [] work

private structure RenderMembersWords (entries : List (List Char × Value)) where
  tokens : List Token
  words : List (List Char)
  flatten_eq : words.flatten = List.intercalate [','] (entries.map renderMember) ++ ['}']
  spelling : List.Forall₂ CanonicalWord tokens words
  reads_members : ∃ work, Reads .members tokens entries [] work
  reads_after : ∃ work, Reads .afterMember (afterSeparator entries .comma ++ tokens) entries [] work

mutual

private theorem render_value_words {limits : Limits} {depth count : Nat} {value : Value}
    (fits : Fits limits true depth value count) (decimals : RenderableDecimals value) :
    Nonempty (RenderValueWords value) := by
  cases fits with
  | null =>
    exact ⟨{
      tokens := [.null]
      words := [['n', 'u', 'l', 'l']]
      flatten_eq := by rw [renderValue]; rfl
      spelling := .cons .null .nil
      document := ⟨1, .null⟩
    }⟩
  | @boolean _ b =>
    cases b
    · exact ⟨{
        tokens := [.boolean false]
        words := [['f', 'a', 'l', 's', 'e']]
        flatten_eq := by rw [renderValue]; rfl
        spelling := .cons .false .nil
        document := ⟨1, .boolean⟩
      }⟩
    · exact ⟨{
        tokens := [.boolean true]
        words := [['t', 'r', 'u', 'e']]
        flatten_eq := by rw [renderValue]; rfl
        spelling := .cons .true .nil
        document := ⟨1, .boolean⟩
      }⟩
  | @number _ decimal =>
    cases decimals with
    | number read =>
      exact ⟨{
        tokens := [.number decimal]
        words := [renderDecimal decimal]
        flatten_eq := by rw [renderValue]; simp
        spelling := .cons (.number read) .nil
        document := ⟨1, .number⟩
      }⟩
  | @string chars _ =>
    exact ⟨{
      tokens := [.string chars]
      words := [renderString chars]
      flatten_eq := by rw [renderValue]; simp
      spelling := .cons (render_string_word chars) .nil
      document := ⟨1, .string⟩
    }⟩
  | @array _ items _ _ children =>
    cases decimals with
    | array readable =>
      obtain ⟨rwItems⟩ := render_item_words children readable
      obtain ⟨work, first⟩ := rwItems.reads_items
      exact ⟨{
        tokens := .leftBracket :: rwItems.tokens
        words := ['['] :: rwItems.words
        flatten_eq := by simp [render_array_ordered, rwItems.flatten_eq]
        spelling := .cons .arrayOpen rwItems.spelling
        document := ⟨work + 1, .array first⟩
      }⟩
  | @object _ entries _ _ _ _ sorted children =>
    cases decimals with
    | object readable =>
      have ordered := sorted rfl
      obtain ⟨rwMembers⟩ := render_member_words children readable
      obtain ⟨work, first⟩ := rwMembers.reads_members
      exact ⟨{
        tokens := .leftBrace :: rwMembers.tokens
        words := ['{'] :: rwMembers.words
        flatten_eq := by simp [render_object_ordered ordered, rwMembers.flatten_eq]
        spelling := .cons .objectOpen rwMembers.spelling
        document := ⟨work + 1, .object first⟩
      }⟩
termination_by sizeOf value

private theorem render_item_words {limits : Limits} {depth count : Nat} {items : List Value}
    (fits : FitsItems limits true depth items count)
    (readable : ∀ child ∈ items, RenderableDecimals child) :
    Nonempty (RenderItemsWords items) := by
  cases fits with
  | nil =>
    exact ⟨{
      tokens := [.rightBracket]
      words := [[']']]
      flatten_eq := rfl
      spelling := .cons .arrayClose .nil
      reads_items := ⟨1, .emptyItems⟩
      reads_after := ⟨1, .closeItems⟩
    }⟩
  | @cons _ child _ tail _ headFit tailFit =>
    obtain ⟨hd⟩ := render_value_words headFit (readable child (by simp))
    obtain ⟨work, read⟩ := hd.document
    obtain ⟨tl⟩ := render_item_words tailFit (fun item member => readable item (by simp [member]))
    obtain ⟨extra, after⟩ := tl.reads_after
    let next := afterSeparator tail .comma ++ tl.tokens
    have first := read_append read next
    change Reads .value _ _ next _ at first
    exact ⟨{
      tokens := hd.tokens ++ next
      words := hd.words ++ (afterSeparator tail [','] ++ tl.words)
      flatten_eq := by
        simp [List.flatten_append, intercalate_cons, hd.flatten_eq, ← tl.flatten_eq, afterSeparator, List.append_assoc]
        cases tail <;> rfl
      spelling := List.rel_append hd.spelling (List.rel_append (separator_words tail) tl.spelling)
      reads_items := ⟨_, .firstItem first after⟩
      reads_after := ⟨_, .moreItems first after⟩
    }⟩
termination_by sizeOf items

private theorem render_member_words {limits : Limits} {depth count : Nat} {entries : List (List Char × Value)}
    (fits : FitsMembers limits true depth entries count)
    (readable : ∀ entry ∈ entries, RenderableDecimals entry.2) :
    Nonempty (RenderMembersWords entries) := by
  cases fits with
  | nil =>
    exact ⟨{
      tokens := [.rightBrace]
      words := [['}']]
      flatten_eq := rfl
      spelling := .cons .objectClose .nil
      reads_members := ⟨1, .emptyMembers⟩
      reads_after := ⟨1, .closeMembers⟩
    }⟩
  | @cons key _ child _ tail _ _ headFit tailFit =>
    obtain ⟨hd⟩ := render_value_words headFit (readable (key, child) (by simp))
    obtain ⟨work, read⟩ := hd.document
    obtain ⟨tl⟩ := render_member_words tailFit (fun entry member => readable entry (by simp [member]))
    obtain ⟨extra, after⟩ := tl.reads_after
    let next := afterSeparator tail .comma ++ tl.tokens
    have first := read_append read next
    change Reads .value _ _ next _ at first
    exact ⟨{
      tokens := .string key :: .colon :: (hd.tokens ++ next)
      words := renderString key :: [':'] :: (hd.words ++ (afterSeparator tail [','] ++ tl.words))
      flatten_eq := by
        simp [List.flatten_append, intercalate_cons, renderMember, hd.flatten_eq, ← tl.flatten_eq, afterSeparator,
          List.append_assoc]
        cases tail <;> rfl
      spelling := .cons (render_string_word key)
        (.cons .colon (List.rel_append hd.spelling (List.rel_append (separator_words tail) tl.spelling)))
      reads_members := ⟨_, .firstMember first after⟩
      reads_after := ⟨_, .moreMembers first after⟩
    }⟩
termination_by sizeOf entries

end

/-- A bounded value with canonical member order and readable decimals is
recovered by tokenizing and reading its canonical rendering. -/
theorem canonical_render_document {limits : Limits} {depth count : Nat} {value : Value}
    (fits : Fits limits true depth value count) (decimals : RenderableDecimals value) :
    ∃ tokens, canonicalTokens (renderValue value) = some tokens ∧ Document tokens value := by
  obtain ⟨rwVal⟩ := render_value_words fits decimals
  exact ⟨rwVal.tokens, rwVal.flatten_eq ▸ canonical_tokens_of_words rwVal.spelling rwVal.document, rwVal.document⟩

end JsonProtoSpec
