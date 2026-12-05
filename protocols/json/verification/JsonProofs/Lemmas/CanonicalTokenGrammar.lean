module

public import JsonProofs.Lemmas.CanonicalWord
public import JsonProofs.Lemmas.CanonicalNumberWire
import all JsonProofs.Lemmas.CanonicalNumberWire
import all JsonProofs.Lemmas.InterfaceLexical
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar
import all JsonProtoSpec.Lexical
import all JsonProofs.Lemmas.StringChunks
import all JsonProofs.Lemmas.TokenNumberBoundary
import Mathlib.Data.List.Chain

public section

namespace JsonProtoSpec

open JsonProtoSpec.Runtime

private theorem word_live (wordRead : CanonicalWord token word) : word ≠ [] := by
  cases wordRead with
  | number read =>
    intro empty
    simp [empty, canonicalNumber, sign] at read
  | _ => simp

private theorem words_length (wordsRead : List.Forall₂ CanonicalWord tokens words) :
    tokens.length ≤ words.flatten.length := by
  induction wordsRead with
  | nil => simp
  | cons wordRead _ ih =>
    have positive := List.length_pos_iff.mpr (word_live wordRead)
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

private theorem number_boundary_chars (wordsRead : List.Forall₂ CanonicalWord tokens words)
    (boundary : numberBoundary tokens) :
    words.flatten = [] ∨ words.flatten.head? = some ',' ∨
      words.flatten.head? = some ']' ∨ words.flatten.head? = some '}' := by
  cases wordsRead with
  | nil => exact Or.inl rfl
  | @cons token word tokens words wordRead _ =>
    have delimiter := boundary token (by simp)
    rcases delimiter with rfl | rfl | rfl <;> cases wordRead <;> simp

private theorem canonical_word_prefix (wordRead : CanonicalWord token word) (rest : List Char)
    (boundary : (∃ value, token = .number value) → rest = [] ∨ rest.head? = some ',' ∨
      rest.head? = some ']' ∨ rest.head? = some '}') :
    readCanonicalToken (word ++ rest) = some (token, rest) := by
  cases wordRead with
  | number read => exact canonical_number_token_prefix read (boundary ⟨_, rfl⟩)
  | @string body value read =>
    have enough : body.length < (body ++ '"' :: rest).length := by simp
    have quotedRead := read rest _ enough
    change quoted true _ _ = _ at quotedRead
    change canonicalToken ('"' :: (body ++ ['"']) ++ rest) = _
    rw [List.cons_append, List.append_assoc, canonicalToken, readToken]
    change (do
      let (decoded, suffix) ← quoted true (body ++ '"' :: rest).length (body ++ '"' :: rest)
      some (TokenOf.string decoded, suffix)) = _
    rw [quotedRead]
    rfl
  | _ => rfl

private theorem canonical_words_lex (wordsRead : List.Forall₂ CanonicalWord tokens words)
    (boundaries : tokens.IsChain numberSeparates) (enough : tokens.length ≤ fuel) :
    lexWithFuel id canonicalToken fuel words.flatten = some tokens := by
  induction wordsRead generalizing fuel with
  | nil => cases fuel <;> rfl
  | @cons token word tokens words wordRead wordsRead ih =>
    have following := List.isChain_cons.mp boundaries
    have step := canonical_word_prefix wordRead words.flatten (by
      rintro ⟨value, rfl⟩
      exact number_boundary_chars wordsRead following.1)
    change canonicalToken (word ++ words.flatten) = _ at step
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have suffixFuel : tokens.length ≤ fuel := by simp at enough; exact enough
      have more := ih following.2 suffixFuel
      have nonempty : (word ++ words.flatten).isEmpty = false := by
        apply List.isEmpty_eq_false_iff.mpr
        intro empty
        exact word_live wordRead (List.append_eq_nil_iff.mp empty).1
      rw [List.flatten_cons, lexWithFuel]
      simp only [id_eq, nonempty, Bool.false_eq_true, ↓reduceIte, step]
      change (do
        let suffix ← lexWithFuel id canonicalToken fuel words.flatten
        some (token :: suffix)) = _
      rw [more]
      rfl

/-- Canonical token spellings in a complete structural document concatenate
to a source that the independent canonical lexer reads as those same tokens. -/
theorem canonical_tokens_of_words (wordsRead : List.Forall₂ CanonicalWord tokens words)
    (document : Document tokens value) :
    canonicalTokens words.flatten = some tokens := by
  obtain ⟨work, read⟩ := document
  unfold canonicalTokens
  apply canonical_words_lex wordsRead
  · exact read_number_boundaries read (by simp [numberBoundary]) .nil
  · exact words_length wordsRead

end JsonProtoSpec
