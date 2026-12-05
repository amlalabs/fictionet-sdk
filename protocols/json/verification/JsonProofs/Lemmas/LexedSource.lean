module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.GeneralWord
public import JsonProofs.Lemmas.StringChunks
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical
import all JsonProofs.Lemmas.StringChunks
import Mathlib.Data.List.TakeWhile

public section

namespace JsonProtoSpec

open JsonProtoSpec.Runtime

inductive FixedToken : Token → List Char → Prop where
  | arrayOpen : FixedToken .leftBracket ['[']
  | arrayClose : FixedToken .rightBracket [']']
  | objectOpen : FixedToken .leftBrace ['{']
  | objectClose : FixedToken .rightBrace ['}']
  | comma : FixedToken .comma [',']
  | colon : FixedToken .colon [':']
  | null : FixedToken .null ['n', 'u', 'l', 'l']
  | false : FixedToken (.boolean false) ['f', 'a', 'l', 's', 'e']
  | true : FixedToken (.boolean true) ['t', 'r', 'u', 'e']

def profileNumber (canonical : Bool) : List Char → Option Decimal :=
  if canonical then canonicalNumber else generalNumber

def StartsOutsideNumber (source : List Char) : Prop :=
  ∀ c, source.head? = some c → numberChar c = false

/-- An independent token read records the source available to each Rust
scanner and identifies the exact suffix it must leave unread. -/
inductive TokenPrefix (canonical : Bool) : List Char → Token → List Char → Prop where
  | fixed (literal : FixedToken token word) : TokenPrefix canonical (word ++ rest) token rest
  | number (accepted : profileNumber canonical word = some value) (stops : StartsOutsideNumber rest) :
      TokenPrefix canonical (word ++ rest) (.number value) rest
  | string (accepted : readStringBody canonical source.length source = some (value, rest)) :
      TokenPrefix canonical ('"' :: source) (.string value) rest

private def profileToken (canonical : Bool) : List Char → Option (Token × List Char) :=
  readToken (fun chars => readStringBody canonical chars.length chars) (profileNumber canonical)

private theorem profile_token_prefix {canonical : Bool} {input rest : List Char} {token : Token}
    (parsed : profileToken canonical input = some (token, rest)) :
    TokenPrefix canonical input token rest := by
  unfold profileToken readToken at parsed
  split at parsed
  all_goals try contradiction
  all_goals try (solve
    | obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj parsed)
      first
      | exact .fixed .null
      | exact .fixed .true
      | exact .fixed .false
      | exact .fixed .arrayOpen
      | exact .fixed .arrayClose
      | exact .fixed .objectOpen
      | exact .fixed .objectClose
      | exact .fixed .comma
      | exact .fixed .colon)
  · rename_i source
    change ((readStringBody canonical source.length source).bind fun pair =>
      some (TokenOf.string pair.1, pair.2)) = _ at parsed
    cases found : readStringBody canonical source.length source with
    | none => simp [found] at parsed
    | some pair =>
      obtain ⟨value, tail⟩ := pair
      simp only [found, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at parsed
      obtain ⟨rfl, rfl⟩ := parsed
      exact .string found
  · change ((profileNumber canonical (input.takeWhile numberChar)).bind fun value =>
      some (TokenOf.number value, input.drop (input.takeWhile numberChar).length)) = _ at parsed
    cases found : profileNumber canonical (input.takeWhile numberChar) with
    | none => simp [found] at parsed
    | some value =>
      simp only [found, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at parsed
      obtain ⟨rfl, rfl⟩ := parsed
      have pieces := List.takeWhile_append_dropWhile (l := input) (p := numberChar)
      have dropped : input.drop (input.takeWhile numberChar).length = input.dropWhile numberChar := by
        have suffix := congrArg (List.drop (input.takeWhile numberChar).length) pieces
        simpa only [List.drop_left] using suffix.symm
      have split : input.takeWhile numberChar ++ input.drop (input.takeWhile numberChar).length = input := by
        rw [dropped]
        exact pieces
      have stops : StartsOutsideNumber (input.drop (input.takeWhile numberChar).length) := by
        intro c next
        rw [dropped] at next
        have read := List.head?_dropWhile_not numberChar input
        rw [next] at read
        exact read
      exact Eq.mp (congrArg (fun chars => TokenPrefix canonical chars (.number value)
        (input.drop (input.takeWhile numberChar).length)) split) (.number found stops)

private def profileTrim (canonical : Bool) (chars : List Char) : List Char :=
  if canonical then chars else chars.dropWhile whitespace

private theorem profile_trim_prefix (canonical : Bool) (chars : List Char) :
    ∃ spaces, chars = spaces ++ profileTrim canonical chars ∧
      (∀ c ∈ spaces, GeneralWhitespace c) ∧ (canonical = true → spaces = []) := by
  cases canonical
  · refine ⟨chars.takeWhile whitespace, List.takeWhile_append_dropWhile.symm,
      fun c member => ?_, fun impossible => by cases impossible⟩
    have allowed := List.mem_takeWhile_imp member
    simpa only [whitespace, GeneralWhitespace, Bool.or_eq_true, decide_eq_true_eq, or_assoc] using allowed
  · exact ⟨[], rfl, by simp, fun _ => rfl⟩

/-- The source intervals behind a complete independent lexical derivation.
Every token has permitted leading whitespace and the empty suffix may
contain only whitespace permitted by the same profile. -/
inductive LexedSource (canonical : Bool) : List Char → List Token → Prop where
  | done (spaces : ∀ c ∈ chars, GeneralWhitespace c) (canonicalEmpty : canonical = true → chars = []) :
      LexedSource canonical chars []
  | more (spaces : ∀ c ∈ leading, GeneralWhitespace c) (canonicalEmpty : canonical = true → leading = [])
      (head : TokenPrefix canonical source token rest) (tail : LexedSource canonical rest tokens) :
      LexedSource canonical (leading ++ source) (token :: tokens)

private theorem lexical_source {canonical : Bool} {chars : List Char} {tokens : List Token}
    (parsed : lexWithFuel (profileTrim canonical) (profileToken canonical) fuel chars = some tokens) :
    LexedSource canonical chars tokens := by
  induction fuel generalizing chars tokens with
  | zero =>
    simp only [lexWithFuel] at parsed
    split at parsed
    · rename_i empty
      cases parsed
      obtain ⟨spaces, shape, permitted, canonicalEmpty⟩ := profile_trim_prefix canonical chars
      rw [List.isEmpty_iff.mp empty, List.append_nil] at shape
      exact shape.symm ▸ .done permitted canonicalEmpty
    · contradiction
  | succ fuel ih =>
    simp only [lexWithFuel] at parsed
    split at parsed
    · rename_i empty
      cases parsed
      obtain ⟨spaces, shape, permitted, canonicalEmpty⟩ := profile_trim_prefix canonical chars
      rw [List.isEmpty_iff.mp empty, List.append_nil] at shape
      exact shape.symm ▸ .done permitted canonicalEmpty
    · cases found : profileToken canonical (profileTrim canonical chars) with
      | none => simp [found] at parsed
      | some pair =>
        obtain ⟨token, rest⟩ := pair
        cases continued : lexWithFuel (profileTrim canonical) (profileToken canonical) fuel rest with
        | none => simp [found, continued] at parsed
        | some tail =>
          have exactTokens : some (token :: tail) = some tokens := by
            simpa [found, continued] using parsed
          cases exactTokens
          obtain ⟨spaces, shape, permitted, canonicalEmpty⟩ := profile_trim_prefix canonical chars
          exact shape.symm ▸ .more permitted canonicalEmpty (profile_token_prefix found) (ih continued)

theorem canonical_tokens_source {chars : List Char} {tokens : List Token}
    (parsed : canonicalTokens chars = some tokens) : LexedSource true chars tokens :=
  lexical_source parsed

theorem general_tokens_source {chars : List Char} {tokens : List Token}
    (parsed : generalTokens chars = some tokens) : LexedSource false chars tokens :=
  lexical_source parsed

end JsonProtoSpec
