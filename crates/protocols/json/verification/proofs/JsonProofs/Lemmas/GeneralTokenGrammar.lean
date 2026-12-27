module

public import JsonProofs.Lemmas.GeneralWord
public import JsonProofs.Lemmas.GeneralNumberReadiness
import all JsonProofs.Lemmas.GeneralNumberReadiness
import all JsonProofs.Lemmas.TokenNumberBoundary
import Mathlib.Data.List.Chain
import all JsonProofs.Lemmas.InterfaceLexical
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar
import all JsonProtoSpec.Lexical
import all JsonProofs.Lemmas.StringChunks

public section

namespace JsonProtoSpec

open JsonProtoSpec.Runtime

private theorem whitespace_chars {c : Char} (space : GeneralWhitespace c) :
    whitespace c = true ∧ numberChar c = false := by
  rcases space with rfl | rfl | rfl | rfl <;> decide

private theorem number_char_nonspace {c : Char} (numeric : numberChar c = true) :
    whitespace c = false := by
  cases space : whitespace c
  · rfl
  · have member : GeneralWhitespace c := by
      simpa [whitespace, GeneralWhitespace, Bool.or_eq_true, or_assoc] using space
    rw [(whitespace_chars member).2] at numeric
    contradiction

private theorem number_run_stops {rest : List Char}
    (boundary : ∀ c ∈ rest.head?, GeneralWhitespace c ∨ c = ',' ∨ c = ']' ∨ c = '}') :
    rest.takeWhile numberChar = [] := by
  cases rest with
  | nil => rfl
  | cons c tail =>
    rcases boundary c (by simp) with space | rfl | rfl | rfl
    · simp [(whitespace_chars space).2]
    all_goals rfl

/-- Read the first token with the independent general lexer. -/
def readGeneralToken (source : List Char) : Option (Token × List Char) :=
  generalToken source

/-- A general number leaves its delimiter or following whitespace intact. -/
theorem general_number_token_prefix {lexeme rest : List Char}
    (read : generalNumber lexeme = some decimal)
    (boundary : ∀ c ∈ rest.head?, GeneralWhitespace c ∨ c = ',' ∨ c = ']' ∨ c = '}') :
    readGeneralToken (lexeme ++ rest) = some (.number decimal, rest) := by
  have numberChars : ∀ c ∈ lexeme, numberChar c = true :=
    fun c member => (general_number_char_properties read c member).2
  have take : (lexeme ++ rest).takeWhile numberChar = lexeme := by
    rw [List.takeWhile_append_of_pos numberChars, number_run_stops boundary, List.append_nil]
  cases lexeme with
  | nil =>
    obtain ⟨syn⟩ := general_number_syntax read
    have empty : syn.whole = [] := by
      have shape := syn.shape
      simp only [List.nil_eq, List.append_eq_nil_iff] at shape
      exact shape.1.1.2
    exact (syn.whole_ne empty).elim
  | cons c tail =>
    have head := numberChars c (by simp)
    change generalToken (c :: (tail ++ rest)) = _
    rw [generalToken, readToken]
    · have taken : (c :: (tail ++ rest)).takeWhile numberChar = c :: tail := take
      simp [taken, read]
    case x_1 =>
      intro empty
      cases empty
    all_goals
      intro _ same
      rw [(List.cons.inj same).1] at head
      change false = true at head
      cases head

private theorem general_word_prefix (wordRead : GeneralWord token word) (rest : List Char)
    (boundary : (∃ value, token = .number value) →
      ∀ c ∈ rest.head?, GeneralWhitespace c ∨ c = ',' ∨ c = ']' ∨ c = '}') :
    readGeneralToken (word ++ rest) = some (token, rest) := by
  cases wordRead with
  | number read => exact general_number_token_prefix read (boundary ⟨_, rfl⟩)
  | @string body value read =>
    have enough : body.length < (body ++ '"' :: rest).length := by simp
    have quotedRead := read rest _ enough
    change quoted false _ _ = _ at quotedRead
    change generalToken ('"' :: (body ++ ['"']) ++ rest) = _
    rw [List.cons_append, List.append_assoc, generalToken, readToken]
    change (do
      let (decoded, suffix) ← quoted false (body ++ '"' :: rest).length (body ++ '"' :: rest)
      some (TokenOf.string decoded, suffix)) = _
    rw [quotedRead]
    rfl
  | _ => rfl

private theorem general_word_start (wordRead : GeneralWord token word) :
    ∃ c tail, word = c :: tail ∧ whitespace c = false := by
  cases wordRead with
  | @number word value read =>
    cases word with
    | nil => simp [generalNumber, numberParts, sign] at read
    | cons c tail =>
      exact ⟨c, tail, rfl, number_char_nonspace ((general_number_char_properties read c (by simp)).2)⟩
  | _ => exact ⟨_, _, rfl, by decide⟩

private theorem drop_spaces (spaces rest : List Char)
    (spacesOnly : ∀ c ∈ spaces, GeneralWhitespace c) :
    (spaces ++ rest).dropWhile whitespace = rest.dropWhile whitespace := by
  induction spaces with
  | nil => rfl
  | cons c tail ih =>
    change (c :: (tail ++ rest)).dropWhile whitespace = _
    rw [List.dropWhile_cons, ite_eq_left (whitespace_chars (spacesOnly c (by simp))).1]
    exact ih (fun item member => spacesOnly item (by simp [member]))

private theorem general_delimiter_head (wordRead : GeneralWord token word)
    (delim : numberDelimiter token) :
    ∀ c ∈ word.head?, c = ',' ∨ c = ']' ∨ c = '}' := by
  rcases delim with rfl | rfl | rfl <;> cases wordRead <;> simp

private theorem general_number_boundary_chars (wordsRead : List.Forall₂ GeneralLexeme tokens words)
    (boundary : numberBoundary tokens) (trailing : List Char)
    (trailingOnly : ∀ c ∈ trailing, GeneralWhitespace c) :
    ∀ c ∈ (words.flatten ++ trailing).head?, GeneralWhitespace c ∨ c = ',' ∨ c = ']' ∨ c = '}' := by
  cases wordsRead with
  | nil =>
    intro c member
    exact .inl (trailingOnly c (List.mem_of_mem_head? member))
  | @cons token spelling tokens words lexemeRead _ =>
    cases lexemeRead with
    | @spaced headSpaces _ word spacesOnly wordRead =>
      have delimiter := boundary token (by simp)
      intro c member
      cases headSpaces with
      | nil =>
        obtain ⟨head, tail, rfl, _⟩ := general_word_start wordRead
        have same : head = c := Option.some.inj member
        subst c
        exact .inr (general_delimiter_head wordRead delimiter head (by simp))
      | cons space spaces =>
        have same : space = c := Option.some.inj member
        subst c
        exact .inl (spacesOnly space (by simp))

private theorem general_words_length (wordsRead : List.Forall₂ GeneralLexeme tokens words) :
    tokens.length ≤ words.flatten.length := by
  induction wordsRead with
  | nil => simp
  | cons lexemeRead _ ih =>
    cases lexemeRead with
    | spaced _ wordRead =>
      obtain ⟨c, tail, rfl, _⟩ := general_word_start wordRead
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      omega

private theorem general_words_lex (wordsRead : List.Forall₂ GeneralLexeme tokens words)
    (boundaries : tokens.IsChain numberSeparates) (enough : tokens.length ≤ fuel)
    (trailing : List Char) (trailingOnly : ∀ c ∈ trailing, GeneralWhitespace c) :
    lexWithFuel (·.dropWhile whitespace) generalToken fuel (words.flatten ++ trailing) = some tokens := by
  induction wordsRead generalizing fuel with
  | nil =>
    have spacesTrimmed : trailing.dropWhile whitespace = [] := by
      simpa using drop_spaces trailing [] trailingOnly
    cases fuel <;> simp [lexWithFuel, spacesTrimmed]
  | @cons token spelling tokens words lexemeRead wordsRead ih =>
    have following := List.isChain_cons.mp boundaries
    cases lexemeRead with
    | @spaced spaces _ word spacesOnly wordRead =>
      let rest := words.flatten ++ trailing
      have step := general_word_prefix wordRead rest (by
        rintro ⟨value, rfl⟩
        exact general_number_boundary_chars wordsRead following.1 trailing trailingOnly)
      change generalToken (word ++ rest) = _ at step
      have trimmed :
          (((spaces ++ word) :: words).flatten ++ trailing).dropWhile whitespace = word ++ rest := by
        simp only [List.flatten_cons, List.append_assoc]
        rw [drop_spaces spaces _ spacesOnly]
        obtain ⟨c, tail, rfl, nonspace⟩ := general_word_start wordRead
        simp [nonspace, rest]
      cases fuel with
      | zero => simp at enough
      | succ fuel =>
        have more := ih following.2 (by simp at enough; exact enough)
        have nonempty : (word ++ rest).isEmpty = false := by
          obtain ⟨c, tail, rfl, _⟩ := general_word_start wordRead
          rfl
        rw [lexWithFuel]
        simp only [trimmed, nonempty, Bool.false_eq_true, ↓reduceIte, step]
        change (do
          let suffix ← lexWithFuel (·.dropWhile whitespace) generalToken fuel rest
          some (token :: suffix)) = _
        rw [more]
        rfl

/-- General JSON lexemes in a complete document, including their leading
whitespace and any trailing whitespace, lex to the same structural tokens. -/
theorem general_tokens_of_words (wordsRead : List.Forall₂ GeneralLexeme tokens words)
    (document : Document tokens value) (trailing : List Char)
    (trailingOnly : ∀ c ∈ trailing, GeneralWhitespace c) :
    generalTokens (words.flatten ++ trailing) = some tokens := by
  obtain ⟨work, read⟩ := document
  unfold generalTokens
  apply general_words_lex wordsRead _ _ trailing trailingOnly
  · exact read_number_boundaries read (by simp [numberBoundary]) .nil
  · have required := general_words_length wordsRead
    simp only [List.length_append]
    omega

end JsonProtoSpec
