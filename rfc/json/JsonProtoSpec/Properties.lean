module

public import JsonProtoSpec.Rfc
public import JsonProtoSpec.Decision
import all JsonProtoSpec.Lexical
import all JsonProtoSpec.Grammar
import all JsonProtoSpec.Rfc

/-!
# Properties of the JSON specification by itself

RFC 8259 states two obligations that act: a parser MUST accept every
conforming text (§9), and a generator's output MUST conform (§10). Both are in
`Rfc.lean` (`ParserMust`, `GeneratorMust`). This file proves, from the
specification alone:

* Satisfiable. `parse` meets `ParserMust` under every choice of limits, and
  `generate` meets `GeneratorMust`. Neither is idle: the parser that accepts
  nothing and the generator that writes nothing fail them.
* Wire format. `parse` accepts exactly the conforming texts (`parse_iff`). A
  text has one meaning (`jsonText_functional`). Generating a value and reading
  it back gives the value (`generate_jsonText`), for every value a text can
  carry (`jsonText_generate`).
-/

public section

namespace JsonProtoSpec.Properties

open JsonProtoSpec JsonProtoSpec.Rfc

/-! ## The parser -/

/-- RFC 8259 §8.1 (UTF-8), then the §§2–7 tokens, then the §2 document. -/
def parse (wire : ByteArray) : Option RfcValue := do
  let text ← String.fromUTF8? wire
  let tokens ← rfcTokens text.toList
  readDocument tokens

theorem parse_iff : parse wire = some value ↔ JsonText wire value := by
  unfold parse JsonText
  cases decoded : String.fromUTF8? wire with
  | none => simp
  | some text =>
    cases lexed : rfcTokens text.toList with
    | none => simp [lexed]
    | some tokens => simp [lexed, readDocument_iff]

/-- A conforming text has exactly one meaning. -/
theorem jsonText_functional (left : JsonText wire value) (right : JsonText wire other) :
    value = other := by
  have := (parse_iff.mpr left).symm.trans (parse_iff.mpr right)
  simpa using this

/-- `parse` meets RFC 8259 §9 whatever limits the parser sets, including none. -/
theorem parse_parserMust (limits : Limits) : ParserMust limits parse :=
  fun _ _ text _ => parse_iff.mpr text

/-! ## Numbers

The generator writes a nonzero number as its coefficient with no trailing
zero, then `e` and the scale: `-12e-3` for -0.012. -/

/-- The digit `d` (below ten). -/
def digitChar (d : Nat) : Char := Char.ofNat (48 + d)

/-- The decimal digits of `n`, most significant first, no leading zero. -/
def decChars (n : Nat) : List Char :=
  if n < 10 then [digitChar n] else decChars (n / 10) ++ [digitChar (n % 10)]
termination_by n
decreasing_by omega

/-- Moves trailing zeros of the coefficient into the scale. -/
def strip (coefficient : Nat) (scale : Int) : Nat × Int :=
  if coefficient ≠ 0 ∧ coefficient % 10 = 0 then strip (coefficient / 10) (scale + 1)
  else (coefficient, scale)
termination_by coefficient
decreasing_by omega

/-- The form the lexer gives a number: zero, or a coefficient that is
positive and has no trailing zero. -/
def normalDecimal : Decimal → Decimal
  | .zero => .zero
  | .nonzero negative coefficient scale =>
    if coefficient = 0 then .zero
    else .nonzero negative (strip coefficient scale).1 (strip coefficient scale).2

/-- The characters of a number. -/
def numberChars (number : Decimal) : List Char :=
  match normalDecimal number with
  | .zero => ['0']
  | .nonzero negative coefficient scale =>
    (if negative then ['-'] else []) ++ decChars coefficient ++
      'e' :: ((if scale < 0 then ['-'] else []) ++ decChars scale.natAbs)

private theorem digitChar_facts : ∀ d, d < 10 →
    decimalDigit (digitChar d) = true ∧ digitValue (digitChar d) = d ∧
      (d ≠ 0 → digitChar d ≠ '0') ∧ numberChar (digitChar d) = true ∧
      whitespace (digitChar d) = false := by
  decide

private theorem decChars_ne_nil (n : Nat) : decChars n ≠ [] := by
  rw [decChars]; split <;> simp

private theorem decChars_digits (n : Nat) : ∀ c ∈ decChars n, decimalDigit c = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [decChars]
    split
    · simp only [List.mem_singleton]
      rintro c rfl
      exact (digitChar_facts n (by omega)).1
    · simp only [List.mem_append, List.mem_singleton]
      rintro c (h | rfl)
      · exact ih (n / 10) (by omega) c h
      · exact (digitChar_facts (n % 10) (by omega)).1

private theorem digitsValue_append (left right : List Char) :
    digitsValue (left ++ right) = right.foldl (fun n c => 10 * n + digitValue c) (digitsValue left) := by
  simp [digitsValue, List.foldl_append]

private theorem decChars_value (n : Nat) : digitsValue (decChars n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [decChars]
    split
    · simp [digitsValue, (digitChar_facts n (by omega)).2.1]
    · rw [digitsValue_append, ih (n / 10) (by omega)]
      simp [(digitChar_facts (n % 10) (by omega)).2.1]
      omega

private theorem decChars_head (n : Nat) (positive : 0 < n) :
    ∃ c rest, decChars n = c :: rest ∧ c ≠ '0' := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [decChars]
    split
    · exact ⟨_, [], rfl, (digitChar_facts n (by omega)).2.2.1 (by omega)⟩
    · obtain ⟨c, rest, h, hc⟩ := ih (n / 10) (by omega) (by omega)
      exact ⟨c, rest ++ [digitChar (n % 10)], by simp [h], hc⟩

private theorem decChars_last (n : Nat) : ∃ init, decChars n = init ++ [digitChar (n % 10)] := by
  rw [decChars]
  split
  · exact ⟨[], by simp [Nat.mod_eq_of_lt ‹n < 10›]⟩
  · exact ⟨_, rfl⟩

private theorem strip_normal (coefficient : Nat) (scale : Int) (positive : 0 < coefficient) :
    0 < (strip coefficient scale).1 ∧ (strip coefficient scale).1 % 10 ≠ 0 := by
  induction coefficient using Nat.strongRecOn generalizing scale with
  | _ c ih =>
    rw [strip]
    split
    · exact ih (c / 10) (by omega) _ (by omega)
    · simp only
      omega

private theorem strip_self (coefficient : Nat) (scale : Int) (ending : coefficient % 10 ≠ 0) :
    strip coefficient scale = (coefficient, scale) := by
  rw [strip]
  simp [ending]

/-- A number as the lexer gives it. -/
def NormalDecimal : Decimal → Prop
  | .zero => True
  | .nonzero _ coefficient _ => coefficient % 10 ≠ 0

theorem normalDecimal_normal (number : Decimal) : NormalDecimal (normalDecimal number) := by
  cases number with
  | zero => trivial
  | nonzero negative coefficient scale =>
    simp only [normalDecimal]
    split
    · trivial
    · exact (strip_normal coefficient scale (by omega)).2

theorem normalDecimal_self (normal : NormalDecimal number) : normalDecimal number = number := by
  cases number with
  | zero => rfl
  | nonzero negative coefficient scale =>
    simp only [NormalDecimal] at normal
    simp only [normalDecimal, strip_self coefficient scale normal]
    split <;> simp_all

private theorem sign_digits (c : Char) (rest : List Char) (digit : decimalDigit c = true) :
    sign (c :: rest) = (false, c :: rest) := by
  unfold sign
  split
  · rename_i h
    cases h
    simp [decimalDigit] at digit
  · rfl

private theorem exponent_chars (scale : Int) :
    generalExponent ('e' :: ((if scale < 0 then ['-'] else []) ++ decChars scale.natAbs)) =
      some scale := by
  obtain ⟨c, rest, head, _⟩ : ∃ c rest, decChars scale.natAbs = c :: rest ∧ True := by
    cases h : decChars scale.natAbs with
    | nil => exact absurd h (decChars_ne_nil _)
    | cons c rest => exact ⟨c, rest, rfl, trivial⟩
  have digits := decChars_digits scale.natAbs
  have value := decChars_value scale.natAbs
  rw [head] at digits value
  have cDigit := digits c (by simp)
  have plus : c ≠ '+' := by rintro rfl; simp [decimalDigit] at cDigit
  have all : (c :: rest).all decimalDigit = true := by simpa using digits
  by_cases negative : scale < 0
  · simp [generalExponent, negative, head, sign, all, value]
    omega
  · simp only [generalExponent, negative, head]
    simp [sign_digits c rest cDigit, plus, all, value]
    omega

private theorem numberChars_all (number : Decimal) : ∀ c ∈ numberChars number, numberChar c = true := by
  unfold numberChars
  split
  · simp [numberChar, decimalDigit]
  · intro c member
    rename_i coefficient scale _
    have digits := decChars_digits coefficient
    have exponent := decChars_digits scale.natAbs
    simp only [List.mem_append, List.mem_cons] at member
    rcases member with ((sign | member) | rfl | (sign | member))
    · split at sign <;> simp_all [numberChar]
    · simp [numberChar, digits c member]
    · rfl
    · split at sign <;> simp_all [numberChar]
    · simp [numberChar, exponent c member]

theorem rfcNumber_numberChars (number : Decimal) :
    rfcNumber (numberChars number) = some (normalDecimal number) := by
  unfold numberChars
  split
  · rename_i zero
    rw [zero]
    decide
  · rename_i negative coefficient scale normal
    have shape := normalDecimal_normal number
    rw [normal] at shape
    simp only [NormalDecimal] at shape
    obtain ⟨c, rest, head, notZero⟩ := decChars_head coefficient (by omega)
    obtain ⟨init, last⟩ := decChars_last coefficient
    have digits := decChars_digits coefficient
    have value := decChars_value coefficient
    have lastNotZero : digitChar (coefficient % 10) ≠ '0' :=
      (digitChar_facts _ (by omega)).2.2.1 shape
    have exponent := exponent_chars scale
    generalize hE : ((if scale < 0 then ['-'] else []) ++ decChars scale.natAbs) = E at exponent ⊢
    have cDigit : decimalDigit c = true := digits c (by simp [head])
    have hSign : sign ((if negative = true then ['-'] else []) ++ decChars coefficient ++ 'e' :: E) =
        (negative, decChars coefficient ++ 'e' :: E) := by
      cases negative
      · simpa [head] using sign_digits c (rest ++ 'e' :: E) cDigit
      · simp [sign]
    have hTake : (decChars coefficient ++ 'e' :: E).takeWhile decimalDigit = decChars coefficient := by
      rw [List.takeWhile_append_of_pos digits]
      simp [decimalDigit]
    have hDrop : (decChars coefficient ++ 'e' :: E).drop (decChars coefficient).length = 'e' :: E := by
      simp
    have hFrac : fraction ('e' :: E) = some ([], 'e' :: E) := by simp [fraction]
    have hSig : (decChars coefficient).dropWhile (· == '0') = decChars coefficient := by
      simp [head, notZero]
    have hCoef : ((decChars coefficient).reverse.dropWhile (· == '0')).reverse = decChars coefficient := by
      rw [last]
      simp [lastNotZero]
    have hHead : ¬((decChars coefficient).head? = some '0' ∧ (decChars coefficient).length > 1) := by
      simp [head, notZero]
    have hNil : decChars coefficient ≠ [] := decChars_ne_nil coefficient
    simp only [rfcNumber, numberParts, hSign, hTake, hDrop, hFrac]
    have hCoefLen : ((decChars coefficient).reverse.dropWhile (· == '0')).length =
        (decChars coefficient).length := by
      simpa using congrArg List.length hCoef
    simp [exponent, hSig, hCoef, hCoefLen, hHead, value, hNil, List.isEmpty_iff, normal]

/-! ## Strings

The generator escapes the quotation mark and the reverse solidus with their
two-character escapes, the five controls that have one likewise, the other
controls as `\u00XX`, and a lone code unit as `\uXXXX`. -/

/-- A lowercase hexadecimal digit (below sixteen). -/
def hexChar (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- `\uXXXX` for the low sixteen bits of `unit`. -/
def unitChars (unit : Nat) : List Char :=
  ['\\', 'u', hexChar (unit / 4096 % 16), hexChar (unit / 256 % 16), hexChar (unit / 16 % 16),
    hexChar (unit % 16)]

/-- The characters of one string atom. -/
def atomChars : StringAtom → List Char
  | .codeUnit unit => unitChars unit
  | .scalar c =>
    if c = '"' then ['\\', '"'] else if c = '\\' then ['\\', '\\']
    else if c.toNat = 8 then ['\\', 'b'] else if c.toNat = 9 then ['\\', 't']
    else if c.toNat = 10 then ['\\', 'n'] else if c.toNat = 12 then ['\\', 'f']
    else if c.toNat = 13 then ['\\', 'r'] else if c.toNat < 32 then unitChars c.toNat
    else [c]

/-- The form the lexer gives an atom: a code unit has sixteen bits, and a
control is a scalar only when it has a two-character escape. -/
def normalAtom : StringAtom → StringAtom
  | .codeUnit unit => .codeUnit (unit % 65536)
  | .scalar c =>
    if c.toNat < 32 ∧ c.toNat ≠ 8 ∧ c.toNat ≠ 9 ∧ c.toNat ≠ 10 ∧ c.toNat ≠ 12 ∧ c.toNat ≠ 13 then
      .codeUnit c.toNat
    else .scalar c

/-- The characters of a string's contents, without the quotation marks. -/
def atomsChars (atoms : List StringAtom) : List Char := atoms.flatMap atomChars

private theorem hexChar_facts : ∀ n, n < 16 → generalHex (hexChar n) = some n := by
  decide

private theorem unit_quoted (unit fuel : Nat) (more : List Char) :
    rfcQuoted (fuel + 1) (unitChars unit ++ more) =
      (rfcQuoted fuel more).map fun (atoms, rest) => (.codeUnit (unit % 65536) :: atoms, rest) := by
  have value : unit / 4096 % 16 * 4096 + unit / 256 % 16 * 256 + unit / 16 % 16 * 16 + unit % 16 =
      unit % 65536 := by omega
  cases h : rfcQuoted fuel more <;>
    simp [unitChars, rfcQuoted, codeUnit, hexChar_facts _ (Nat.mod_lt _ (by omega : 16 > 0)), h, value]

private theorem plain_quoted (c : Char) (fuel : Nat) (more : List Char) (quote : c ≠ '"')
    (backslash : c ≠ '\\') (printable : 32 ≤ c.toNat) :
    rfcQuoted (fuel + 1) (c :: more) =
      (rfcQuoted fuel more).map fun (atoms, rest) => (.scalar c :: atoms, rest) := by
  conv => lhs; unfold rfcQuoted
  split <;> (try simp_all)
  all_goals
    split
    · exfalso; omega
    · cases rfcQuoted _ _ <;> rfl

private theorem atom_quoted (atom : StringAtom) (fuel : Nat) (more : List Char) :
    rfcQuoted (fuel + 1) (atomChars atom ++ more) =
      (rfcQuoted fuel more).map fun (atoms, rest) => (normalAtom atom :: atoms, rest) := by
  cases atom with
  | codeUnit unit => exact unit_quoted unit fuel more
  | scalar c =>
    have named : ∀ n, c.toNat = n → c = Char.ofNat n := fun n h => by rw [← h, Char.ofNat_toNat]
    by_cases quote : c = '"'
    · subst quote
      cases h : rfcQuoted fuel more <;> simp [atomChars, normalAtom, rfcQuoted, shortEscape, h]
    by_cases backslash : c = '\\'
    · subst backslash
      cases h : rfcQuoted fuel more <;> simp [atomChars, normalAtom, rfcQuoted, shortEscape, h]
    by_cases b : c.toNat = 8
    · rw [named 8 b]
      cases h : rfcQuoted fuel more <;> simp [atomChars, normalAtom, rfcQuoted, shortEscape, h]
    by_cases t : c.toNat = 9
    · rw [named 9 t]
      cases h : rfcQuoted fuel more <;> simp [atomChars, normalAtom, rfcQuoted, shortEscape, h]
    by_cases n : c.toNat = 10
    · rw [named 10 n]
      cases h : rfcQuoted fuel more <;> simp [atomChars, normalAtom, rfcQuoted, shortEscape, h]
    by_cases f : c.toNat = 12
    · rw [named 12 f]
      cases h : rfcQuoted fuel more <;> simp [atomChars, normalAtom, rfcQuoted, shortEscape, h]
    by_cases r : c.toNat = 13
    · rw [named 13 r]
      cases h : rfcQuoted fuel more <;> simp [atomChars, normalAtom, rfcQuoted, shortEscape, h]
    by_cases control : c.toNat < 32
    · simp [atomChars, normalAtom, quote, backslash, b, t, n, f, r, control, unit_quoted,
        Nat.mod_eq_of_lt (by omega : c.toNat < 65536)]
    · simp [atomChars, normalAtom, quote, backslash, b, t, n, f, r, control,
        plain_quoted c fuel more quote backslash (by omega)]

private theorem atomChars_ne_nil (atom : StringAtom) : atomChars atom ≠ [] := by
  cases atom with
  | codeUnit => simp [atomChars, unitChars]
  | scalar c =>
    simp only [atomChars]
    intro h
    iterate 8 (split at h <;> (try simp [unitChars] at h))

private theorem atomsChars_length (atoms : List StringAtom) : atoms.length ≤ (atomsChars atoms).length := by
  induction atoms with
  | nil => simp
  | cons atom tail ih =>
    have := atomChars_ne_nil atom
    have : 0 < (atomChars atom).length := List.length_pos_iff.mpr this
    simp [atomsChars] at ih ⊢
    omega

private theorem atoms_quoted (atoms : List StringAtom) (fuel : Nat) (more : List Char)
    (enough : atoms.length < fuel) :
    rfcQuoted fuel (atomsChars atoms ++ '"' :: more) = some (atoms.map normalAtom, more) := by
  induction atoms generalizing fuel with
  | nil =>
    cases fuel with
    | zero => simp at enough
    | succ fuel => simp [atomsChars, rfcQuoted]
  | cons atom tail ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have rest := ih fuel (by simp at enough; omega)
      simp only [atomsChars, List.flatMap_cons, List.append_assoc] at rest ⊢
      rw [atom_quoted, rest]
      rfl

/-! ## Tokens

Every token is followed by one space, which RFC 8259 §2 allows around every
structural character and at the end of the text. -/

/-- The characters of one token. -/
def tokenChars : RfcToken → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .boolean true => ['t', 'r', 'u', 'e']
  | .boolean false => ['f', 'a', 'l', 's', 'e']
  | .number value => numberChars value
  | .string atoms => '"' :: (atomsChars atoms ++ ['"'])
  | .leftBracket => ['[']
  | .rightBracket => [']']
  | .leftBrace => ['{']
  | .rightBrace => ['}']
  | .colon => [':']
  | .comma => [',']

/-- Tokens, each followed by a space. -/
def tokensChars : List RfcToken → List Char
  | [] => []
  | token :: tail => tokenChars token ++ ' ' :: tokensChars tail

/-- The token as the lexer gives it back. -/
def normalToken : RfcToken → RfcToken
  | .number value => .number (normalDecimal value)
  | .string atoms => .string (atoms.map normalAtom)
  | token => token

private theorem numberChars_cons (number : Decimal) :
    ∃ c rest, numberChars number = c :: rest ∧ numberChar c = true := by
  cases h : numberChars number with
  | nil =>
    unfold numberChars at h
    split at h
    · simp at h
    · simp at h
  | cons c rest => exact ⟨c, rest, rfl, numberChars_all number c (by simp [h])⟩

private theorem readToken_number (readString : List Char → Option (Text × List Char))
    (readNumber : List Char → Option Number) (c : Char) (rest : List Char)
    (numeric : numberChar c = true) :
    readToken readString readNumber (c :: rest) = (do
      let value ← readNumber ((c :: rest).takeWhile numberChar)
      return (.number value, (c :: rest).drop ((c :: rest).takeWhile numberChar).length)) := by
  unfold readToken
  split <;> simp_all [numberChar, decimalDigit]

private theorem readToken_tokenChars (token : RfcToken) (more : List Char) :
    readToken (fun rest => rfcQuoted rest.length rest) rfcNumber (tokenChars token ++ ' ' :: more) =
      some (normalToken token, ' ' :: more) := by
  cases token with
  | number value =>
    obtain ⟨c, rest, head, numeric⟩ := numberChars_cons value
    have take : (numberChars value ++ ' ' :: more).takeWhile numberChar = numberChars value := by
      rw [List.takeWhile_append_of_pos (numberChars_all value)]
      simp [numberChar, decimalDigit]
    have split := readToken_number (fun rest => rfcQuoted rest.length rest) rfcNumber c (rest ++ ' ' :: more)
      numeric
    simp only [← List.cons_append, ← head] at split
    show readToken _ _ (numberChars value ++ ' ' :: more) = _
    rw [split, take, rfcNumber_numberChars]
    simp [normalToken]
  | string atoms =>
    have enough := atomsChars_length atoms
    simp only [tokenChars, List.cons_append, List.append_assoc]
    simp only [readToken, List.nil_append, List.length_append, List.length_cons]
    rw [atoms_quoted atoms _ (' ' :: more) (by omega)]
    rfl
  | boolean b => cases b <;> rfl
  | _ => rfl

private theorem tokenChars_head (token : RfcToken) :
    ∃ c rest, tokenChars token = c :: rest ∧ whitespace c = false := by
  cases token with
  | number value =>
    obtain ⟨c, rest, head, numeric⟩ := numberChars_cons value
    refine ⟨c, rest, head, ?_⟩
    cases space : whitespace c
    · rfl
    · simp [whitespace] at space
      rcases space with ((rfl | rfl) | rfl) | rfl <;> simp [numberChar, decimalDigit] at numeric
  | boolean b => cases b <;> exact ⟨_, _, rfl, rfl⟩
  | _ => exact ⟨_, _, rfl, rfl⟩

private theorem lex_space {read : List Char → Option (TokenOf Text Number × List Char)} (fuel : Nat) (chars : List Char) :
    lexWithFuel (·.dropWhile whitespace) read fuel (' ' :: chars) =
      lexWithFuel (·.dropWhile whitespace) read fuel chars := by
  cases fuel <;> simp [lexWithFuel, whitespace]

private theorem lex_tokensChars (tokens : List RfcToken) (fuel : Nat) (enough : tokens.length ≤ fuel) :
    lexWithFuel (·.dropWhile whitespace)
      (readToken (fun rest => rfcQuoted rest.length rest) rfcNumber) fuel (tokensChars tokens) =
      some (tokens.map normalToken) := by
  induction tokens generalizing fuel with
  | nil => cases fuel <;> simp [tokensChars, lexWithFuel]
  | cons token tail ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      obtain ⟨c, rest, head, notSpace⟩ := tokenChars_head token
      have trim : (tokenChars token ++ ' ' :: tokensChars tail).dropWhile whitespace =
          tokenChars token ++ ' ' :: tokensChars tail := by
        rw [head]; simp [notSpace]
      have nonempty : (tokenChars token ++ ' ' :: tokensChars tail).isEmpty = false := by
        rw [head]; rfl
      simp only [tokensChars, lexWithFuel, trim, nonempty]
      simp [readToken_tokenChars, lex_space, ih fuel (by simp at enough; omega)]

private theorem tokensChars_length (tokens : List RfcToken) : tokens.length ≤ (tokensChars tokens).length := by
  induction tokens with
  | nil => simp [tokensChars]
  | cons token tail ih => simp [tokensChars]; omega

theorem rfcTokens_tokensChars (tokens : List RfcToken) :
    rfcTokens (tokensChars tokens) = some (tokens.map normalToken) :=
  lex_tokensChars tokens _ (tokensChars_length tokens)

/-! ## Values -/

mutual
/-- The tokens of a value, RFC 8259 §§2–5. -/
def valueTokens : RfcValue → List RfcToken
  | .null => [.null]
  | .boolean b => [.boolean b]
  | .number n => [.number n]
  | .string s => [.string s]
  | .array items => .leftBracket :: itemsTokens items
  | .object members => .leftBrace :: membersTokens members

/-- After `[`: the elements separated by commas, then `]`. -/
def itemsTokens : List RfcValue → List RfcToken
  | [] => [.rightBracket]
  | value :: tail => valueTokens value ++ afterItemTokens tail

def afterItemTokens : List RfcValue → List RfcToken
  | [] => [.rightBracket]
  | value :: tail => .comma :: (valueTokens value ++ afterItemTokens tail)

/-- After `{`: the members separated by commas, then `}`. -/
def membersTokens : List (List StringAtom × RfcValue) → List RfcToken
  | [] => [.rightBrace]
  | (name, value) :: tail => .string name :: .colon :: (valueTokens value ++ afterMemberTokens tail)

def afterMemberTokens : List (List StringAtom × RfcValue) → List RfcToken
  | [] => [.rightBrace]
  | (name, value) :: tail =>
    .comma :: .string name :: .colon :: (valueTokens value ++ afterMemberTokens tail)
end

mutual
/-- The value as the lexer and the grammar give it back. -/
def normalValue : RfcValue → RfcValue
  | .number n => .number (normalDecimal n)
  | .string s => .string (s.map normalAtom)
  | .array items => .array (normalItems items)
  | .object members => .object (normalMembers members)
  | value => value

def normalItems : List RfcValue → List RfcValue
  | [] => []
  | value :: tail => normalValue value :: normalItems tail

def normalMembers : List (List StringAtom × RfcValue) → List (List StringAtom × RfcValue)
  | [] => []
  | (name, value) :: tail => (name.map normalAtom, normalValue value) :: normalMembers tail
end

mutual
theorem valueTokens_normal : ∀ value : RfcValue,
    (valueTokens value).map normalToken = valueTokens (normalValue value)
  | .null => rfl
  | .boolean _ => rfl
  | .number _ => rfl
  | .string _ => rfl
  | .array items => by
    simp [valueTokens, normalValue, itemsTokens_normal items, normalToken]
  | .object members => by
    simp [valueTokens, normalValue, membersTokens_normal members, normalToken]

theorem itemsTokens_normal : ∀ items : List RfcValue,
    (itemsTokens items).map normalToken = itemsTokens (normalItems items)
  | [] => rfl
  | value :: tail => by
    simp [itemsTokens, normalItems, valueTokens_normal value, afterItemTokens_normal tail]

theorem afterItemTokens_normal : ∀ items : List RfcValue,
    (afterItemTokens items).map normalToken = afterItemTokens (normalItems items)
  | [] => rfl
  | value :: tail => by
    simp [afterItemTokens, normalItems, valueTokens_normal value, afterItemTokens_normal tail,
      normalToken]

theorem membersTokens_normal : ∀ members : List (List StringAtom × RfcValue),
    (membersTokens members).map normalToken = membersTokens (normalMembers members)
  | [] => rfl
  | (name, value) :: tail => by
    simp [membersTokens, normalMembers, valueTokens_normal value, afterMemberTokens_normal tail,
      normalToken]

theorem afterMemberTokens_normal : ∀ members : List (List StringAtom × RfcValue),
    (afterMemberTokens members).map normalToken = afterMemberTokens (normalMembers members)
  | [] => rfl
  | (name, value) :: tail => by
    simp [afterMemberTokens, normalMembers, valueTokens_normal value, afterMemberTokens_normal tail,
      normalToken]
end

mutual
theorem valueTokens_reads : ∀ (value : RfcValue) (rest : List RfcToken),
    ∃ work, @ReadsOf (List StringAtom) Decimal .value (valueTokens value ++ rest) value rest work
  | .null, _ => ⟨_, .null⟩
  | .boolean _, _ => ⟨_, .boolean⟩
  | .number _, _ => ⟨_, .number⟩
  | .string _, _ => ⟨_, .string⟩
  | .array items, rest => by
    obtain ⟨work, read⟩ := itemsTokens_reads items rest
    exact ⟨_, .array read⟩
  | .object members, rest => by
    obtain ⟨work, read⟩ := membersTokens_reads members rest
    exact ⟨_, .object read⟩

theorem itemsTokens_reads : ∀ (items : List RfcValue) (rest : List RfcToken),
    ∃ work, @ReadsOf (List StringAtom) Decimal .items (itemsTokens items ++ rest) items rest work
  | [], _ => ⟨_, .emptyItems⟩
  | value :: tail, rest => by
    obtain ⟨work, first⟩ := valueTokens_reads value (afterItemTokens tail ++ rest)
    obtain ⟨extra, more⟩ := afterItemTokens_reads tail rest
    exact ⟨_, by simpa [itemsTokens] using ReadsOf.firstItem first more⟩

theorem afterItemTokens_reads : ∀ (items : List RfcValue) (rest : List RfcToken),
    ∃ work, @ReadsOf (List StringAtom) Decimal .afterItem (afterItemTokens items ++ rest) items rest work
  | [], _ => ⟨_, .closeItems⟩
  | value :: tail, rest => by
    obtain ⟨work, first⟩ := valueTokens_reads value (afterItemTokens tail ++ rest)
    obtain ⟨extra, more⟩ := afterItemTokens_reads tail rest
    exact ⟨_, by simpa [afterItemTokens] using ReadsOf.moreItems first more⟩

theorem membersTokens_reads : ∀ (members : List (List StringAtom × RfcValue)) (rest : List RfcToken),
    ∃ work, @ReadsOf (List StringAtom) Decimal .members (membersTokens members ++ rest) members rest work
  | [], _ => ⟨_, .emptyMembers⟩
  | (name, value) :: tail, rest => by
    obtain ⟨work, first⟩ := valueTokens_reads value (afterMemberTokens tail ++ rest)
    obtain ⟨extra, more⟩ := afterMemberTokens_reads tail rest
    exact ⟨_, by simpa [membersTokens] using ReadsOf.firstMember (name := name) first more⟩

theorem afterMemberTokens_reads : ∀ (members : List (List StringAtom × RfcValue)) (rest : List RfcToken),
    ∃ work, @ReadsOf (List StringAtom) Decimal .afterMember (afterMemberTokens members ++ rest) members rest work
  | [], _ => ⟨_, .closeMembers⟩
  | (name, value) :: tail, rest => by
    obtain ⟨work, first⟩ := valueTokens_reads value (afterMemberTokens tail ++ rest)
    obtain ⟨extra, more⟩ := afterMemberTokens_reads tail rest
    exact ⟨_, by simpa [afterMemberTokens] using ReadsOf.moreMembers (name := name) first more⟩
end

/-! ## The generator -/

/-- RFC 8259 §10: the value's tokens, each followed by a space, in UTF-8
(§8.1) with no byte order mark. -/
def generate (value : RfcValue) : ByteArray :=
  (String.ofList (tokensChars (valueTokens value))).toByteArray

private theorem fromUTF8_ofList (chars : List Char) :
    String.fromUTF8? (String.ofList chars).toByteArray = some (String.ofList chars) := by
  unfold String.fromUTF8?
  split
  · rfl
  · exact absurd (String.ofList chars).isValidUTF8 ‹_›

/-- The generator's output denotes the value, in the form the grammar gives
it (`normalValue`). -/
theorem generate_jsonText_normal (value : RfcValue) : JsonText (generate value) (normalValue value) := by
  refine ⟨String.ofList (tokensChars (valueTokens value)), valueTokens (normalValue value),
    fromUTF8_ofList _, ?_, ?_⟩
  · rw [String.toList_ofList, rfcTokens_tokensChars, valueTokens_normal]
  · obtain ⟨work, read⟩ := valueTokens_reads (normalValue value) []
    exact ⟨work, by simpa using read⟩

/-- `generate` meets RFC 8259 §10. -/
theorem generate_generatorMust : GeneratorMust generate :=
  fun value => ⟨_, generate_jsonText_normal value⟩

/-! ## What the lexer gives is already in normal form -/

private theorem generalHex_lt (c : Char) (n : Nat) (h : generalHex c = some n) : n < 16 := by
  unfold generalHex lowerHex digitValue decimalDigit at h
  simp only [Char.le_def, UInt32.le_iff_toNat_le, Bool.and_eq_true, decide_eq_true_eq] at h
  split at h
  · injection h with h; subst h; simp at *; omega
  · split at h
    · injection h with h; subst h; simp at *; omega
    · split at h
      · injection h with h; subst h; simp at *; omega
      · simp at h

private theorem codeUnit_bound (chars : List Char) (unit : Nat) (rest : List Char)
    (h : codeUnit chars = some (unit, rest)) : unit < 65536 := by
  match chars, h with
  | a :: b :: c :: d :: tail, h =>
    simp only [codeUnit] at h
    cases ha : generalHex a <;> cases hb : generalHex b <;> cases hc : generalHex c <;>
      cases hd : generalHex d <;> simp_all
    have := generalHex_lt a _ ha
    have := generalHex_lt b _ hb
    have := generalHex_lt c _ hc
    have := generalHex_lt d _ hd
    omega

private theorem escape_quoted (fuel : Nat) (escape : Char) (tail : List Char) (notU : escape ≠ 'u') :
    rfcQuoted (fuel + 1) ('\\' :: escape :: tail) = (do
      let scalar ← if escape = '/' then some '/' else shortEscape escape
      let (suffix, rest) ← rfcQuoted fuel tail
      return (.scalar scalar :: suffix, rest)) := by
  conv => lhs; unfold rfcQuoted
  split
  all_goals (simp only [List.cons.injEq, Nat.succ.injEq, reduceCtorEq] at *)
  all_goals (try (rename_i heq; obtain ⟨h1, h2⟩ := heq))
  all_goals subst_vars
  all_goals simp_all

private theorem control_quoted (fuel : Nat) (c : Char) (tail : List Char) (quote : c ≠ '"')
    (backslash : c ≠ '\\') (control : c.toNat < 32) : rfcQuoted (fuel + 1) (c :: tail) = none := by
  conv => lhs; unfold rfcQuoted
  split <;> (try simp_all)

private theorem shortEscape_normal (escape c : Char) (h : shortEscape escape = some c) :
    normalAtom (.scalar c) = .scalar c := by
  unfold shortEscape at h
  split at h <;> (try injection h with h; subst h) <;> simp_all [normalAtom]

private theorem cons_normal {atoms suffix : List StringAtom} {atom : StringAtom}
    (h : atom :: suffix = atoms) (head : normalAtom atom = atom)
    (tail : ∀ a ∈ suffix, normalAtom a = a) : ∀ a ∈ atoms, normalAtom a = a := by
  subst h
  intro a member
  simp only [List.mem_cons] at member
  rcases member with rfl | member
  · exact head
  · exact tail a member

private theorem quoted_normal (fuel : Nat) (chars : List Char) :
    ∀ (atoms : List StringAtom) (rest : List Char), rfcQuoted fuel chars = some (atoms, rest) →
      ∀ atom ∈ atoms, normalAtom atom = atom := by
  induction fuel, chars using rfcQuoted.induct with
  | case1 => intro _ _ h; simp [rfcQuoted] at h
  | case2 => intro _ _ h; simp [rfcQuoted] at h
  | case3 => intro _ _ h; simp only [rfcQuoted, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; simp
  | case4 fuel chars ih =>
    intro atoms rest h
    change (do
      let (unit, tail) ← codeUnit chars
      let (suffix, rest) ← rfcQuoted fuel tail
      return (StringAtom.codeUnit unit :: suffix, rest)) = some (atoms, rest) at h
    cases hu : codeUnit chars with
    | none => simp [hu] at h
    | some found =>
      obtain ⟨unit, tail⟩ := found
      cases hq : rfcQuoted fuel tail with
      | none => simp [hu, hq] at h
      | some more =>
        obtain ⟨suffix, rest'⟩ := more
        simp [hu, hq] at h
        exact cons_normal h.1 (by simp [normalAtom, Nat.mod_eq_of_lt (codeUnit_bound _ _ _ hu)])
          (ih tail suffix rest' hq)
  | case5 fuel tail _ ih =>
    intro atoms rest h
    simp only [rfcQuoted] at h
    cases hq : rfcQuoted fuel tail with
    | none => simp [hq] at h
    | some more =>
      obtain ⟨suffix, rest'⟩ := more
      simp [hq] at h
      exact cons_normal h.1 (by simp [normalAtom]) (ih suffix rest' hq)
  | case6 fuel escape tail notU notSlash ih =>
    intro atoms rest h
    rw [escape_quoted fuel escape tail notU] at h
    cases hs : shortEscape escape with
    | none => simp [notSlash, hs] at h
    | some c =>
      cases hq : rfcQuoted fuel tail with
      | none => simp [notSlash, hs, hq] at h
      | some more =>
        obtain ⟨suffix, rest'⟩ := more
        simp [notSlash, hs, hq] at h
        exact cons_normal h.1 (shortEscape_normal escape c hs) (ih suffix rest' hq)
  | case7 => intro _ _ h; simp [rfcQuoted] at h
  | case8 fuel scalar tail quote _ escape empty control _ =>
    intro _ _ h
    have backslash : scalar ≠ '\\' := fun e => by
      cases tail with
      | nil => exact empty e rfl
      | cons x t => exact escape x t e rfl
    rw [control_quoted fuel scalar tail quote backslash control] at h
    cases h
  | case9 fuel scalar tail quote _ escape empty control ih =>
    intro atoms rest h
    have backslash : scalar ≠ '\\' := fun e => by
      cases tail with
      | nil => exact empty e rfl
      | cons x t => exact escape x t e rfl
    rw [plain_quoted scalar fuel tail quote backslash (by omega)] at h
    cases hq : rfcQuoted fuel tail with
    | none => simp [hq] at h
    | some more =>
      obtain ⟨suffix, rest'⟩ := more
      simp [hq] at h
      exact cons_normal h.1 (by simp [normalAtom]; omega) (ih suffix rest' hq)

private theorem takeWhile_all (p : α → Bool) (l : List α) : ∀ c ∈ l.takeWhile p, p c = true := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.takeWhile_cons]
    split
    · intro c member
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · assumption
      · exact ih c member
    · simp

private theorem fraction_digits (chars digits suffix : List Char)
    (h : fraction chars = some (digits, suffix)) : ∀ c ∈ digits, decimalDigit c = true := by
  unfold fraction at h
  split at h
  · simp only at h
    split at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact takeWhile_all _ _
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simp

private theorem digitValue_pos (d : Char) (digit : decimalDigit d = true) (notZero : d ≠ '0') :
    0 < digitValue d ∧ digitValue d < 10 := by
  have ne : d.toNat ≠ 48 := fun h => notZero (by rw [← Char.ofNat_toNat d, h])
  unfold decimalDigit at digit
  simp only [Char.le_def, UInt32.le_iff_toNat_le, Bool.and_eq_true, decide_eq_true_eq] at digit
  unfold digitValue
  simp at digit ⊢
  omega

private theorem dropWhile_nil (p : α → Bool) (l : List α) (h : l.dropWhile p = []) :
    ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.dropWhile_cons] at h
    split at h
    · intro x member
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · assumption
      · exact ih h x member
    · simp at h

private theorem digitsValue_snoc (init : List Char) (d : Char) :
    digitsValue (init ++ [d]) = 10 * digitsValue init + digitValue d := by
  simp [digitsValue, List.foldl_append]

theorem rfcNumber_normal (chars : List Char) (number : Decimal) (h : rfcNumber chars = some number) :
    NormalDecimal number := by
  unfold rfcNumber numberParts at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨found, e⟩, h, rfl⟩ := h
  generalize hs : sign chars = s at h
  obtain ⟨negative, rest⟩ := s
  simp only at h
  split at h
  · revert h; simp [failure]
  cases hf : fraction (List.drop (List.takeWhile decimalDigit rest).length rest) with
  | none => simp [hf] at h
  | some fr =>
    obtain ⟨digits, suffix⟩ := fr
    cases he : generalExponent suffix with
    | none => simp [hf, he] at h
    | some exponent =>
      simp [hf, he] at h
      have allDigits : ∀ c ∈ List.takeWhile decimalDigit rest ++ digits, decimalDigit c = true := by
        intro c member
        simp only [List.mem_append] at member
        rcases member with member | member
        · exact takeWhile_all _ _ c member
        · exact fraction_digits _ _ _ hf c member
      generalize hsig : List.dropWhile (fun x => x == '0') (List.takeWhile decimalDigit rest ++ digits) = sig at h
      split at h
      · simp at h; rw [← h.1]; trivial
      · rename_i nonempty
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        simp only [NormalDecimal]
        have sigDigits : ∀ c ∈ sig, decimalDigit c = true := fun c member =>
          allDigits c ((hsig ▸ List.dropWhile_sublist _).subset member)
        have sigHead := List.head_dropWhile_not (fun x => x == '0')
          (l := List.takeWhile decimalDigit rest ++ digits) (by rw [hsig]; exact nonempty)
        simp only [hsig] at sigHead
        generalize ht : List.dropWhile (fun x => x == '0') sig.reverse = t
        have tNonempty : t ≠ [] := by
          intro empty
          rw [empty] at ht
          have := dropWhile_nil _ _ ht (sig.head nonempty) (by simp [List.head_mem])
          simp [sigHead] at this
        have tHead := List.head_dropWhile_not (fun x => x == '0') (l := sig.reverse) (by rw [ht]; exact tNonempty)
        simp only [ht] at tHead
        obtain ⟨d, tail, rfl⟩ : ∃ d tail, t = d :: tail := by
          cases t with
          | nil => exact absurd rfl tNonempty
          | cons d tail => exact ⟨d, tail, rfl⟩
        have dMem : d ∈ sig := by
          have : d ∈ (d :: tail) := by simp
          rw [← ht] at this
          simpa using (List.dropWhile_sublist _).subset this
        simp only [List.reverse_cons, digitsValue_snoc]
        have pos := digitValue_pos d (sigDigits d dMem) (by simpa using tHead)
        omega

private theorem readToken_normal (chars : List Char) (token : RfcToken) (rest : List Char)
    (h : readToken (fun rest => rfcQuoted rest.length rest) rfcNumber chars = some (token, rest)) :
    normalToken token = token := by
  unfold readToken at h
  split at h
  all_goals (try (simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl))
  · simp at h
  · rename_i tail
    cases hq : rfcQuoted tail.length tail with
    | none => simp [hq] at h
    | some found =>
      obtain ⟨atoms, rest'⟩ := found
      simp [hq] at h
      rw [← h.1]
      have normal := quoted_normal _ _ atoms rest' hq
      simp only [normalToken]
      congr 1
      exact List.map_congr_left normal |>.trans (List.map_id' atoms)
  · cases hn : rfcNumber (List.takeWhile numberChar chars) with
    | none => simp [hn] at h
    | some number =>
      simp [hn] at h
      rw [← h.1]
      simp [normalToken, normalDecimal_self (rfcNumber_normal _ _ hn)]

private theorem lex_normal (fuel : Nat) (chars : List Char) (tokens : List RfcToken)
    (h : lexWithFuel (·.dropWhile whitespace)
      (readToken (fun rest => rfcQuoted rest.length rest) rfcNumber) fuel chars = some tokens) :
    ∀ token ∈ tokens, normalToken token = token := by
  induction fuel generalizing chars tokens with
  | zero =>
    simp only [lexWithFuel] at h
    split at h <;> simp at h
    subst h; simp
  | succ fuel ih =>
    simp only [lexWithFuel] at h
    split at h
    · simp at h; subst h; simp
    · cases hr : readToken (fun rest => rfcQuoted rest.length rest) rfcNumber
          (List.dropWhile whitespace chars) with
      | none => simp [hr] at h
      | some found =>
        obtain ⟨token, rest⟩ := found
        cases hl : lexWithFuel (·.dropWhile whitespace)
            (readToken (fun rest => rfcQuoted rest.length rest) rfcNumber) fuel rest with
        | none => simp [hr, hl] at h
        | some suffix =>
          simp [hr, hl] at h
          rw [← h]
          intro t member
          simp only [List.mem_cons] at member
          rcases member with rfl | member
          · exact readToken_normal _ _ _ hr
          · exact ih rest suffix hl t member

theorem rfcTokens_normal (chars : List Char) (tokens : List RfcToken) (h : rfcTokens chars = some tokens) :
    ∀ token ∈ tokens, normalToken token = token :=
  lex_normal _ _ _ h

/-- The normal form of each phrase of the grammar. -/
def NormalMeaning : (phrase : Phrase) → MeaningOf (List StringAtom) Decimal phrase → Prop
  | .value, value => normalValue value = value
  | .items, items | .afterItem, items => normalItems items = items
  | .members, members | .afterMember, members => normalMembers members = members

private theorem reads_normal (read : @ReadsOf (List StringAtom) Decimal phrase input value rest work)
    (normal : ∀ token ∈ input, normalToken token = token) :
    NormalMeaning phrase value ∧ ∀ token ∈ rest, normalToken token = token := by
  induction read with
  | null => exact ⟨rfl, fun t m => normal t (by simp [m])⟩
  | boolean => exact ⟨rfl, fun t m => normal t (by simp [m])⟩
  | number =>
    refine ⟨?_, fun t m => normal t (by simp [m])⟩
    have := normal _ (List.mem_cons_self ..)
    simp only [normalToken, TokenOf.number.injEq] at this
    simp [NormalMeaning, normalValue, this]
  | string =>
    refine ⟨?_, fun t m => normal t (by simp [m])⟩
    have := normal _ (List.mem_cons_self ..)
    simp only [normalToken, TokenOf.string.injEq] at this
    simp [NormalMeaning, normalValue, this]
  | array _ ih =>
    obtain ⟨items, rest⟩ := ih (fun t m => normal t (by simp [m]))
    exact ⟨by simp only [NormalMeaning] at items ⊢; simp [normalValue, items], rest⟩
  | object _ ih =>
    obtain ⟨members, rest⟩ := ih (fun t m => normal t (by simp [m]))
    exact ⟨by simp only [NormalMeaning] at members ⊢; simp [normalValue, members], rest⟩
  | emptyItems => exact ⟨rfl, fun t m => normal t (by simp [m])⟩
  | closeItems => exact ⟨rfl, fun t m => normal t (by simp [m])⟩
  | emptyMembers => exact ⟨rfl, fun t m => normal t (by simp [m])⟩
  | closeMembers => exact ⟨rfl, fun t m => normal t (by simp [m])⟩
  | firstItem _ _ ih1 ih2 =>
    obtain ⟨value, next⟩ := ih1 normal
    obtain ⟨items, rest⟩ := ih2 next
    simp only [NormalMeaning] at value items ⊢
    exact ⟨by simp [normalItems, value, items], rest⟩
  | moreItems _ _ ih1 ih2 =>
    obtain ⟨value, next⟩ := ih1 (fun t m => normal t (by simp [m]))
    obtain ⟨items, rest⟩ := ih2 next
    simp only [NormalMeaning] at value items ⊢
    exact ⟨by simp [normalItems, value, items], rest⟩
  | firstMember _ _ ih1 ih2 =>
    obtain ⟨value, next⟩ := ih1 (fun t m => normal t (by simp [m]))
    obtain ⟨members, rest⟩ := ih2 next
    have name := normal _ (List.mem_cons_self ..)
    simp only [normalToken, TokenOf.string.injEq] at name
    simp only [NormalMeaning] at value members ⊢
    exact ⟨by simp [normalMembers, value, members, name], rest⟩
  | moreMembers _ _ ih1 ih2 =>
    obtain ⟨value, next⟩ := ih1 (fun t m => normal t (by simp [m]))
    obtain ⟨members, rest⟩ := ih2 next
    have name := normal _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [normalToken, TokenOf.string.injEq] at name
    simp only [NormalMeaning] at value members ⊢
    exact ⟨by simp [normalMembers, value, members, name], rest⟩

/-- Every value a conforming text carries is already in the generator's
normal form. -/
theorem jsonText_normal (text : JsonText wire value) : normalValue value = value := by
  obtain ⟨_, tokens, _, lexed, work, read⟩ := text
  exact (reads_normal read (rfcTokens_normal _ _ lexed)).1

/-! ## The wire-format theorems -/

/-- Generating the value of any conforming text gives a conforming text with
that value. -/
theorem jsonText_generate (text : JsonText wire value) : JsonText (generate value) value := by
  have := generate_jsonText_normal value
  rwa [jsonText_normal text] at this

/-- Reading back a generated text gives the value, for every value a text can
carry. -/
theorem parse_generate (text : JsonText wire value) : parse (generate value) = some value :=
  parse_iff.mpr (jsonText_generate text)

/-- For any value, reading back the generated text gives its normal form. -/
theorem parse_generate_normal (value : RfcValue) : parse (generate value) = some (normalValue value) :=
  parse_iff.mpr (generate_jsonText_normal value)

/-! ## The idle parser and the silent generator fail -/

/-- With no limit of any kind. -/
def unlimited : Limits := ⟨none, none, fun _ => True, fun _ => True⟩

/-- The text `null ` is within the limits of a parser that sets none. -/
theorem unlimited_admits_null : WithinLimits unlimited (generate .null) .null :=
  ⟨by simp [unlimited], by simp [unlimited], .null⟩

/-- A parser that refuses everything fails RFC 8259 §9 under any limits that
admit the five-octet text `null `, as `unlimited` does. -/
theorem idleParser_fails (within : WithinLimits limits (generate .null) .null) :
    ¬ ParserMust limits (fun _ => none) := by
  intro must
  have := must _ _ (generate_jsonText_normal .null) within
  simp at this

/-- A generator that writes nothing fails RFC 8259 §10. -/
theorem silentGenerator_fails (input : α) : ¬ GeneratorMust (fun (_ : α) => ByteArray.empty) := by
  intro must
  obtain ⟨value, text, tokens, decoded, lexed, work, read⟩ := must input
  have empty : String.fromUTF8? ByteArray.empty = some "" := fromUTF8_ofList []
  rw [empty] at decoded
  cases decoded
  have : tokens = [] := by
    simpa [rfcTokens, lexWithFuel] using lexed.symm
  subst this
  cases read

/-- Both obligations of RFC 8259 are met at once, by a parser and a
generator that do real work: every conforming text is accepted with its
value, and every generated text is read back. -/
theorem satisfiable :
    (∀ limits, ParserMust limits parse) ∧ GeneratorMust generate ∧
      ∀ wire value, JsonText wire value → parse (generate value) = some value :=
  ⟨parse_parserMust, generate_generatorMust, fun _ _ text => parse_generate text⟩

end JsonProtoSpec.Properties
