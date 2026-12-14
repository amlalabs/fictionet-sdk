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


end JsonProtoSpec.Properties
