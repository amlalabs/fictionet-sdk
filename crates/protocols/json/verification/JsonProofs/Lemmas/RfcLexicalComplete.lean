module

public import JsonProofs.Lemmas.RfcLexical
public import JsonProofs.Lemmas.DecimalMagnitude
public import JsonProtoSpec.Rfc
import all JsonProtoSpec.Lexical
import all JsonProtoSpec.Rfc
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProofs.Lemmas.RfcLexical
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.List.TakeWhile

/-! # The general lexer accepts every RFC 8259 token sequence within the profile

The converse of `generalTokens_refines_rfc`: when the RFC lexer reads a
token sequence whose strings resolve to Unicode scalars (`Rfc.decodeAtoms`)
and whose numbers have interoperable magnitude, the profile's general lexer
reads the corresponding decoded tokens. -/

public section

namespace JsonProtoSpec

/-! ## Numbers -/

private theorem decimalDigit_le (c : Char) (h : decimalDigit c = true) : digitValue c ≤ 9 := by
  have range : '0' ≤ c ∧ c ≤ '9' := by
    simpa only [decimalDigit, Bool.and_eq_true, decide_eq_true_eq] using h
  have low : 48 ≤ c.toNat := range.1
  have high : c.toNat ≤ 57 := range.2
  simp only [digitValue]
  change c.toNat - 48 ≤ 9
  omega

private theorem fold_digits (t : List Char) (a : Nat) :
    t.foldl (fun n c => 10 * n + digitValue c) a =
      a * 10 ^ t.length + t.foldl (fun n c => 10 * n + digitValue c) 0 := by
  induction t generalizing a with
  | nil => simp
  | cons c t ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (10 * a + digitValue c), ih (10 * 0 + digitValue c)]
    rw [Nat.pow_succ]
    ring

private theorem fold_digits_lt (t : List Char) (h : ∀ c ∈ t, decimalDigit c = true) :
    t.foldl (fun n c => 10 * n + digitValue c) 0 < 10 ^ t.length := by
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t c ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, Nat.pow_succ]
    have hc := decimalDigit_le c (h c (by simp))
    have ht := ih (fun d m => h d (by simp [m]))
    omega

/-- A digit run with a nonzero first digit lies in its decimal decade. -/
private theorem digitsValue_decade (x : Char) (t : List Char)
    (decimal : ∀ c ∈ x :: t, decimalDigit c = true) (nonzero : x ≠ '0') :
    10 ^ t.length ≤ digitsValue (x :: t) ∧ digitsValue (x :: t) < 10 ^ (t.length + 1) := by
  have hx := decimalDigit_le x (decimal x (by simp))
  have positive : 1 ≤ digitValue x := by
    have range : '0' ≤ x ∧ x ≤ '9' := by
      simpa only [decimalDigit, Bool.and_eq_true, decide_eq_true_eq] using decimal x (by simp)
    have low : 48 ≤ x.toNat := range.1
    have ne : x.toNat ≠ 48 := fun e => nonzero (Char.toNat_inj.mp (by simpa using e))
    simp only [digitValue]
    change 1 ≤ x.toNat - 48
    omega
  have rest := fold_digits_lt t (fun c m => decimal c (by simp [m]))
  simp only [digitsValue, List.foldl_cons]
  rw [fold_digits t (10 * 0 + digitValue x)]
  constructor
  · have := Nat.mul_le_mul_right (10 ^ t.length) positive
    simp only [Nat.mul_zero, Nat.zero_add] at this ⊢
    omega
  · rw [Nat.pow_succ]
    simp only [Nat.mul_zero, Nat.zero_add]
    have : digitValue x * 10 ^ t.length + 10 ^ t.length ≤ 10 ^ t.length * 10 := by
      have := Nat.mul_le_mul_right (10 ^ t.length) (show digitValue x + 1 ≤ 10 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      rw [Nat.mul_comm (10 ^ t.length) 10]
      exact this
    omega

set_option exponentiation.threshold 1200 in
/-- An interoperable nonzero decimal has a scientific exponent between
-324 and 308. -/
private theorem interoperable_adjusted (negative : Bool) (x : Char) (t : List Char) (scale : Int)
    (decimal : ∀ c ∈ x :: t, decimalDigit c = true) (nonzero : x ≠ '0')
    (interop : (Decimal.nonzero negative (digitsValue (x :: t)) scale).interoperable = true) :
    -324 ≤ scale + (t.length : Int) ∧ scale + (t.length : Int) ≤ 308 := by
  obtain ⟨low, high⟩ := digitsValue_decade x t decimal nonzero
  obtain ⟨least, most⟩ :=
    (Decimal.interoperable_nonzero_iff negative (digitsValue (x :: t)) scale).mp interop
  have lowQ : ((10 : ℚ) ^ t.length) ≤ (digitsValue (x :: t) : ℚ) := by exact_mod_cast low
  have highQ : (digitsValue (x :: t) : ℚ) < (10 : ℚ) ^ (t.length + 1) := by exact_mod_cast high
  have pos : (0 : ℚ) < (10 : ℚ) ^ scale := zpow_pos (by norm_num) _
  constructor
  · by_contra small
    have upper : (digitsValue (x :: t) : ℚ) * (10 : ℚ) ^ scale <
        (10 : ℚ) ^ (t.length + 1) * (10 : ℚ) ^ scale := mul_lt_mul_of_pos_right highQ pos
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)] at upper
    have tiny : (10 : ℚ) ^ (((t.length + 1 : Nat) : Int) + scale) ≤ (10 : ℚ) ^ (-324 : Int) :=
      zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    have bound : (10 : ℚ) ^ (-324 : Int) < 1 / (2 : ℚ) ^ (1074 : Nat) := by norm_num
    exact lt_irrefl _ (lt_of_le_of_lt least (lt_trans (lt_of_lt_of_le upper tiny) bound))
  · by_contra large
    have lower : (10 : ℚ) ^ t.length * (10 : ℚ) ^ scale ≤
        (digitsValue (x :: t) : ℚ) * (10 : ℚ) ^ scale := mul_le_mul_of_nonneg_right lowQ pos.le
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)] at lower
    have huge : (10 : ℚ) ^ (309 : Int) ≤ (10 : ℚ) ^ ((t.length : Int) + scale) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have bound : ((2 : ℚ) ^ (53 : Nat) - 1) * 2 ^ (971 : Nat) < (10 : ℚ) ^ (309 : Int) := by
      norm_num
    linarith

private theorem fraction_decimal {chars digits suffix : List Char}
    (h : fraction chars = some (digits, suffix)) : ∀ c ∈ digits, decimalDigit c = true := by
  unfold fraction at h
  split at h
  · dsimp only at h
    split at h
    · contradiction
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      intro c m
      exact List.mem_takeWhile_imp m
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp

private theorem dropWhile_append_single {p : Char → Bool} (l : List Char) (x : Char)
    (hx : p x = false) : (l ++ [x]).dropWhile p = l.dropWhile p ++ [x] := by
  induction l with
  | nil => simp [List.dropWhile, hx]
  | cons a l ih =>
    by_cases ha : p a = true
    · simp [ha, ih]
    · simp [ha]

/-- The profile's magnitude check is the only difference between the RFC
number reader and the general one. -/
private theorem generalNumber_complete {chars : List Char} {number : Decimal}
    (read : rfcNumber chars = some number) (interop : number.interoperable = true) :
    generalNumber chars = some number := by
  unfold rfcNumber at read
  cases parts : numberParts chars with
  | none => simp [parts] at read
  | some part =>
    obtain ⟨value, adjusted⟩ := part
    simp only [parts, Option.map_some, Option.some.injEq] at read
    subst read
    have range : -324 ≤ adjusted ∧ adjusted ≤ 308 := by
      unfold numberParts at parts
      generalize sign chars = signed at parts
      obtain ⟨negative, body⟩ := signed
      simp only at parts
      split at parts
      · contradiction
      · cases hf : fraction (body.drop (body.takeWhile decimalDigit).length) with
        | none => simp [hf] at parts
        | some fr =>
          obtain ⟨digits, suffix⟩ := fr
          cases he : generalExponent suffix with
          | none => simp [hf, he] at parts
          | some exponent =>
            rw [hf] at parts
            simp only [Option.bind_eq_bind, Option.bind_some] at parts
            rw [he] at parts
            simp only [Option.bind_some] at parts
            split at parts
            · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at parts
              obtain ⟨-, rfl⟩ := parts
              omega
            · rename_i notEmpty
              simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at parts
              obtain ⟨rfl, rfl⟩ := parts
              have allDecimal : ∀ c ∈ body.takeWhile decimalDigit ++ digits, decimalDigit c = true := by
                intro c m
                rcases List.mem_append.mp m with m | m
                · exact List.mem_takeWhile_imp m
                · exact fraction_decimal hf c m
              generalize hs : (body.takeWhile decimalDigit ++ digits).dropWhile (· == '0') = sig
                at notEmpty interop ⊢
              have sigDecimal : ∀ c ∈ sig, decimalDigit c = true := fun c m =>
                allDecimal c ((List.dropWhile_sublist _).subset (hs ▸ m))
              obtain ⟨x, rest, rfl⟩ : ∃ x rest, sig = x :: rest := by
                cases sig with
                | nil => simp at notEmpty
                | cons x rest => exact ⟨x, rest, rfl⟩
              have headNotZero : x ≠ '0' := by
                intro same
                have := List.head?_dropWhile_not (· == '0') (body.takeWhile decimalDigit ++ digits)
                rw [hs] at this
                simp [same] at this
              have coefficient : ((x :: rest).reverse.dropWhile (· == '0')).reverse =
                  x :: ((rest.reverse.dropWhile (· == '0')).reverse) := by
                rw [List.reverse_cons, dropWhile_append_single _ _ (by simpa using headNotZero)]
                simp
              rw [coefficient] at interop ⊢
              have coefficientDecimal : ∀ c ∈ x :: (rest.reverse.dropWhile (· == '0')).reverse,
                  decimalDigit c = true := by
                intro c m
                rcases List.mem_cons.mp m with rfl | m
                · exact sigDecimal _ (by simp)
                · have := (List.dropWhile_sublist _).subset (List.mem_reverse.mp m)
                  exact sigDecimal c (by simp [List.mem_reverse.mp this])
              have bounds := interoperable_adjusted _ x _ _ coefficientDecimal headNotZero interop
              simp only [List.length_cons, Nat.add_sub_cancel]
              exact bounds
    unfold generalNumber
    rw [parts]
    have notOut : (decide (adjusted < -324) || decide (adjusted > 308)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp [interop]
    omega

/-! ## Strings -/

private structure RfcQuotedCodeUnitHead (n n' : Nat) (input chars tail : List Char)
    (u : Nat) (more : List StringAtom) (rest : List Char) : Prop where
  fuel_eq : n = n' + 1
  input_eq : input = '\\' :: 'u' :: chars
  code : codeUnit chars = some (u, tail)
  quoted : rfcQuoted n' tail = some (more, rest)

private theorem rfcQuoted_codeUnit_head {n : Nat} {input : List Char} {u : Nat}
    {more : List StringAtom} {rest : List Char}
    (h : rfcQuoted n input = some (.codeUnit u :: more, rest)) :
    ∃ n' chars tail, RfcQuotedCodeUnitHead n n' input chars tail u more rest := by
  unfold rfcQuoted at h
  split at h
  · contradiction
  · contradiction
  · simp at h
  · next _ _ n' chars =>
    cases hc : codeUnit chars with
    | none => simp [hc] at h
    | some p =>
      obtain ⟨unit, tail⟩ := p
      cases hr : rfcQuoted n' tail with
      | none => simp [hc, hr] at h
      | some q =>
        obtain ⟨suffix, r⟩ := q
        simp [hc, hr] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨n', chars, tail, { fuel_eq := rfl, input_eq := rfl, code := hc, quoted := hr }⟩
  · next _ _ n' escape tail _ =>
    cases hr : rfcQuoted n' tail with
    | none =>
      split at h
      · simp [hr] at h
      · cases hse : shortEscape escape <;> simp_all
    | some q =>
      split at h
      · simp [hr] at h
      · cases hse : shortEscape escape <;> simp_all
  · contradiction
  · next _ _ n' scalar tail _ _ _ _ =>
    split at h
    · contradiction
    · cases hr : rfcQuoted n' tail <;> simp_all

/-- One `\\u` escape, alone or as the high half of a surrogate pair. -/
private theorem unicode_step {rf f : Nat} {tail rest1 r value : List Char} {unit : Nat}
    {suffix : List StringAtom}
    (ih : ∀ m < rf + 1, ∀ (fuel : Nat) (input : List Char) (atoms : List StringAtom)
      (rest value : List Char), input.length ≤ fuel → rfcQuoted m input = some (atoms, rest) →
      Rfc.decodeAtoms atoms = some value → quoted false fuel input = some (value, rest))
    (hc : codeUnit tail = some (unit, rest1)) (hr : rfcQuoted rf rest1 = some (suffix, r))
    (room : tail.length + 1 + 1 ≤ f + 1)
    (decoded : Rfc.decodeAtoms (.codeUnit unit :: suffix) = some value) :
    quoted false (f + 1) ('\\' :: 'u' :: tail) = some (value, r) := by
  have unitBound := codeUnit_bound hc
  have tailLength := codeUnit_length hc
  by_cases basic : unit < 0xd800 ∨ unit ≥ 0xe000
  · have rfcBasic : (decide (unit < 0xd800) ||
        (decide (0xe000 ≤ unit) && decide (unit < 0x10000))) = true := by
      simpa [unitBound] using basic
    rw [Rfc.decodeAtoms.eq_def] at decoded
    simp only [rfcBasic, ↓reduceIte] at decoded
    cases ds : Rfc.decodeAtoms suffix with
    | none => simp [ds] at decoded
    | some s =>
      simp [ds] at decoded
      subst value
      have tailRead := ih rf (by omega) f rest1 suffix r s (by omega) hr ds
      have esc : unicodeEscape tail = some (Char.ofNat unit, rest1) := by
        unfold unicodeEscape
        simp [hc, basic]
      simp [quoted, esc, tailRead]
  · have rfcBasic : (decide (unit < 0xd800) ||
        (decide (0xe000 ≤ unit) && decide (unit < 0x10000))) = false := by
      simpa [unitBound] using basic
    have high : unit < 0xdc00 := by
      by_contra notHigh
      rw [Rfc.decodeAtoms.eq_def] at decoded
      simp only [rfcBasic, Bool.false_eq_true, ↓reduceIte, notHigh] at decoded
      contradiction
    obtain ⟨_ | ⟨atom, more⟩, rfl⟩ : ∃ l, suffix = l := ⟨_, rfl⟩
    · simp [Rfc.decodeAtoms, rfcBasic, high] at decoded
    cases atom with
    | scalar _ => simp [Rfc.decodeAtoms, rfcBasic, high] at decoded
    | codeUnit low =>
      by_cases lowRange : 0xdc00 ≤ low ∧ low < 0xe000
      · cases dm : Rfc.decodeAtoms more with
        | none => simp [Rfc.decodeAtoms, rfcBasic, high, lowRange, dm] at decoded
        | some s =>
          simp [Rfc.decodeAtoms, rfcBasic, high, lowRange, dm] at decoded
          subst value
          obtain ⟨n'', chars2, tail2, step⟩ := rfcQuoted_codeUnit_head hr
          have hc2 := step.code
          have tail2Length := codeUnit_length hc2
          have rest1Eq := step.input_eq
          have rfEq := step.fuel_eq
          rw [rest1Eq] at hc tailLength
          simp only [List.length_cons] at tailLength
          have tailRead := ih n'' (by omega) f tail2 more r s (by omega) step.quoted dm
          have esc : unicodeEscape tail =
              some (Char.ofNat (0x10000 + (unit - 0xd800) * 1024 + (low - 0xdc00)), tail2) := by
            unfold unicodeEscape
            have notLowFirst : ¬ (unit ≥ 0xdc00) := by omega
            have lowOk : ¬ (low < 0xdc00 ∨ low ≥ 0xe000) := by omega
            simp [hc, hc2, basic, notLowFirst, lowOk]
          simp [quoted, esc, tailRead]
      · simp [Rfc.decodeAtoms, rfcBasic, high] at decoded
        omega

/-- The profile's string reader resolves the same escapes as the RFC
reader followed by `Rfc.decodeAtoms`, with enough fuel. -/
private theorem quoted_complete (rfcFuel : Nat) :
    ∀ (fuel : Nat) (input : List Char) (atoms : List StringAtom) (rest value : List Char),
      input.length ≤ fuel → rfcQuoted rfcFuel input = some (atoms, rest) →
      Rfc.decodeAtoms atoms = some value → quoted false fuel input = some (value, rest) := by
  induction rfcFuel using Nat.strong_induction_on with
  | _ rfcFuel ih =>
  intro fuel input atoms rest value room parsed decoded
  cases rfcFuel with
  | zero => simp [rfcQuoted] at parsed
  | succ rf =>
  cases fuel with
  | zero =>
    have : input = [] := List.length_eq_zero_iff.mp (by omega)
    subst input
    simp [rfcQuoted] at parsed
  | succ f =>
  rcases input with _ | ⟨c, tail⟩
  · simp [rfcQuoted] at parsed
  simp only [List.length_cons] at room
  by_cases hq : c = '"'
  · subst hq
    simp [rfcQuoted] at parsed
    obtain ⟨rfl, rfl⟩ := parsed
    simp [Rfc.decodeAtoms] at decoded
    subst value
    simp [quoted]
  by_cases hb : c = '\\'
  · subst hb
    rcases tail with _ | ⟨e, tail⟩
    · simp [rfcQuoted] at parsed
    simp only [List.length_cons] at room
    by_cases hu : e = 'u'
    · subst hu
      cases hc : codeUnit tail with
      | none => simp [rfcQuoted, hc] at parsed
      | some p =>
        obtain ⟨unit, rest1⟩ := p
        cases hr : rfcQuoted rf rest1 with
        | none => simp [rfcQuoted, hc, hr] at parsed
        | some q =>
          obtain ⟨suffix, r⟩ := q
          simp [rfcQuoted, hc, hr] at parsed
          obtain ⟨rfl, rfl⟩ := parsed
          exact unicode_step ih hc hr room decoded
    · cases hs : (if e = '/' then some '/' else shortEscape e) with
      | none =>
        have : rfcQuoted (rf + 1) ('\\' :: e :: tail) = none := by
          rw [rfcQuoted]
          · by_cases hsl : e = '/' <;> simp_all
          · exact hu
        rw [this] at parsed
        contradiction
      | some scalar =>
        cases hr : rfcQuoted rf tail with
        | none =>
          have : rfcQuoted (rf + 1) ('\\' :: e :: tail) = none := by
            rw [rfcQuoted]
            · by_cases hsl : e = '/' <;> simp_all
            · exact hu
          rw [this] at parsed
          contradiction
        | some q =>
          obtain ⟨suffix, r⟩ := q
          have : rfcQuoted (rf + 1) ('\\' :: e :: tail) = some (.scalar scalar :: suffix, r) := by
            rw [rfcQuoted]
            · by_cases hsl : e = '/'
              · simp_all
                exact hs
              · simp_all
            · exact hu
          rw [this] at parsed
          simp only [Option.some.injEq, Prod.mk.injEq] at parsed
          obtain ⟨rfl, rfl⟩ := parsed
          simp only [Rfc.decodeAtoms] at decoded
          cases ds : Rfc.decodeAtoms suffix with
          | none => simp [ds] at decoded
          | some s =>
            simp [ds] at decoded
            subst value
            have tailRead := ih rf (by omega) f tail suffix r s (by omega) hr ds
            rw [quoted]
            · by_cases hsl : e = '/'
              · simp_all
                exact hs
              · simp_all
            · exact hu
  · by_cases control : c.toNat < 32
    · have : rfcQuoted (rf + 1) (c :: tail) = none := by
        rw [rfcQuoted] <;> simp_all
      rw [this] at parsed
      contradiction
    cases hr : rfcQuoted rf tail with
    | none =>
      have : rfcQuoted (rf + 1) (c :: tail) = none := by
        rw [rfcQuoted] <;> simp_all
      rw [this] at parsed
      contradiction
    | some q =>
      obtain ⟨suffix, r⟩ := q
      have : rfcQuoted (rf + 1) (c :: tail) = some (.scalar c :: suffix, r) := by
        rw [rfcQuoted] <;> simp_all
      rw [this] at parsed
      simp only [Option.some.injEq, Prod.mk.injEq] at parsed
      obtain ⟨rfl, rfl⟩ := parsed
      simp only [Rfc.decodeAtoms] at decoded
      cases ds : Rfc.decodeAtoms suffix with
      | none => simp [ds] at decoded
      | some s =>
        simp [ds] at decoded
        subst value
        have tailRead := ih rf (by omega) f tail suffix r s (by omega) hr ds
        rw [quoted] <;> simp_all

/-! ## Tokens -/

private theorem readToken_complete
    {readString : List Char → Option (List Char × List Char)}
    {readRfcString : List Char → Option (List StringAtom × List Char)}
    {readNumber : List Char → Option Decimal}
    (strings : ∀ input atoms rest value, readRfcString input = some (atoms, rest) →
      Rfc.decodeAtoms atoms = some value → readString input = some (value, rest))
    (numbers : ∀ input number, rfcNumber input = some number → number.interoperable = true →
      readNumber input = some number)
    (read : readToken readRfcString rfcNumber input = some (rfc, rest))
    (decoded : decodeRfcToken rfc = some token)
    (good : ∀ number, rfc = .number number → number.interoperable = true) :
    readToken readString readNumber input = some (token, rest) := by
  unfold readToken at read
  split at read
  case h_1 => contradiction
  case h_11 tail =>
    change (readRfcString tail >>= fun pair => some (.string pair.1, pair.2)) =
      some (rfc, rest) at read
    cases checked : readRfcString tail with
    | none => simp [checked] at read
    | some pair =>
      obtain ⟨atoms, suffix⟩ := pair
      simp [checked] at read
      obtain ⟨rfl, rfl⟩ := read
      simp only [decodeRfcToken, Option.map_eq_some_iff] at decoded
      obtain ⟨value, hv, rfl⟩ := decoded
      have wire := strings _ _ _ _ checked hv
      simp [readToken, wire]
  case h_12 =>
    change (rfcNumber (input.takeWhile numberChar) >>= fun number =>
      some (.number number, input.drop (input.takeWhile numberChar).length)) =
      some (rfc, rest) at read
    cases checked : rfcNumber (input.takeWhile numberChar) with
    | none => simp [checked] at read
    | some number =>
      simp [checked] at read
      obtain ⟨rfl, rfl⟩ := read
      simp only [decodeRfcToken, Option.some.injEq] at decoded
      subst decoded
      have wire := numbers _ _ checked (good number rfl)
      rw [readToken]
      · simp [wire]
      all_goals assumption
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    simp only [decodeRfcToken, Option.some.injEq] at decoded
    subst decoded
    simp [readToken]

private theorem lexWithFuel_complete
    {read : List Char → Option (Token × List Char)}
    {readRfc : List Char → Option (RfcToken × List Char)}
    (reads : ∀ input rfc rest token, readRfc input = some (rfc, rest) →
      decodeRfcToken rfc = some token → (∀ number, rfc = .number number → number.interoperable = true) →
      read input = some (token, rest))
    (parsed : lexWithFuel trim readRfc fuel input = some rfcs)
    (aligned : RfcTokens rfcs tokens)
    (good : ∀ number, TokenOf.number number ∈ rfcs → number.interoperable = true) :
    lexWithFuel trim read fuel input = some tokens := by
  induction fuel generalizing input rfcs tokens with
  | zero =>
    simp only [lexWithFuel] at parsed ⊢
    split at parsed
    · have : rfcs = [] := by simpa using parsed.symm
      subst rfcs
      cases aligned
      simp_all
    · contradiction
  | succ fuel ih =>
    simp only [lexWithFuel] at parsed ⊢
    split at parsed
    · have : rfcs = [] := by simpa using parsed.symm
      subst rfcs
      cases aligned
      simp_all
    · rename_i nonempty
      rw [ite_eq_right nonempty]
      cases head : readRfc (trim input) with
      | none => simp [head] at parsed
      | some pair =>
        obtain ⟨rfcHead, rest⟩ := pair
        cases tail : lexWithFuel trim readRfc fuel rest with
        | none => simp [head, tail] at parsed
        | some suffix =>
          simp [head, tail] at parsed
          subst rfcs
          cases aligned with
          | cons decoded related =>
            have first := reads _ _ _ _ head decoded (fun number same => good number (by simp [same]))
            have others := ih tail related (fun number member => good number (by simp [member]))
            simp [first, others]

/-- The converse of `generalTokens_refines_rfc`: the profile's general lexer
reads every RFC token sequence whose strings resolve to Unicode scalars and
whose numbers have interoperable magnitude. -/
theorem generalTokens_complete (lexed : rfcTokens chars = some rfcs)
    (aligned : RfcTokens rfcs tokens)
    (good : ∀ number, TokenOf.number number ∈ rfcs → number.interoperable = true) :
    generalTokens chars = some tokens := by
  unfold generalTokens rfcTokens at *
  apply lexWithFuel_complete _ lexed aligned good
  intro input rfc rest token read decoded numberGood
  exact readToken_complete
    (fun input atoms rest value wire resolved =>
      quoted_complete input.length input.length input atoms rest value (Nat.le_refl _) wire resolved)
    (fun _ _ => generalNumber_complete) read decoded numberGood

end JsonProtoSpec
