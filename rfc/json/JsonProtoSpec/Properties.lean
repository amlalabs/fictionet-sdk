module

public import JsonProtoSpec.Rfc
public import JsonProtoSpec.Decision
public import JsonProtoSpec.Properties.Parser
import all JsonProtoSpec.Lexical
import all JsonProtoSpec.Grammar
import all JsonProtoSpec.Rfc
import all JsonProtoSpec.Properties.Parser

namespace JsonProtoSpec.Properties

open JsonProtoSpec JsonProtoSpec.Rfc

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
