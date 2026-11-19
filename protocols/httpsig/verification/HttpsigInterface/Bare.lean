module

public import HttpsigInterface.Parameter
public import HttpsigInterface.Numeric
public import HttpsigInterface.Boolean
public import HttpsigInterface.ByteSequence
public import HttpsigInterface.StringRoundTrip
public import HttpsigInterface.DisplayUtf8
public import StructuredFields.Progress

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- The wire arena stores numeric values directly and references exact input
    spans for the encoded lexical values. -/
def BareRepresents (input : Slice U8) : sf.Bare → StructuredFields.Bare → Prop
  | .Integer n, .integer value | .Decimal n, .decimal value | .Date n, .date value => n.val = value
  | .Boolean .False, .boolean false | .Boolean .True, .boolean true => True
  | .Token span, .token value =>
    span.start.val ≤ span.end.val ∧ span.end.val ≤ input.val.length ∧
      (input.val.slice span.start.val span.end.val).map charOf = value
  | .String span, .string value =>
    span.start.val ≤ span.end.val ∧ span.end.val ≤ input.val.length ∧
      StructuredFields.parseString ((input.val.slice span.start.val span.end.val).map charOf ++ ['"']) =
        some (value, [])
  | .Bytes span, .bytes value =>
    span.start.val ≤ span.end.val ∧ span.end.val ≤ input.val.length ∧
      StructuredFields.decode64 ((input.val.slice span.start.val span.end.val).map charOf) = some value
  | .Display span, .display value =>
    span.start.val ≤ span.end.val ∧ span.end.val ≤ input.val.length ∧
      ∃ decoded, StructuredFields.parseDisplay
        ((input.val.slice span.start.val span.end.val).map charOf ++ ['"']) = some (decoded, []) ∧
        String.fromUTF8? decoded.toByteArray = some value
  | _, _ => False

private def BareOutput (input : Slice U8) (next : sf.Reader)
    (result : core.result.Result sf.Bare sf.Error) : Option (StructuredFields.Bare × List Char) → Prop
  | none => result = .Err .Syntax
  | some (value, tail) =>
    ∃ bare, result = .Ok bare ∧ BareRepresents input bare value ∧
      (input.val.drop next.at.val).map charOf = tail

private def BareAt (input : Slice U8) (reader : sf.Reader) : Prop :=
  ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧
    reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧ next.used = reader.used ∧
    BareOutput input next result (StructuredFields.bare ((input.val.drop reader.at.val).map charOf))

private theorem ascii_val (c : U8) : (charOf c).toNat = c.val := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256, (charOf (octet i)).toNat = (octet i).val := by decide +kernel
  let i : Fin 256 := ⟨c.val, by scalar_tac⟩
  have eq : octet i = c := by
    apply UScalar.eq_imp
    simp [octet, i]
  simpa only [eq] using checked i

private theorem numeric_clause (input : Slice U8) (next : sf.Reader) (result)
    (spec : Option (StructuredFields.Bare × List Char))
    (numeric : NumericResult input next spec result) :
    BareOutput input next result spec := by
  cases spec with
  | none => exact numeric
  | some pair =>
    obtain ⟨value, tail⟩ := pair
    obtain ⟨suffix, _, matched⟩ := numeric
    cases value <;> try exact False.elim matched
    all_goals
      obtain ⟨out, eq, value⟩ := matched
      exact ⟨_, eq, value, suffix⟩

private theorem bare_numeric (input : Slice U8) (reader : sf.Reader) (c : U8) (rest : List U8)
    (opening : input.val.drop reader.at.val = c :: rest)
    (numeric : charOf c = '-' ∨ StructuredFields.digits (charOf c) = true) :
    BareAt input reader := by
  obtain ⟨result, next, run, arena, low, high, correct⟩ := number_bare_refines reader input c rest opening numeric
  exact ⟨result, next, run, low, high, arena, numeric_clause input next result _ correct⟩

private theorem bare_date (input : Slice U8) (reader : sf.Reader) (rest : List U8)
    (opening : input.val.drop reader.at.val = 64#u8 :: rest) :
    BareAt input reader := by
  obtain ⟨result, next, run, arena, low, high, correct⟩ := date_refines reader input rest opening
  exact ⟨result, next, run, low, high, arena, numeric_clause input next result _ correct⟩

private theorem bare_string (input : Slice U8) (reader : sf.Reader) (rest : List U8)
    (opening : input.val.drop reader.at.val = 34#u8 :: rest) :
    BareAt input reader := by
  obtain ⟨result, next, run, arena, low, high, correct⟩ := string_refines_bounded reader input rest opening
  refine ⟨result, next, run, Nat.le_of_lt low, high, arena, ?_⟩
  have first : (input.val.drop reader.at.val).map charOf = '"' :: rest.map charOf := by rw [opening]; rfl
  rw [first]
  cases value : StructuredFields.parseString (rest.map charOf) with
  | none =>
    rw [StructuredFields.bare.eq_1, value]
    rw [value] at correct
    exact correct
  | some pair =>
    obtain ⟨chars, tail⟩ := pair
    rw [value] at correct
    obtain ⟨start, finish, eq, _, ordered, finishVal, _, suffix, _⟩ := correct
    have afterQuote : input.val.drop (reader.at.val + 1) = rest := by
      rw [← List.drop_drop, opening]
      rfl
    have decoded := parsed_string_span_value reader input ⟨start, finish⟩ next chars tail
      (eq ▸ run) (by rw [afterQuote]; exact value)
    simp only [StructuredFields.bare.eq_1, value]
    exact ⟨_, eq, ⟨ordered, by change finish.val ≤ input.val.length; omega, decoded.1⟩, suffix⟩

private theorem bare_bytes (input : Slice U8) (reader : sf.Reader) (rest : List U8)
    (opening : input.val.drop reader.at.val = 58#u8 :: rest) :
    BareAt input reader := by
  obtain ⟨result, next, run, arena, low, high, correct⟩ := byte_sequence_refines_bounded reader input rest opening
  refine ⟨result, next, run, Nat.le_of_lt low, high, arena, ?_⟩
  have first : (input.val.drop reader.at.val).map charOf = ':' :: rest.map charOf := by rw [opening]; rfl
  rw [first]
  cases spec : StructuredFields.bare (':' :: rest.map charOf) with
  | none => simpa only [spec, BareOutput] using correct
  | some pair =>
    obtain ⟨value, tail⟩ := pair
    rw [spec] at correct
    cases value with
    | bytes decoded =>
      obtain ⟨start, finish, eq, _, ordered, stop, _, suffix, span⟩ := correct
      exact ⟨_, eq, ⟨ordered, by change finish.val ≤ input.val.length; omega, span⟩, suffix⟩
    | integer _ | decimal _ | date _ | token _ | boolean _ | string _ | display _ =>
      exfalso
      rw [StructuredFields.bare.eq_3] at spec
      split at spec <;> simp_all [Option.bind_eq_some_iff]

private abbrev TokenBranch (c : U8) : Prop :=
  c.val ∉ ([34, 37, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 63, 64] : List Nat)

private theorem token_dispatch (input : Slice U8) (reader : sf.Reader) (c : U8)
    (peek : sf.Reader.peek reader input = .ok c) (branch : TokenBranch c) :
    sf.Reader.bare reader input = (do
      let (r, next) ← sf.Reader.token reader input
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue span => Result.ok (.Ok (.Token span), next)
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          sf.Bare (core.convert.FromSame sf.Error) residual
        .ok (error, next)) := by
  simp only [sf.Reader.bare, peek, bind_ok]
  unfold TokenBranch at branch
  split <;> first | rfl | exact (branch (by decide)).elim

private theorem token_model (c : U8) (rest : List U8) (branch : TokenBranch c) :
    StructuredFields.bare (charOf c :: rest.map charOf) =
      (fun pair => (.token pair.1, pair.2)) <$> StructuredFields.token (charOf c :: rest.map charOf) := by
  have excluded (marker : Char) (present : marker.toNat ∈
      ([34, 37, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 63, 64] : List Nat)) :
      charOf c ≠ marker := by
    intro eq
    apply branch
    rw [← ascii_val c, eq]
    exact present
  have notDigit : StructuredFields.digits (charOf c) = false := by
    let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
    have checked : ∀ i : Fin 256, TokenBranch (octet i) →
        StructuredFields.digits (charOf (octet i)) = false := by decide +kernel
    let i : Fin 256 := ⟨c.val, by scalar_tac⟩
    have eq : octet i = c := by
      apply UScalar.eq_imp
      simp [octet, i]
    simpa only [eq] using checked i (by simpa only [eq] using branch)
  have notQuestion := excluded '?' (by decide)
  rw [StructuredFields.bare.eq_7 _ _
    (excluded '"' (by decide)) (fun _ eq _ => excluded '%' (by decide) eq)
    (excluded ':' (by decide)) (fun _ eq _ => notQuestion eq) (fun _ eq _ => notQuestion eq)
    (excluded '@' (by decide))]
  simp only [beq_eq_false_iff_ne.mpr (excluded '-' (by decide)), notDigit, Bool.false_or, Bool.false_eq_true,
    ite_false]
  cases StructuredFields.token (charOf c :: rest.map charOf) <;> rfl

private theorem branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) =
      .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

private theorem branch_syntax {α : Type} :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err sf.Error.Syntax) =
      .ok (.Break (.Err sf.Error.Syntax)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) sf.Error.Syntax)
  exact run

private theorem residual_syntax :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      sf.Bare (core.convert.FromSame sf.Error) (.Err .Syntax) = .ok (.Err .Syntax) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      sf.Bare (core.convert.FromSame sf.Error) .Syntax .Syntax rfl)
  exact run

private theorem bare_eof (input : Slice U8) (reader : sf.Reader)
    (bound : reader.at.val ≤ input.val.length) (opening : input.val.drop reader.at.val = []) :
    BareAt input reader := by
  have peek : sf.Reader.peek reader input = .ok 0#u8 := by
    rw [sf.Reader.peek, byte_from_drop, opening]
    rfl
  have token : sf.Reader.token reader input = .ok (.Err .Syntax, reader) := by
    simpa [ReadsWord, opening, StructuredFields.word] using token_refines reader input
  have run : sf.Reader.bare reader input = .ok (.Err .Syntax, reader) := by
    rw [token_dispatch input reader 0#u8 peek (by decide)]
    simp [token, bind_ok, branch_syntax, residual_syntax]
  exact ⟨.Err .Syntax, reader, run, Nat.le_refl _, bound, rfl, by rw [opening]; rfl⟩

private theorem bare_token (input : Slice U8) (reader : sf.Reader) (c : U8) (rest : List U8)
    (bound : reader.at.val ≤ input.val.length)
    (opening : input.val.drop reader.at.val = c :: rest) (branch : TokenBranch c) :
    BareAt input reader := by
  have peek : sf.Reader.peek reader input = .ok c := by
    simp only [sf.Reader.peek, byte_from_drop, opening, List.head?_cons, Option.getD_some]
  have dispatch := token_dispatch input reader c peek branch
  have model : StructuredFields.bare ((input.val.drop reader.at.val).map charOf) =
      (fun pair => (.token pair.1, pair.2)) <$> StructuredFields.token ((input.val.drop reader.at.val).map charOf) := by
    rw [opening, List.map_cons]
    exact token_model c rest branch
  have scanned := token_refines reader input
  unfold ReadsWord at scanned
  change (match StructuredFields.token ((input.val.drop reader.at.val).map charOf) with
    | none => _
    | some (word, _) => _) at scanned
  cases spec : StructuredFields.token ((input.val.drop reader.at.val).map charOf) with
  | none =>
    rw [spec] at scanned
    refine ⟨.Err .Syntax, reader, ?_, Nat.le_refl _, bound, rfl, ?_⟩
    · simp [dispatch, scanned, bind_ok, branch_syntax, residual_syntax]
    · rw [model, spec]
      rfl
  | some pair =>
    obtain ⟨value, tail⟩ := pair
    rw [spec] at scanned
    obtain ⟨stop, run, len⟩ := scanned
    let span := sf.Span.mk reader.at stop
    let next := { reader with «at» := stop }
    obtain ⟨chars, suffix, read, _, nonempty, within, _, _, selected⟩ :=
      word_span _ _ reader input (token_refines reader input) run
    have paired : (chars, suffix) = (value, tail) := by
      exact Option.some.inj (read.symm.trans spec)
    have part := word_parts StructuredFields.tokenStart StructuredFields.tokenChar spec
    have tailEq : (input.val.drop stop.val).map charOf = tail := by
      rw [len, ← List.drop_drop, List.map_drop, part, List.drop_left]
    refine ⟨.Ok (.Token span), next, ?_, ?_, within, rfl, ?_⟩
    · simp [dispatch, run, bind_ok, branch_ok, span, next]
    · change reader.at.val ≤ stop.val
      omega
    · rw [model, spec]
      exact ⟨.Token span, rfl, ⟨Nat.le_of_lt nonempty, within,
        selected.trans (congrArg Prod.fst paired)⟩, tailEq⟩

private theorem bare_display (input : Slice U8) (reader : sf.Reader) (rest : List U8)
    (opening : input.val.drop reader.at.val = 37#u8 :: rest) :
    BareAt input reader := by
  obtain ⟨result, next, run, arena, low, high, correct⟩ := display_prefix_bounded reader input rest opening
  refine ⟨result, next, run, low, high, arena, ?_⟩
  have first : (input.val.drop reader.at.val).map charOf = '%' :: rest.map charOf := by rw [opening]; rfl
  rw [first]
  cases spec : StructuredFields.bare ('%' :: rest.map charOf) with
  | none => simpa only [spec, BareOutput] using correct
  | some pair =>
    obtain ⟨value, tail⟩ := pair
    rw [spec] at correct
    cases value with
    | display decoded =>
      obtain ⟨span, eq, _, ordered, stop, suffix, spanDecode⟩ := correct
      exact ⟨_, eq, ⟨ordered, by omega, spanDecode⟩, suffix⟩
    | integer _ | decimal _ | date _ | token _ | boolean _ | string _ | bytes _ =>
      exfalso
      cases rest with
      | nil => simp [StructuredFields.bare, StructuredFields.token, StructuredFields.word,
          StructuredFields.tokenStart, StructuredFields.alpha, StructuredFields.lower, StructuredFields.digits] at spec
      | cons c more =>
        by_cases quoted : charOf c = '"'
        · rw [List.map_cons, quoted, StructuredFields.bare.eq_2] at spec
          cases read : StructuredFields.parseDisplay (more.map charOf) with
          | none => simp [read] at spec
          | some pair =>
            obtain ⟨bytes, suffix⟩ := pair
            cases utf : String.fromUTF8? ⟨bytes.toArray⟩ <;> simp [read, utf] at spec
        · rw [List.map_cons, StructuredFields.bare.eq_7] at spec
          · simp [StructuredFields.token, StructuredFields.word, StructuredFields.tokenStart,
              StructuredFields.alpha, StructuredFields.lower, StructuredFields.digits] at spec
          all_goals simp_all

private theorem boolean_kind (body : List Char) (value : StructuredFields.Bare) (tail : List Char)
    (parsed : StructuredFields.bare ('?' :: body) = some (value, tail)) :
    ∃ truth, value = .boolean truth := by
  cases body with
  | nil =>
    simp [StructuredFields.bare, StructuredFields.token, StructuredFields.word,
      StructuredFields.tokenStart, StructuredFields.alpha, StructuredFields.lower, StructuredFields.digits] at parsed
  | cons c rest =>
    by_cases zero : c = '0'
    · subst c
      exact ⟨false, (Prod.mk.inj (Option.some.inj parsed)).1.symm⟩
    by_cases one : c = '1'
    · subst c
      exact ⟨true, (Prod.mk.inj (Option.some.inj parsed)).1.symm⟩
    rw [StructuredFields.bare.eq_7] at parsed
    · simp [StructuredFields.token, StructuredFields.word, StructuredFields.tokenStart,
        StructuredFields.alpha, StructuredFields.lower, StructuredFields.digits] at parsed
    all_goals simp_all

private theorem bare_boolean (input : Slice U8) (reader : sf.Reader) (rest : List U8)
    (opening : input.val.drop reader.at.val = 63#u8 :: rest) :
    BareAt input reader := by
  obtain ⟨result, next, run, arena, low, high, correct⟩ := boolean_prefix_refines reader input rest opening
  refine ⟨result, next, run, low, high, arena, ?_⟩
  have first : (input.val.drop reader.at.val).map charOf = '?' :: rest.map charOf := by rw [opening]; rfl
  rw [first]
  cases spec : StructuredFields.bare ('?' :: rest.map charOf) with
  | none => simpa only [spec, BareOutput] using correct
  | some pair =>
    obtain ⟨value, tail⟩ := pair
    obtain ⟨truth, rfl⟩ := boolean_kind _ _ _ spec
    rw [spec] at correct
    cases truth <;> exact ⟨_, correct.1, trivial, correct.2⟩

private theorem bare_branches (c : U8) :
    TokenBranch c ∨ (charOf c = '-' ∨ StructuredFields.digits (charOf c) = true) ∨
      c = 34#u8 ∨ c = 37#u8 ∨ c = 58#u8 ∨ c = 63#u8 ∨ c = 64#u8 := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256,
      TokenBranch (octet i) ∨ (charOf (octet i) = '-' ∨ StructuredFields.digits (charOf (octet i)) = true) ∨
      octet i = 34#u8 ∨ octet i = 37#u8 ∨ octet i = 58#u8 ∨ octet i = 63#u8 ∨ octet i = 64#u8 := by
    decide +kernel
  let i : Fin 256 := ⟨c.val, by scalar_tac⟩
  have eq : octet i = c := by
    apply UScalar.eq_imp
    simp [octet, i]
  simpa only [eq] using checked i

/-- For every in-bounds input cursor, the translated Bare Item parser agrees
    with RFC 9651 on acceptance, the semantic value and its exact suffix.
    The cursor remains in bounds and the arena usage is preserved. -/
theorem bare_refines (input : Slice U8) : ParameterBareRefines (BareRepresents input) input := by
  intro reader bound
  change BareAt input reader
  cases opening : input.val.drop reader.at.val with
  | nil => exact bare_eof input reader bound opening
  | cons c rest =>
    rcases bare_branches c with token | numeric | rfl | rfl | rfl | rfl | rfl
    · exact bare_token input reader c rest bound opening token
    · exact bare_numeric input reader c rest opening numeric
    · exact bare_string input reader rest opening
    · exact bare_display input reader rest opening
    · exact bare_bytes input reader rest opening
    · exact bare_boolean input reader rest opening
    · exact bare_date input reader rest opening

/-- A successful translated Bare Item read advances its cursor. -/
theorem bare_success_progress (input : Slice U8) (reader next : sf.Reader) (wire : sf.Bare)
    (bound : reader.at.val ≤ input.val.length)
    (read : sf.Reader.bare reader input = .ok (.Ok wire, next)) :
    reader.at.val < next.at.val := by
  obtain ⟨result, other, run, _, high, _, correct⟩ := bare_refines input reader bound
  rw [read] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  cases parsed : StructuredFields.bare ((input.val.drop reader.at.val).map charOf) with
  | none =>
    rw [parsed] at correct
    cases correct
  | some pair =>
    obtain ⟨value, tail⟩ := pair
    rw [parsed] at correct
    obtain ⟨_, _, _, suffix⟩ := correct
    have progress := StructuredFields.bare_progress _ _ _ parsed
    rw [← suffix, List.length_map, List.length_map, List.length_drop, List.length_drop] at progress
    omega

/-- The translated parser reads and stores one RFC Parameter with its
    semantic value when room is available. Rejection preserves the arena. -/
theorem parse_parameter_refines (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node)
    (body : List U8) (opening : input.val.drop reader.at.val = 59#u8 :: body)
    (room : reader.used.val ≤ nodes.val.length) :
    ParameterRefines (BareRepresents input) input reader nodes body :=
  parameter_refines _ input reader nodes body opening room (bare_refines input) trivial

end HttpsigInterface
