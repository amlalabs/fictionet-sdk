module

public import JsonProofs.Effect.Lex.HexQuad
import all FictionetProtoJson.Groups.lex_escape_at
import all FictionetProtoJson.Groups.lex_scalar_at
import all FictionetProtoJson.Groups.lex_unicode_escape
public import FictionetProtoJson.Groups.lex_escape_at
public import FictionetProtoJson.Groups.lex_scalar_at
public import FictionetProtoJson.Groups.lex_unicode_escape

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-! ### Unicode escape (`\uXXXX` and surrogate pairs) -/

theorem unicode_escape_progress (input : Slice U8) (start : Usize) :
    WP.spec (lex.unicode_escape input start) (ScalarStepWithin input start) := by
  unfold lex.unicode_escape
  apply WP.spec_bind (hex_quad_spec input start)
  intro result checked
  cases result with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ScalarStepWithin]
  | Ok scalar =>
    have room : start.val + 4 ≤ input.length := checked.1
    have bound : input.length ≤ Usize.max := input.length_ineq
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    apply WP.spec_bind (Usize.add_spec (x := start) (y := 4#usize) (by scalar_tac))
    intro ending endingSpec
    have endingVal : ending.val = start.val + 4 := endingSpec
    simp only [lexer_is_surrogate_spec, bind_ok, decide_eq_true_eq]
    split
    · rename_i surrogate
      have lower : 55296 ≤ scalar.val := surrogate.1
      apply WP.spec_mono (surrogate_pair_progress input ending scalar lower)
      exact fun _ => scalar_step_shift (by omega)
    · apply WP.spec_bind (lexer_validate_scalar_spec scalar)
      intro valid code
      cases valid with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ScalarStepWithin]
      | Ok _ =>
        simp only [bind_ok]
        apply WP.spec_bind (Usize.sub_spec (x := ending) (y := 1#usize) (by scalar_tac))
        intro last lastSpec
        have lastVal : last.val = ending.val - 1 := lastSpec.1
        apply WP.spec_bind (Slice.index_usize_spec input last (by omega))
        intro lastByte _
        apply WP.spec_bind (unicode_spelling_returns scalar lastByte)
        intro spelling _
        rw [WP.spec_ok]
        exact scalar_step_room input start ending scalar spelling code (by omega) (by omega)

/-- Witness for a BMP `\uXXXX` escape decoded by `lex.unicode_escape`. -/
structure UnicodeUnitOk (input : Slice U8) (quad ending : Usize) (code : U32) (spelling : Spelling) : Prop where
  quad_ok : lex.hex_quad input quad = ok (.Ok code)
  ending_val : ending.val = quad.val + 4
  valid : InteroperableCode code
  last_byte : ∃ byte : U8, input.val[quad.val + 3]? = some byte ∧
    lex.unicode_escape_spelling code byte = ok spelling

/-- Witness for a surrogate-pair `\uXXXX\uYYYY` escape decoded by `lex.unicode_escape`. -/
structure UnicodeSurrogateOk (input : Slice U8) (quad ending : Usize) (code : U32) (spelling : Spelling) where
  high : U32
  quad_ok : lex.hex_quad input quad = ok (.Ok high)
  high_lower : 55296 ≤ high.val
  after : Usize
  after_val : after.val = quad.val + 4
  pair_ok : SurrogatePairOk input after high ending code spelling

/-- Any successful `lex.unicode_escape` decode is either a BMP unit or a surrogate pair. -/
theorem unicode_escape_of_ok (input : Slice U8) (quad : Usize) :
    WP.spec (lex.unicode_escape input quad) (fun result =>
      match result with
      | .Err _ => True
      | .Ok (ending, code, spelling) =>
        UnicodeUnitOk input quad ending code spelling ∨
        Nonempty (UnicodeSurrogateOk input quad ending code spelling)) := by
  unfold lex.unicode_escape
  have quadCheck := hex_quad_spec input quad
  cases quadEval : lex.hex_quad input quad with
  | div => simp [quadEval] at quadCheck
  | vis _ _ => simp [quadEval] at quadCheck
  | ret result =>
    rw [quadEval, WP.spec_ok] at quadCheck
    simp only [bind_ok]
    cases result with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok code =>
      have room : quad.val + 4 ≤ input.length := quadCheck.1
      have bound := input.length_ineq
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply WP.spec_bind (Usize.add_spec (x := quad) (y := 4#usize) (by scalar_tac))
      intro ending advanced
      have endVal : ending.val = quad.val + 4 := advanced
      simp only [lexer_is_surrogate_spec, bind_ok, decide_eq_true_eq]
      split
      · rename_i surrogate
        apply WP.spec_mono (surrogate_pair_of_ok input ending code surrogate.1)
        intro res pairRes
        cases res with
        | Err _ => trivial
        | Ok triple =>
          obtain ⟨finalEnd, finalCode, finalSpelling⟩ := triple
          obtain ⟨pairRes⟩ := pairRes
          exact Or.inr
            ⟨{ high := code
               quad_ok := quadEval
               high_lower := surrogate.1
               after := ending
               after_val := endVal
               pair_ok := pairRes }⟩
      · apply WP.spec_bind (lexer_validate_scalar_spec code)
        intro validated valid
        cases validated with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok _ =>
          simp only [bind_ok]
          apply WP.spec_bind (Usize.sub_spec (x := ending) (y := 1#usize) (by scalar_tac))
          intro last previous
          have lastVal : last.val = quad.val + 3 := by scalar_tac
          have inside : last.val < input.length := by omega
          apply WP.spec_bind (Slice.index_usize_spec input last inside)
          intro byte indexed
          have spRet := unicode_spelling_returns code byte
          cases spEval : lex.unicode_escape_spelling code byte with
          | div => simp [spEval] at spRet
          | vis _ _ => simp [spEval] at spRet
          | ret sp =>
            simp only [bind_ok, WP.spec_ok]
            refine Or.inl
              { quad_ok := quadEval
                ending_val := endVal
                valid := valid
                last_byte := ⟨byte, ?_, spEval⟩ }
            rw [← lastVal, List.getElem?_eq_getElem inside, indexed]

/-- Forward evaluation of `lex.unicode_escape` on an interoperable BMP escape. -/
theorem unicode_escape_unit_refines_fold (input : Slice U8) (start : Usize) (a b c d : Char)
    (rest : List Nat) (scalar : Char)
    (wire : (input.val.drop start.val).map (·.val) = [a, b, c, d].map Char.toNat ++ rest)
    (value : hexFold 0 [a, b, c, d] = some scalar.toNat)
    (interoperable : NoncharacterFree scalar) :
    WP.spec (lex.unicode_escape input start)
      (ScalarEvalSpec start 4 scalar (unicodeEscapeSpelling scalar.toNat d)) := by
  have size := congrArg List.length wire
  simp only [List.length_map, List.length_drop, List.length_append,
    List.length_cons, List.length_nil] at size
  change input.length - start.val = _ at size
  have room : start.val + 4 ≤ input.length := by omega
  have bound := input.length_ineq
  have lastOctet : (input.val[start.val + 3]?).map (·.val) = some d.toNat := by
    have indexed := congrArg (fun bytes : List Nat => bytes[3]?) wire
    simpa only [List.getElem?_map, List.getElem?_drop, List.map_cons, List.map_nil,
      List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero] using indexed
  unfold lex.unicode_escape
  apply WP.spec_bind (hex_quad_refines_fold input start [a, b, c, d] rest wire rfl)
  intro result checked
  rw [value] at checked
  cases result with
  | Err error => exact False.elim checked
  | Ok code =>
    have same : code.val = scalar.toNat := checked
    have noSurrogate : ¬ (55296 ≤ scalar.toNat ∧ scalar.toNat ≤ 57343) := by
      have valid := scalar.valid
      change Char.isValidCharNat scalar.toNat at valid
      rcases valid with small | ⟨large, _⟩ <;> omega
    have notPair : lex.is_surrogate code = ok false := by
      rw [lexer_is_surrogate_spec, same]
      simp [noSurrogate]
    have accepted : lex.validate_scalar code = ok (.Ok ()) := by
      have charValid := scalar.valid
      rw [lexerScalarAccepted, same]
      have range : scalar.toNat ≤ 0x10ffff := by
        change scalar.val.toNat ≤ 0x10ffff
        rcases charValid with hsmall | ⟨_, hlarge⟩ <;> omega
      exact ⟨range, noSurrogate, interoperable.1, interoperable.2⟩
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    apply WP.spec_bind (Usize.add_spec (x := start) (y := 4#usize) (by scalar_tac))
    intro ending addition
    have endVal : ending.val = start.val + 4 := addition
    simp only [notPair, bind_ok, Bool.false_eq_true, ↓reduceIte, accepted]
    apply WP.spec_bind (Usize.sub_spec (x := ending) (y := 1#usize) (by scalar_tac))
    intro last subtraction
    have lastVal : last.val = start.val + 3 := by scalar_tac
    have inside : last.val < input.length := by omega
    apply WP.spec_bind (Slice.index_usize_spec input last inside)
    intro byte read
    have lastMatches : byte.val = d.toNat := by
      rw [← lastVal, List.getElem?_eq_getElem inside, ← read] at lastOctet
      exact Option.some.inj lastOctet
    rw [unicode_escape_spelling_refines code byte d lastMatches, bind_ok, WP.spec_ok]
    exact ⟨{ ending := ending, code := code, result_eq := by rw [same], end_val := endVal, code_val := same }⟩

/-- Witness reducing `lex.unicode_escape` on a high surrogate to `lex.surrogate_pair`. -/
structure LowSurrogateStep (input : Slice U8) (start : Usize) (high : Nat) where
  second : Usize
  unit : U32
  second_val : second.val = start.val + 4
  unit_val : unit.val = high
  step : lex.unicode_escape input start = lex.surrogate_pair input second unit

/-- Forward evaluation of `lex.unicode_escape` when the first quad is a surrogate,
reducing directly to `lex.surrogate_pair`. -/
theorem unicode_escape_surrogate_step_fold (input : Slice U8) (start : Usize)
    (a b c d : Char) (following : List Nat) (high : Nat)
    (wire : (input.val.drop start.val).map (·.val) = [a, b, c, d].map Char.toNat ++ following)
    (highRead : hexFold 0 [a, b, c, d] = some high)
    (highRange : 55296 ≤ high ∧ high ≤ 57343) :
    Nonempty (LowSurrogateStep input start high) := by
  have size := congrArg List.length wire
  simp only [List.length_map, List.length_drop, List.length_append, List.length_cons, List.length_nil] at size
  change input.length - start.val = _ at size
  have room : start.val + 4 ≤ input.length := by omega
  have bound : input.length ≤ Usize.max := input.length_ineq
  obtain ⟨res, quadEval, checked⟩ :=
    Runtime.ok_value (hex_quad_refines_fold input start [a, b, c, d] following wire rfl)
  rw [highRead] at checked
  cases res with
  | Err _ => exact False.elim checked
  | Ok unit =>
    have unitVal : unit.val = high := checked
    obtain ⟨second, addEval, secondVal⟩ :=
      Runtime.ok_value (Usize.add_spec (x := start) (y := 4#usize) (by scalar_tac))
    have marked : lex.is_surrogate unit = ok true := by
      rw [lexer_is_surrogate_spec, unitVal]
      simp [highRange]
    exact
      ⟨{ second := second
         unit := unit
         second_val := secondVal
         unit_val := unitVal
         step := by
           unfold lex.unicode_escape
           simp [quadEval, core.result.Result.Insts.CoreOpsTry.branch, addEval, marked] }⟩
/-! ### Single-character escapes and `lex.scalar_at` -/

private theorem ascii_step (input : Slice U8) (start : Usize) (scalar : U32) (spelling : Spelling)
    (inside : start.val < input.length) (ascii : scalar.val ≤ 127) :
    WP.spec (do
      let ending ← start + 1#usize
      ok (core.result.Result.Ok (ending, scalar, spelling))) (ScalarStepWithin input start) := by
  have bound : input.length ≤ Usize.max := input.length_ineq
  have width : lex.utf8_width scalar = ok 1#usize := lexer_utf8_width_ascii scalar ascii
  apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
  intro ending endingSpec
  rw [WP.spec_ok]
  have valid : InteroperableCode scalar := by
    refine ⟨Or.inl (by omega), by omega, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  exact
    ⟨{ within := by scalar_tac
       interoperable := valid
       width := 1#usize
       width_eq := width
       width_pos := by decide
       consumed := endingSpec.ge }⟩

theorem escape_at_progress (input : Slice U8) (start : Usize) :
    WP.spec (lex.escape_at input start) (ScalarStepWithin input start) := by
  unfold lex.escape_at
  by_cases inside : start.val < input.length
  · rw [lexerByteInBounds input start inside]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    split
    all_goals try solve
      | apply scalar_refused
      | exact ascii_step input start _ _ inside (by decide)
    have bound : input.length ≤ Usize.max := input.length_ineq
    apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
    intro head headSpec
    apply WP.spec_mono (unicode_escape_progress input head)
    exact fun _ => scalar_step_shift (by scalar_tac)
  · have outside : input.val.length ≤ start.val := Nat.le_of_not_gt inside
    rw [lexerByteOutOfBounds input start outside]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ScalarStepWithin]

/-- The translated short-escape lookup table as a pure relation. -/
def ShortEscapeByte (byte : U8) (code : U32) (spelling : Spelling) : Prop :=
  (byte = 34#u8 ∧ code = 34#u32 ∧ spelling = .Canonical) ∨
  (byte = 92#u8 ∧ code = 92#u32 ∧ spelling = .Canonical) ∨
  (byte = 47#u8 ∧ code = 47#u32 ∧ spelling = .Alternate) ∨
  (byte = 98#u8 ∧ code = 8#u32 ∧ spelling = .Canonical) ∨
  (byte = 116#u8 ∧ code = 9#u32 ∧ spelling = .Canonical) ∨
  (byte = 110#u8 ∧ code = 10#u32 ∧ spelling = .Canonical) ∨
  (byte = 102#u8 ∧ code = 12#u32 ∧ spelling = .Canonical) ∨
  (byte = 114#u8 ∧ code = 13#u32 ∧ spelling = .Canonical)

/-- Forward evaluation of `lex.escape_at` on any of the eight JSON short escapes. -/
theorem escape_at_short (input : Slice U8) (start ending : Usize) (byte : U8) (code : U32)
    (spelling : Spelling)
    (read : lex.byte input start = ok (.Ok byte))
    (advance : start + 1#usize = ok ending)
    (entry : ShortEscapeByte byte code spelling) :
    lex.escape_at input start = ok (.Ok (ending, code, spelling)) := by
  rcases entry with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [lex.escape_at, read, advance, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    split <;> first | contradiction | rfl

/-- Forward evaluation of `lex.escape_at` on `\u`, reducing to `lex.unicode_escape`. -/
theorem escape_at_unicode (input : Slice U8) (marker quad : Usize)
    (escaped : lex.byte input marker = ok (.Ok 117#u8))
    (afterMarker : marker + 1#usize = ok quad) :
    lex.escape_at input marker = lex.unicode_escape input quad := by
  simp only [lex.escape_at, escaped, afterMarker, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  split <;> first | contradiction | rfl

/-- Witness for a short escape decoded by `lex.escape_at`. -/
structure EscapeShortOk (input : Slice U8) (marker ending : Usize) (code : U32) (spelling : Spelling) where
  byte : U8
  read : lex.byte input marker = ok (.Ok byte)
  entry : ShortEscapeByte byte code spelling
  ending_val : ending.val = marker.val + 1

/-- Witness for a `\u` escape decoded by `lex.escape_at`. -/
structure EscapeUnicodeOk (input : Slice U8) (marker ending : Usize) (code : U32) (spelling : Spelling) where
  read_u : lex.byte input marker = ok (.Ok 117#u8)
  quad : Usize
  quad_val : quad.val = marker.val + 1
  decoded : UnicodeUnitOk input quad ending code spelling ∨
    Nonempty (UnicodeSurrogateOk input quad ending code spelling)

/-- Any successful `lex.escape_at` decode is either a short escape or a `\u` escape. -/
theorem escape_at_of_ok (input : Slice U8) (marker : Usize) :
    WP.spec (lex.escape_at input marker) (fun result =>
      match result with
      | .Err _ => True
      | .Ok (ending, code, spelling) =>
        Nonempty (EscapeShortOk input marker ending code spelling) ∨
        Nonempty (EscapeUnicodeOk input marker ending code spelling)) := by
  unfold lex.escape_at
  by_cases inside : marker.val < input.length
  · have read := lexerByteInBounds input marker inside
    have bound := input.length_ineq
    generalize input.val[marker.val] = byte at read
    rw [read]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    split
    all_goals try solve | simp
    all_goals try (
      apply WP.spec_bind (Usize.add_spec (x := marker) (y := 1#usize) (by scalar_tac))
      intro ending advanced
      rw [WP.spec_ok]
      exact Or.inl
        ⟨{ byte := _
           read := read
           entry := by simp [ShortEscapeByte]; rfl
           ending_val := advanced }⟩)
    apply WP.spec_bind (Usize.add_spec (x := marker) (y := 1#usize) (by scalar_tac))
    intro quad advanced
    apply WP.spec_mono (unicode_escape_of_ok input quad)
    intro result checked
    cases result with
    | Err _ => trivial
    | Ok triple =>
      obtain ⟨ending, code, spelling⟩ := triple
      exact Or.inr
        ⟨{ read_u := read
           quad := quad
           quad_val := advanced
           decoded := checked }⟩
  · rw [lexerByteOutOfBounds input marker (Nat.le_of_not_gt inside)]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A translated scalar read terminates, including both escape and UTF-8
paths. Any success advances in bounds by at least the decoded UTF-8 width. -/
theorem scalar_at_progress (input : Slice U8) (start : Usize) :
    WP.spec (lex.scalar_at input start) (ScalarStepWithin input start) := by
  unfold lex.scalar_at
  by_cases inside : start.val < input.length
  · rw [lexerByteInBounds input start inside]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    split
    · have bound : input.length ≤ Usize.max := input.length_ineq
      apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
      intro head headSpec
      apply WP.spec_mono (escape_at_progress input head)
      exact fun _ => scalar_step_shift (by scalar_tac)
    · apply scalar_refused
    · repeat' split
      all_goals try solve
        | apply scalar_refused
        | exact utf8_at_progress input start _ (Nat.le_of_lt inside)
      all_goals
        simp only [lift, bind_ok]
        apply ascii_step input start _ _ inside
        rw [core.convert.num.FromU32U8.from_val_eq]
        scalar_tac
  · have outside : input.val.length ≤ start.val := Nat.le_of_not_gt inside
    rw [lexerByteOutOfBounds input start outside]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ScalarStepWithin]

/-- On a backslash byte, `lex.scalar_at` dispatches directly to `lex.escape_at`. -/
theorem scalar_at_escape (input : Slice U8) (start marker : Usize)
    (slash : lex.byte input start = ok (.Ok 92#u8))
    (afterSlash : start + 1#usize = ok marker) :
    lex.scalar_at input start = lex.escape_at input marker := by
  simp only [lex.scalar_at, slash, afterSlash, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  split <;> first | contradiction | rfl

/-- On a plain printable ASCII byte, `lex.scalar_at` advances by one byte and
returns that byte widened to `U32` with canonical spelling. -/
theorem scalar_at_plain_ascii (input : Slice U8) (start next : Usize) (byte : U8)
    (read : lex.byte input start = ok (.Ok byte))
    (plain : PlainStringByte byte)
    (advance : start + 1#usize = ok next) :
    lex.scalar_at input start =
      ok (.Ok (next, core.convert.num.FromU32U8.from byte, .Canonical)) := by
  obtain ⟨lo, hi, quote, slash⟩ := plain
  rw [lex.scalar_at, read]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  split
  · contradiction
  · contradiction
  · have lower : 32#u8 ≤ byte := (UScalar.le_equiv _ _).mpr lo
    have upper : byte ≤ 127#u8 := (UScalar.le_equiv _ _).mpr hi
    have nonzero : ¬ byte ≤ 31#u8 := by
      rw [UScalar.le_equiv, show (31#u8).val = 31 by rfl]
      omega
    have zeroLower : 0#u8 ≤ byte := by scalar_tac
    simp [zeroLower, nonzero, lower, upper, advance, lift]

/-- On any non-ASCII leading byte, `lex.scalar_at` dispatches directly to `lex.utf8_at`. -/
theorem scalar_at_utf8_lead (input : Slice U8) (start : Usize) (byte : U8)
    (read : lex.byte input start = ok (.Ok byte)) (nonAscii : 127 < byte.val) :
    lex.scalar_at input start = lex.utf8_at input start byte := by
  rw [lex.scalar_at, read]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  split
  · exact False.elim ((by decide : ¬ 127 < (92#u8).val) nonAscii)
  · exact False.elim ((by decide : ¬ 127 < (34#u8).val) nonAscii)
  · have notControl : ¬ byte.val ≤ 31 := by omega
    have asciiLower : 32 ≤ byte.val := by omega
    have notAscii : ¬ byte.val ≤ 127 := by omega
    simp [UScalar.le_equiv, notControl, asciiLower, notAscii]

/-- Witness extracted from a successful non-escape ASCII `lex.scalar_at` decode. -/
structure AsciiScalarOk (start next : Usize) (lead : U8) (code : U32) (spelling : Spelling) : Prop where
  lower : 32 ≤ code.val
  not_quote : code.val ≠ 34
  not_slash : code.val ≠ 92
  canonical : spelling = .Canonical
  code_val : code.val = lead.val
  next_val : next.val = start.val + 1

/-- A successful `lex.scalar_at` on a non-escape ASCII byte yields `AsciiScalarOk`. -/
theorem scalar_at_ascii_of_ok (input : Slice U8) (start next : Usize) (lead : U8)
    (code : U32) (spelling : Spelling)
    (successful : lex.scalar_at input start = ok (.Ok (next, code, spelling)))
    (read : lex.byte input start = ok (.Ok lead))
    (within : start.val < input.length) (ascii : lead.val ≤ 127) (notEscape : lead ≠ 92#u8) :
    AsciiScalarOk start next lead code spelling := by
  have inputBound := input.length_ineq
  obtain ⟨afterByte, advanced, afterVal⟩ := Runtime.ok_value
    (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
  rw [lex.scalar_at, read] at successful
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at successful
  split at successful
  · exact (notEscape rfl).elim
  · cases ok_injective successful
  · have notQuote : lead ≠ 34#u8 := by
      intro same
      subst lead
      contradiction
    by_cases control : lead.val ≤ 31
    · simp [UScalar.le_equiv, control] at successful
    · have lower : 32 ≤ lead.val := by omega
      have computed : ok (core.result.Result.Ok (E := fictionet_proto_json.Error)
          (afterByte, core.convert.num.FromU32U8.from lead, Spelling.Canonical)) =
            ok (.Ok (next, code, spelling)) := by
        simpa [UScalar.le_equiv, control, lower, ascii, advanced, lift] using successful
      have decoded := core.result.Result.Ok.inj (ok_injective computed)
      have sameNext : afterByte = next := congrArg Prod.fst decoded
      have sameCode : core.convert.num.FromU32U8.from lead = code :=
        congrArg (fun x => x.2.1) decoded
      have sameSpelling : Spelling.Canonical = spelling := congrArg (fun x => x.2.2) decoded
      have codeVal : code.val = lead.val := by
        rw [← sameCode, core.convert.num.FromU32U8.from_val_eq]
      exact
        { lower := codeVal.symm ▸ lower
          not_quote := fun equal => notQuote (UScalar.eq_of_val_eq (codeVal.symm.trans equal))
          not_slash := fun equal => notEscape (UScalar.eq_of_val_eq (codeVal.symm.trans equal))
          canonical := sameSpelling.symm
          code_val := codeVal
          next_val := sameNext ▸ afterVal }

end JsonProtoSpec
