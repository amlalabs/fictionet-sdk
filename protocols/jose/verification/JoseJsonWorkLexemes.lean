module

public import JsonProtoSpec.ParserWork
public import JsonProtoSpec.MantissaScan

@[expose] public section

namespace JoseCodec.JsonChains

open Aeneas Aeneas.Std Result fictionet_proto_json
open JsonProtoSpec JsonProtoSpec.Runtime

/-- One entry to the translated literal loop per checked byte, with a
final entry for a mismatch or for reaching the literal's end. -/
inductive LiteralRounds (input text : Slice U8) (start : Usize) :
    Usize → core.result.Result Usize fictionet_proto_json.Error → Nat → Prop where
  | done (last : offset = Slice.len text) (ending : start + Slice.len text = ok endPos) :
      LiteralRounds input text start offset (.Ok endPos) 1
  | mismatch (more : offset ≠ Slice.len text) (advance : start + offset = ok position)
      (actual : Slice.index_usize input position = ok found)
      (expected : Slice.index_usize text offset = ok wanted) (different : found ≠ wanted) :
      LiteralRounds input text start offset (.Err .Syntax) 1
  | matched (more : offset ≠ Slice.len text) (advance : start + offset = ok position)
      (actual : Slice.index_usize input position = ok byte)
      (expected : Slice.index_usize text offset = ok byte) (increment : offset + 1#usize = ok next)
      (rest : LiteralRounds input text start next outcome count) :
      LiteralRounds input text start offset outcome (count + 1)

theorem literal_rounds (input text : Slice U8) (start offset : Usize)
    (room : start.val + text.length ≤ input.length) (within : offset.val ≤ text.length) :
    WP.spec (parse.literal_loop input start text offset) (fun outcome =>
      ∃ count, LiteralRounds input text start offset outcome count ∧
        count ≤ text.length - offset.val + 1) := by
  induction rank : text.length - offset.val using Nat.strong_induction_on generalizing offset with
  | h remaining ih =>
    rw [parse.literal_loop]
    have inputBound := input.length_ineq
    by_cases atEnd : offset = Slice.len text
    · simp only [atEnd, ↓reduceIte]
      obtain ⟨ending, added, _⟩ := ok_value (Usize.add_spec
        (x := start) (y := Slice.len text) (by scalar_tac))
      rw [added]
      simp only [bind_ok, WP.spec_ok]
      exact ⟨1, .done rfl added, by omega⟩
    · simp only [atEnd, ↓reduceIte]
      have offsetStrict : offset.val < text.length := by
        have different : offset.val ≠ text.length := fun same => atEnd (UScalar.eq_of_val_eq (by simpa using same))
        omega
      obtain ⟨position, advanced, advance⟩ := ok_value (Usize.add_spec
        (x := start) (y := offset) (by scalar_tac))
      obtain ⟨found, actual, _⟩ := ok_value (Slice.index_usize_spec input position (by scalar_tac))
      obtain ⟨wanted, expected, _⟩ := ok_value (Slice.index_usize_spec text offset offsetStrict)
      simp only [advanced, actual, expected, bind_ok]
      by_cases same : found = wanted
      · have equal : (found != wanted) = false := by simp [same]
        have textBound := text.length_ineq
        obtain ⟨next, added, nextVal⟩ := ok_value (Usize.add_spec
          (x := offset) (y := 1#usize) (by scalar_tac))
        simp only [equal, Bool.false_eq_true, ↓reduceIte, added, bind_ok]
        have nextValue : next.val = offset.val + 1 := nextVal
        have nextWithin : next.val ≤ text.length := by omega
        have smaller : text.length - next.val < remaining := by omega
        apply WP.spec_mono (ih _ smaller next nextWithin rfl)
        rintro outcome ⟨count, rest, bound⟩
        exact ⟨count + 1, .matched atEnd advanced actual (same.symm ▸ expected) added rest, by omega⟩
      · have unequal : (found != wanted) = true := by simp [same]
        simp only [unequal, ↓reduceIte, WP.spec_ok]
        exact ⟨1, .mismatch atEnd advanced actual expected same, by omega⟩

/-- The literal reader checks source capacity before entering its loop. -/
inductive LiteralReadRounds (input text : Slice U8) (start : Usize) :
    core.result.Result Usize fictionet_proto_json.Error → Nat → Prop where
  | tooShort (room : input.length - start.val < text.length) :
      LiteralReadRounds input text start (.Err .Syntax) 0
  | checked (room : text.length ≤ input.length - start.val)
      (trace : LiteralRounds input text start 0#usize outcome count) :
      LiteralReadRounds input text start outcome count

theorem literal_read_rounds (input text : Slice U8) (start : Usize) (inside : start.val ≤ input.length) :
    WP.spec (parse.literal input start text) (fun outcome =>
      ∃ count, LiteralReadRounds input text start outcome count ∧ count ≤ text.length + 1) := by
  unfold parse.literal
  apply WP.spec_bind (Usize.sub_spec (x := Slice.len input) (y := start) (by scalar_tac))
  intro available offset
  have lengthAfterStart : available.val = input.length - start.val := offset.1
  simp only [UScalar.lt_equiv, Slice.len_val]
  split
  · rename_i short
    rw [WP.spec_ok]
    exact ⟨0, .tooShort (by omega), Nat.zero_le _⟩
  · rename_i enough
    apply WP.spec_mono (literal_rounds input text start 0#usize (by omega) (by scalar_tac))
    rintro outcome ⟨count, trace, bounded⟩
    exact ⟨count, .checked (by omega) trace, by simpa using bounded⟩

/-- Every nested string scan retains the branch taken at each entry of the
scalar reference loop, including the first byte, scalar or length refusal.
The translated scanner returns the reference result (`scan_string_loop_eq_reference`).
Its vector prefix skips plain bytes, and each skipped byte counts as the
reference entry that would have read it, so the count stays per byte. -/
inductive StringRounds (input : Slice U8) (limit : Usize) :
    Usize → Usize → Spelling → core.result.Result (Usize × Spelling) fictionet_proto_json.Error →
    Nat → Prop where
  | byteError (read : lex.byte input position = ok (.Err error)) :
      StringRounds input limit position decoded prior (.Err error) 1
  | close (read : lex.byte input position = ok (.Ok 34#u8))
      (increment : position + 1#usize = ok ending) :
      StringRounds input limit position decoded prior (.Ok (ending, prior)) 1
  | scalarError (read : lex.byte input position = ok (.Ok byte)) (unquoted : byte ≠ 34#u8)
      (scalar : lex.scalar_at input position = ok (.Err error)) :
      StringRounds input limit position decoded prior (.Err error) 1
  | sizeError (read : lex.byte input position = ok (.Ok byte)) (unquoted : byte ≠ 34#u8)
      (scalar : lex.scalar_at input position = ok (.Ok (next, value, spelling)))
      (width : lex.utf8_width value = ok size) (add : decoded + size = ok sum) (exceeds : sum > limit) :
      StringRounds input limit position decoded prior (.Err .StringLimit) 1
  | scalar (read : lex.byte input position = ok (.Ok byte)) (unquoted : byte ≠ 34#u8)
      (scalar : lex.scalar_at input position = ok (.Ok (next, value, spelling)))
      (width : lex.utf8_width value = ok size) (add : decoded + size = ok sum) (fits : sum ≤ limit)
      (rest : StringRounds input limit next sum (combineSpelling prior spelling) outcome count) :
      StringRounds input limit position decoded prior outcome (count + 1)

theorem string_rounds (input : Slice U8) (limit position decoded : Usize) (prior : Spelling)
    (decodedFits : decoded.val ≤ limit.val) (decodedConsumed : decoded.val ≤ position.val) :
    WP.spec (lex.scan_string_loop input limit position decoded prior) (fun outcome =>
      ∃ count, StringRounds input limit position decoded prior outcome count ∧
        count ≤ input.length - position.val + 1) := by
  rw [scan_string_loop_eq_reference]
  induction rank : input.length - position.val using Nat.strong_induction_on generalizing position decoded prior with
  | h remaining ih =>
    rw [lex.scan_string_reference_body_loop]
    by_cases inside : position.val < input.length
    · have read := lexerByteInBounds input position inside
      have inputBound : input.length ≤ Usize.max := input.length_ineq
      by_cases quote : input.val[position.val] = 34#u8
      · obtain ⟨next, added, _⟩ := ok_value (Usize.add_spec
          (x := position) (y := 1#usize) (by scalar_tac))
        simp only [read, quote, added, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          ↓reduceIte, WP.spec_ok]
        exact ⟨1, .close (quote ▸ read) added, by omega⟩
      · obtain ⟨outcome, scalarRead, checked⟩ := ok_value (scalar_at_progress input position)
        simp only [read, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, quote, ↓reduceIte, scalarRead]
        cases outcome with
        | Err error =>
          simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          change WP.spec (Std.bind (ok error) (fun value => ok (core.result.Result.Err (T := Usize × Spelling) value))) _
          rw [bind_ok, WP.spec_ok]
          exact ⟨1, .scalarError read quote scalarRead, by omega⟩
        | Ok item =>
          obtain ⟨next, value, spelling⟩ := item
          obtain ⟨nextWithin, _, width, widthEval, _, consumed⟩ := checked
          obtain ⟨sum, added, sumVal⟩ := ok_value (Usize.add_spec
            (x := decoded) (y := width) (by omega))
          simp only [bind_ok]
          dsimp only [uncurry]
          rw [widthEval, bind_ok, added, bind_ok]
          by_cases fits : sum ≤ limit
          · simp only [not_lt_of_ge fits, ↓reduceIte]
            have smaller : input.length - next.val < remaining := by omega
            have sumFits : sum.val ≤ limit.val := (UScalar.le_equiv _ _).mp fits
            have sumConsumed : sum.val ≤ next.val := by omega
            have recur := ih _ smaller next sum (combineSpelling prior spelling) sumFits sumConsumed rfl
            have joined : ∀ (p : core.result.Result (Usize × Spelling) fictionet_proto_json.Error → Prop),
                WP.spec (lex.scan_string_reference_body_loop input next limit sum (combineSpelling prior spelling)) p →
                WP.spec (Std.bind (match spelling with
                  | .Canonical => ok false
                  | .Alternate => ok true) (fun alternate =>
                    if alternate then lex.scan_string_reference_body_loop input next limit sum .Alternate
                    else lex.scan_string_reference_body_loop input next limit sum prior)) p := by
              intro p h
              cases spelling <;> simpa [combineSpelling] using h
            apply joined
            apply WP.spec_mono recur
            rintro result ⟨count, rest, bound⟩
            exact ⟨count + 1, .scalar read quote scalarRead widthEval added fits rest, by omega⟩
          · have exceeds := lt_of_not_ge fits
            simp only [exceeds, ↓reduceIte, WP.spec_ok]
            exact ⟨1, .sizeError read quote scalarRead widthEval added exceeds, by omega⟩
    · have read := lexerByteOutOfBounds input position (Nat.le_of_not_gt inside)
      simp only [read, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
      change WP.spec (Std.bind (ok Error.Syntax) (fun value => ok (core.result.Result.Err (T := Usize × Spelling) value))) _
      rw [bind_ok, WP.spec_ok]
      exact ⟨1, .byteError read, by omega⟩

theorem StringRounds.success_bound {input : Slice U8} {limit position decoded : Usize}
    {prior actual : Spelling} {ending : Usize}
    (trace : StringRounds input limit position decoded prior (.Ok (ending, actual)) count) :
    position.val + count ≤ ending.val := by
  generalize output : core.result.Result.Ok (E := fictionet_proto_json.Error) (ending, actual) = result at trace
  induction trace with
  | @close current endingAt used before read increment =>
    cases output
    have within : current.val < input.length := by
      by_contra! outside
      have refused := lexerByteOutOfBounds input current outside
      rw [read] at refused
      cases ok_injective refused
    have ⟨_, advanced, value⟩ := ok_value (Usize.add_spec (x := current) (y := 1#usize) (by
      have bound := input.length_ineq
      scalar_tac))
    have same := ok_injective (increment.symm.trans advanced)
    subst_vars
    exact Nat.le_of_eq value.symm
  | @scalar current _ _ _ _ _ _ _ _ _ _ _ _ read _ _ _ _ ih =>
    have checked := scalar_at_progress input current
    rw [read, WP.spec_ok] at checked
    obtain ⟨_, _, _, _, positive, consumed⟩ := checked
    specialize ih output
    omega
  | byteError | scalarError | sizeError => cases output

/-- A quoted string calls the scan loop once. An invalid opening byte costs
no scan entries, and a successful outcome bounds the count by its span. -/
inductive QuotedRounds (input : Slice U8) (position limit : Usize) :
    core.result.Result (Usize × Spelling) fictionet_proto_json.Error → Nat → Prop where
  | byteError (read : lex.byte input position = ok (.Err error)) : QuotedRounds input position limit (.Err error) 0
  | unquoted (read : lex.byte input position = ok (.Ok byte)) (different : byte ≠ 34#u8) :
      QuotedRounds input position limit (.Err .Syntax) 0
  | quoted (read : lex.byte input position = ok (.Ok 34#u8)) (advance : position + 1#usize = ok first)
      (trace : StringRounds input limit first 0#usize .Canonical outcome count) :
      QuotedRounds input position limit outcome count

theorem quoted_rounds (input : Slice U8) (position limit : Usize) :
    WP.spec (lex.scan_string input position limit) (fun outcome =>
      ∃ count, QuotedRounds input position limit outcome count ∧
        count ≤ input.length - position.val + 1 ∧
        ∀ ending actual, outcome = .Ok (ending, actual) → position.val + count ≤ ending.val) := by
  unfold lex.scan_string
  by_cases inside : position.val < input.length
  · have read := lexerByteInBounds input position inside
    simp only [read, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    by_cases quote : input.val[position.val] = 34#u8
    · have bound := input.length_ineq
      obtain ⟨first, advanced, value⟩ := ok_value (Usize.add_spec
        (x := position) (y := 1#usize) (by scalar_tac))
      simp only [quote, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, advanced, bind_ok]
      have advance : first.val = position.val + 1 := value
      apply WP.spec_mono (string_rounds input limit first 0#usize .Canonical (by scalar_tac) (by scalar_tac))
      rintro outcome ⟨count, trace, bound⟩
      refine ⟨count, .quoted (quote ▸ read) advanced trace, by omega, ?_⟩
      rintro ending actual rfl
      have consumed := trace.success_bound
      omega
    · have notQuote : (input.val[position.val] != 34#u8) = true := bne_iff_ne.mpr quote
      simp only [notQuote, ↓reduceIte, WP.spec_ok]
      exact ⟨0, .unquoted read quote, by omega, by simp⟩
  · have read := lexerByteOutOfBounds input position (Nat.le_of_not_gt inside)
    simp only [read, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    change WP.spec (Std.bind (ok Error.Syntax) (fun value => ok (core.result.Result.Err (T := Usize × Spelling) value))) _
    rw [bind_ok, WP.spec_ok]
    exact ⟨0, .byteError read, by omega, by simp⟩

/-- The mantissa and exponent loops share a continuation condition. Each
entry checks the slice and decimal predicate before advancing one byte. -/
inductive DecimalRounds (input : Slice U8) : Nat → Nat → Nat → Prop where
  | endOfInput (outside : input.length ≤ position) : DecimalRounds input position position 1
  | nondigit (read : input.val[position]? = some octet) (decimal : decimalOctet octet = false) :
      DecimalRounds input position position 1
  | digit (read : input.val[position]? = some octet) (decimal : decimalOctet octet = true)
      (rest : DecimalRounds input (position + 1) ending count) :
      DecimalRounds input position ending (count + 1)

private theorem decimal_rounds (input : Slice U8) (position : Nat) :
    DecimalRounds input position (position + (exponentDigits input position).length)
      ((exponentDigits input position).length + 1) := by
  induction rank : input.length - position using Nat.strong_induction_on generalizing position with
  | h remaining ih =>
    by_cases inside : position < input.length
    · let octet := input.val[position]
      have read : input.val[position]? = some octet := List.getElem?_eq_getElem inside
      have suffix : input.val.drop position = octet :: input.val.drop (position + 1) :=
        List.drop_eq_getElem_cons inside
      by_cases decimal : decimalOctet octet = true
      · have run : exponentDigits input position = octet :: exponentDigits input (position + 1) := by
          simp only [exponentDigits, suffix, List.takeWhile_cons, decimal, ↓reduceIte]
        rw [run]
        have next := DecimalRounds.digit read decimal (ih _ (by omega) (position + 1) rfl)
        simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using next
      · have invalid : decimalOctet octet = false := Bool.eq_false_iff.mpr decimal
        have run : exponentDigits input position = [] := by simp [exponentDigits, suffix, invalid]
        simpa [run] using DecimalRounds.nondigit read invalid
    · have outside : input.length ≤ position := Nat.le_of_not_gt inside
      have run : exponentDigits input position = [] := by
        simp [exponentDigits, List.drop_eq_nil_of_le outside]
      simpa [run] using DecimalRounds.endOfInput (input := input) outside

theorem DecimalRounds.bound {input : Slice U8} (trace : DecimalRounds input position ending count) :
    count ≤ input.length - position + 1 := by
  induction trace with
  | endOfInput => omega
  | nondigit => omega
  | @digit position octet ending count read _ _ ih =>
    have inside : position < input.length := by
      by_contra! outside
      have empty : input.val[position]? = none := List.getElem?_eq_none (by exact outside)
      simp [empty] at read
    omega

/-- The translated mantissa loop and its counted run reach the same source
end position, including the entry that stops at a non-digit or slice end. -/
theorem mantissa_rounds (state : lex.Mantissa) (input : Slice U8) (inside : state.end.val ≤ input.length) :
    WP.spec (lex.Mantissa.scan_digits state input) (fun result =>
      ∃ count, DecimalRounds input state.end.val result.end.val count ∧
        count ≤ input.length - state.end.val + 1) := by
  apply WP.spec_mono (scan_digits_spec state input inside)
  intro result exactEnd
  have trace := decimal_rounds input state.end.val
  exact ⟨_, exactEnd.1.symm ▸ trace, trace.bound⟩

/-- Capping the accumulator has no effect on the exponent loop's run
length. Its returned position represents the same counted decimal trace. -/
theorem exponent_rounds (input : Slice U8) (start : Usize) (cap value : I128)
    (inside : start.val ≤ input.length)
    (capBound : cap.val ≤ (2 : Int) ^ 64 + 400) (capNonnegative : 0 ≤ cap.val)
    (valueNonnegative : 0 ≤ value.val) (valueBound : value.val ≤ 10 * cap.val + 9) :
    WP.spec (lex.exponent_digits_loop input start cap value) (fun result =>
      ∃ count, DecimalRounds input start.val result.1.val count ∧ count ≤ input.length - start.val + 1) := by
  apply WP.spec_mono (exponent_digits_loop_spec input start cap value inside capBound capNonnegative
    valueNonnegative valueBound)
  intro result exactEnd
  have trace := decimal_rounds input start.val
  exact ⟨_, exactEnd.1.symm ▸ trace, trace.bound⟩

end JoseCodec.JsonChains
