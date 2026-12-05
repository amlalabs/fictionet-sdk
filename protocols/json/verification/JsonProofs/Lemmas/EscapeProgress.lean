module

public import JsonProofs.Lemmas.LexerByte
public import JsonProofs.Lemmas.Utf8Progress
public import FictionetProtoJson.Groups.lex_hex_quad_loop

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private def HexResult (result : core.result.Result U32 fictionet_proto_json.Error) : Prop :=
  match result with
  | .Ok code => code.val < 65536
  | .Err _ => True

private theorem hex_quad_loop_spec (input : Slice U8) (start cursor : Usize) (scalar : U32)
    (room : start.val + 4 ≤ input.length) (afterStart : start.val ≤ cursor.val)
    (beforeEnd : cursor.val ≤ start.val + 4) (accumulated : scalar.val < 16 ^ (cursor.val - start.val)) :
    WP.spec (lex.hex_quad_loop input start scalar cursor) HexResult := by
  induction rank : start.val + 4 - cursor.val using Nat.strong_induction_on generalizing cursor scalar with
  | h remaining ih =>
    rw [lex.hex_quad_loop]
    have bound : input.length ≤ Usize.max := input.length_ineq
    apply WP.spec_bind (Usize.add_spec (x := start) (y := 4#usize) (by scalar_tac))
    intro ending endingSpec
    have endingVal : ending.val = start.val + 4 := endingSpec
    split
    · rename_i same
      have steps : cursor.val - start.val = 4 := by rw [same]; omega
      simpa [HexResult, steps] using accumulated
    · rename_i different
      have valDifferent : cursor.val ≠ ending.val := fun same => different (UScalar.eq_of_val_eq same)
      have inside : cursor.val < input.length := by omega
      have digits : cursor.val - start.val ≤ 3 := by omega
      have powerBound : 16 ^ (cursor.val - start.val) ≤ 4096 :=
        Nat.pow_le_pow_right (by decide) digits
      apply WP.spec_bind (Slice.index_usize_spec input cursor inside)
      intro byte _
      simp only [UScalar.le_equiv]
      repeat' split
      all_goals try solve | exact (WP.spec_ok _).mpr True.intro
      all_goals
        first
        | apply WP.spec_bind (U8.sub_spec (x := byte) (y := 48#u8) (by scalar_tac))
          intro digit digitSpec
          have digitBound : digit.val < 16 := by scalar_tac
        | first
          | apply WP.spec_bind (U8.sub_spec (x := byte) (y := 65#u8) (by scalar_tac))
          | apply WP.spec_bind (U8.sub_spec (x := byte) (y := 97#u8) (by scalar_tac))
          intro letter letterSpec
          apply WP.spec_bind (U8.add_spec (x := letter) (y := 10#u8) (by scalar_tac))
          intro digit digitSpec
          have digitBound : digit.val < 16 := by scalar_tac
      all_goals
        apply WP.spec_bind (U32.mul_spec (x := scalar) (y := 16#u32) (by scalar_tac))
        intro shifted shiftedSpec
        simp only [lift, bind_ok]
        have converted := core.convert.num.FromU32U8.from_val_eq digit
        have shiftedVal : shifted.val = scalar.val * 16 := shiftedSpec
        apply WP.spec_bind (U32.add_spec (x := shifted) (y := core.convert.num.FromU32U8.from digit)
          (by scalar_tac))
        intro updated updatedSpec
        apply WP.spec_bind (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
        intro next nextSpec
        have nextVal : next.val = cursor.val + 1 := nextSpec
        have nextDigits : next.val - start.val = cursor.val - start.val + 1 := by omega
        have updatedVal : updated.val = shifted.val + digit.val := updatedSpec.trans (by rw [converted])
        apply ih _ (by omega) next updated (by omega) (by omega) _ rfl
        rw [nextDigits, Nat.pow_succ]
        omega

private theorem hex_quad_spec (input : Slice U8) (start : Usize) :
    WP.spec (lex.hex_quad input start) (fun result =>
      match result with
      | .Ok code => start.val + 4 ≤ input.length ∧ code.val < 65536
      | .Err _ => True) := by
  unfold lex.hex_quad
  dsimp only
  split
  · simp
  · rename_i inBounds
    apply WP.spec_bind (Usize.sub_spec (x := Slice.len input) (y := start) (by scalar_tac))
    intro available availableSpec
    have availableVal : available.val = input.length - start.val := availableSpec.1
    split
    · simp
    · rename_i enough
      have room : start.val + 4 ≤ input.length := by scalar_tac
      apply WP.spec_mono (hex_quad_loop_spec input start start 0#u32 room (by omega) (by omega) (by simp))
      intro result verified
      cases result with
      | Ok _ => exact ⟨room, verified⟩
      | Err _ => trivial

private theorem scalar_step_shift {input : Slice U8} {start later : Usize}
    (ordered : start.val ≤ later.val) {result} (progress : ScalarStepWithin input later result) :
    ScalarStepWithin input start result := by
  cases result with
  | Err _ => trivial
  | Ok pair =>
    obtain ⟨next, scalar, spelling⟩ := pair
    obtain ⟨within, valid, width, measured, positive, consumed⟩ := progress
    exact ⟨within, valid, width, measured, positive, by omega⟩

private theorem scalar_step_room (input : Slice U8) (start ending : Usize) (scalar : U32)
    (spelling : Spelling) (valid : InteroperableCode scalar)
    (within : ending.val ≤ input.length) (room : start.val + 4 ≤ ending.val) :
    ScalarStepWithin input start (.Ok (ending, scalar, spelling)) := by
  have measured := lexer_width_positive scalar
  cases eval : lex.utf8_width scalar with
  | ret width =>
    rw [eval, WP.spec_ok] at measured
    exact ⟨within, valid, width, eval, measured.1, by omega⟩
  | vis _ _ => simp [eval] at measured
  | div => simp [eval] at measured

private theorem scalar_refused (input : Slice U8) (start : Usize) (error : fictionet_proto_json.Error) :
    WP.spec (ok (.Err error)) (ScalarStepWithin input start) := (WP.spec_ok _).mpr True.intro

private theorem surrogate_pair_progress (input : Slice U8) (start : Usize) (high : U32)
    (highLower : 55296 ≤ high.val) :
    WP.spec (lex.surrogate_pair input start high) (ScalarStepWithin input start) := by
  unfold lex.surrogate_pair
  split
  · apply scalar_refused
  · rename_i highUpper
    dsimp only
    split
    · apply scalar_refused
    · rename_i inBounds
      have inside : start.val < input.length := by scalar_tac
      have bound : input.length ≤ Usize.max := input.length_ineq
      apply WP.spec_bind (Slice.index_usize_spec input start inside)
      intro first _
      split
      · apply scalar_refused
      · apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
        intro second secondSpec
        have secondVal : second.val = start.val + 1 := secondSpec
        by_cases secondInside : second.val < input.length
        · rw [lexerByteInBounds input second secondInside]
          simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
          split
          · apply scalar_refused
          · apply WP.spec_bind (Usize.add_spec (x := start) (y := 2#usize) (by scalar_tac))
            intro quad quadSpec
            have quadVal : quad.val = start.val + 2 := quadSpec
            apply WP.spec_bind (hex_quad_spec input quad)
            intro lowResult checked
            cases lowResult with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ScalarStepWithin]
            | Ok low =>
              have room : quad.val + 4 ≤ input.length := checked.1
              simp only [bind_ok, Bool.or_eq_true,
                decide_eq_true_eq, UScalar.lt_equiv]
              split
              · apply scalar_refused
              · rename_i lowRange
                apply WP.spec_bind (U32.sub_spec (x := high) (y := 55296#u32) (by scalar_tac))
                intro highOffset highSpec
                apply WP.spec_bind (U32.mul_spec (x := highOffset) (y := 1024#u32) (by scalar_tac))
                intro shifted shiftedSpec
                apply WP.spec_bind (U32.add_spec (x := 65536#u32) (y := shifted) (by scalar_tac))
                intro plane planeSpec
                apply WP.spec_bind (U32.sub_spec (x := low) (y := 56320#u32) (by scalar_tac))
                intro lowOffset lowSpec
                apply WP.spec_bind (U32.add_spec (x := plane) (y := lowOffset) (by scalar_tac))
                intro scalar _
                apply WP.spec_bind (lexer_validate_scalar_spec scalar)
                intro valid code
                cases valid with
                | Err _ =>
                  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ScalarStepWithin]
                | Ok _ =>
                  simp only [bind_ok]
                  apply WP.spec_bind (Usize.add_spec (x := start) (y := 6#usize) (by scalar_tac))
                  intro ending endingSpec
                  have endVal : ending.val = start.val + 6 := endingSpec
                  rw [WP.spec_ok]
                  exact scalar_step_room input start ending scalar .Alternate code (by omega) (by omega)
        · have outside : input.val.length ≤ second.val := Nat.le_of_not_gt secondInside
          rw [lexerByteOutOfBounds input second outside]
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ScalarStepWithin]

private theorem unicode_spelling_returns (scalar : U32) (last : U8) :
    WP.spec (lex.unicode_escape_spelling scalar last) (fun _ => True) := by
  unfold lex.unicode_escape_spelling
  repeat' split
  all_goals simp

private theorem unicode_escape_progress (input : Slice U8) (start : Usize) :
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
    simp only [lex.is_surrogate, bind_ok, Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv]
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

private theorem ascii_step (input : Slice U8) (start : Usize) (scalar : U32) (spelling : Spelling)
    (inside : start.val < input.length) (ascii : scalar.val ≤ 127) :
    WP.spec (do
      let ending ← start + 1#usize
      ok (core.result.Result.Ok (ending, scalar, spelling))) (ScalarStepWithin input start) := by
  have bound : input.length ≤ Usize.max := input.length_ineq
  have width : lex.utf8_width scalar = ok 1#usize := by
    simp [lex.utf8_width, UScalar.le_equiv, ascii]
  apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
  intro ending endingSpec
  rw [WP.spec_ok]
  have valid : InteroperableCode scalar := by
    refine ⟨Or.inl (by omega), by omega, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨by scalar_tac, valid, 1#usize, width, by decide, endingSpec.ge⟩

private theorem escape_at_progress (input : Slice U8) (start : Usize) :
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

end JsonProtoSpec
