module

public import JsonProofs.Lemmas.LexerRefinement

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

theorem lexer_width_positive (scalar : U32) :
    WP.spec (lex.utf8_width scalar) (fun width => 0 < width.val ∧ width.val ≤ 4) := by
  simp only [lex.utf8_width]
  repeat' split
  all_goals rw [WP.spec_ok]; decide

private theorem lexer_validate_scalar_returns (scalar : U32) :
    WP.spec (lex.validate_scalar scalar) (fun _ => True) := by
  simp [lex.validate_scalar, lex.is_surrogate, lift]
  repeat' split
  all_goals simp

/-- Interoperable Unicode code points exclude surrogate code units and
Unicode noncharacters. -/
def InteroperableCode (scalar : U32) : Prop :=
  Char.isValidCharNat scalar.val ∧
    ¬ (0xfdd0 ≤ scalar.val ∧ scalar.val ≤ 0xfdef) ∧ scalar.val % 0x10000 < 0xfffe

theorem lexer_validate_scalar_spec (scalar : U32) :
    WP.spec (lex.validate_scalar scalar) (fun result =>
      match result with
      | .Ok _ => InteroperableCode scalar
      | .Err _ => True) := by
  have total := lexer_validate_scalar_returns scalar
  cases outcome : lex.validate_scalar scalar with
  | div => simp [outcome] at total
  | vis _ _ => simp [outcome] at total
  | ret result =>
    rw [WP.spec_ok]
    cases result with
    | Err _ => trivial
    | Ok checked =>
      cases checked
      obtain ⟨range, surrogate, noncharacter, planeEnd⟩ := (lexerScalarAccepted scalar).mp outcome
      exact ⟨by simp only [Char.isValidCharNat]; omega, noncharacter, planeEnd⟩

private def Utf8Result (ending width : Usize)
    (result : core.result.Result (Usize × U32 × Spelling) fictionet_proto_json.Error) : Prop :=
  match result with
  | .Err _ => True
  | .Ok (next, scalar, spelling) =>
    next = ending ∧ lex.utf8_width scalar = ok width ∧ 0 < width.val ∧
      spelling = .Canonical ∧ InteroperableCode scalar

private theorem finish_utf8_spec (ending width : Usize) (scalar : U32) :
    WP.spec (lex.finish_utf8 ending scalar width) (Utf8Result ending width) := by
  unfold lex.finish_utf8
  have measured := lexer_width_positive scalar
  cases eval : lex.utf8_width scalar with
  | ret size =>
    rw [bind_ok]
    split
    · simp [Utf8Result]
    · rename_i equal
      have sizeEqual : size = width := UScalar.eq_of_val_eq (by simpa using equal)
      subst size
      rw [eval, WP.spec_ok] at measured
      apply WP.spec_bind (lexer_validate_scalar_spec scalar)
      intro result checked
      cases result with
      | Ok _ =>
        simpa [Utf8Result, eval, measured.1, core.result.Result.Insts.CoreOpsTry.branch] using checked
      | Err _ =>
        simp [Utf8Result, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | vis _ _ => simp [eval] at measured
  | div => simp [eval] at measured

private theorem utf8_continuations_spec (input : Slice U8) (cursor ending width : Usize)
    (scalar : U32) (inBounds : ending.val ≤ input.length) (ordered : cursor.val ≤ ending.val) :
    WP.spec (lex.utf8_continuations_loop input cursor ending scalar width) (Utf8Result ending width) := by
  induction rank : ending.val - cursor.val using Nat.strong_induction_on generalizing cursor scalar with
  | h remaining ih =>
    rw [lex.utf8_continuations_loop]
    split
    · rename_i equal
      rw [equal]
      exact finish_utf8_spec ending width scalar
    · rename_i unequal
      have different : cursor.val ≠ ending.val := fun h => unequal (UScalar.eq_of_val_eq h)
      have cursorInside : cursor.val < input.length := by omega
      have bound := input.length_ineq
      apply WP.spec_bind (Slice.index_usize_spec input cursor cursorInside)
      intro next _
      simp only [lift, bind_ok]
      split
      · simp [Utf8Result]
      · apply WP.spec_bind (U32.ShiftLeft_IScalar_spec scalar 6#i32 (by decide) (by decide))
        intro shifted _
        apply WP.spec_bind (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
        intro advanced hAdvanced
        have advancedVal : advanced.val = cursor.val + 1 := hAdvanced
        exact ih _ (by omega) advanced _ (by omega) rfl

/-- Each decoded scalar fits the remaining source, and contributes no more
UTF-8 bytes than its source spelling occupied. -/
def ScalarStepWithin (input : Slice U8) (start : Usize)
    (result : core.result.Result (Usize × U32 × Spelling) fictionet_proto_json.Error) : Prop :=
  match result with
  | .Err _ => True
  | .Ok (next, scalar, _) =>
    next.val ≤ input.length ∧ InteroperableCode scalar ∧
      ∃ width, lex.utf8_width scalar = ok width ∧ 0 < width.val ∧ start.val + width.val ≤ next.val

private theorem utf8_width_branch_spec (input : Slice U8) (start width : Usize) (head : U8)
    (enough : start.val + width.val ≤ input.length) (lower : 1 ≤ width.val) (upper : width.val ≤ 4) :
    WP.spec (do
      let mask ← 127#u8 >>> width
      let cursor ← start + 1#usize
      let ending ← start + width
      lex.utf8_continuations input cursor ending (core.convert.num.FromU32U8.from (head &&& mask)) width)
      (ScalarStepWithin input start) := by
  apply WP.spec_bind (U8.ShiftRight_spec 127#u8 width (by scalar_tac))
  intro mask _
  have bound : input.length ≤ Usize.max := input.length_ineq
  apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
  intro cursor cursorVal
  apply WP.spec_bind (Usize.add_spec (x := start) (y := width) (by omega))
  intro ending endingVal
  have cursorIndex : cursor.val = start.val + 1 := cursorVal
  apply WP.spec_mono (utf8_continuations_spec input cursor ending width _ (by omega) (by omega))
  intro result fits
  cases result with
  | Err _ => trivial
  | Ok value =>
    obtain ⟨next, scalar, spelling⟩ := value
    obtain ⟨rfl, measured, positive, _, interoperable⟩ := fits
    exact ⟨by omega, interoperable, width, measured, positive, by omega⟩

/-- The translated UTF-8 path is total at an in-bounds start. If a scalar
is accepted, its decoded byte width equals the source width checked by Rust. -/
theorem utf8_at_progress (input : Slice U8) (start : Usize) (head : U8)
    (inBounds : start.val ≤ input.length) :
    WP.spec (lex.utf8_at input start head) (ScalarStepWithin input start) := by
  unfold lex.utf8_at
  repeat' split
  all_goals try solve | exact (WP.spec_ok _).mpr True.intro
  all_goals
    apply WP.spec_bind (Usize.sub_spec (x := Slice.len input) (y := start) (by scalar_tac))
    intro available sub
    have availableVal : available.val = input.length - start.val := sub.1
    split
    · simp [ScalarStepWithin]
    · rename_i enough
      simp only [lift, bind_ok]
      apply utf8_width_branch_spec input start _ head
      · scalar_tac
      · decide
      · decide

end JsonProtoSpec
