module

public import FictionetProtoJson.Groups.parse_literal_loop
public import FictionetProtoJson.Groups.parse_enter
public import JsonProofs.Effect.Lib.Constants
public import JsonProofs.Effect.Lex.Number
public import JsonProofs.Effect.Parser.Whitespace
public import JsonProofs.Effect.Parser.Literal
public import JsonProofs.Effect.Parser.String
public import JsonProofs.Record.Common
public import FictionetProtoJson.Groups.parse_value
public import FictionetProtoJson.Groups.parse_value_end
public import FictionetProtoJson.Groups.parse_value_parts
import all FictionetProtoJson.Groups.parse_Phase
import all FictionetProtoJson.Groups.parse_enter
import all FictionetProtoJson.Groups.parse_value
import all FictionetProtoJson.Groups.parse_value_end
import all FictionetProtoJson.Groups.parse_value_parts

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-! ### Literal slices and `parse.value_end` -/

def nullSlice : Slice U8 :=
  Array.to_slice (Array.make 4#usize [110#u8, 117#u8, 108#u8, 108#u8])

def falseSlice : Slice U8 :=
  Array.to_slice (Array.make 5#usize [102#u8, 97#u8, 108#u8, 115#u8, 101#u8])

def trueSlice : Slice U8 :=
  Array.to_slice (Array.make 4#usize [116#u8, 114#u8, 117#u8, 101#u8])

theorem value_end_object_eq (input : Slice U8) (start depth : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    parse.value_end input start .Object depth limits mode =
      if depth = limits.depth_max then ok (core.result.Result.Err fictionet_proto_json.Error.DepthLimit)
      else (do let i ← start + 1#usize; ok (core.result.Result.Ok i)) := by rfl

theorem value_end_array_eq (input : Slice U8) (start depth : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    parse.value_end input start .Array depth limits mode =
      if depth = limits.depth_max then ok (core.result.Result.Err fictionet_proto_json.Error.DepthLimit)
      else (do let i ← start + 1#usize; ok (core.result.Result.Ok i)) := by rfl

theorem value_end_string_eq (input : Slice U8) (start depth : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    parse.value_end input start .String depth limits mode =
      parse.string input start limits mode := by rfl

theorem value_end_null_eq (input : Slice U8) (start depth : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    parse.value_end input start .Null depth limits mode =
      parse.literal input start nullSlice := by
  simp [parse.value_end, nullSlice, lift]

theorem value_end_false_eq (input : Slice U8) (start depth : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    parse.value_end input start .False depth limits mode =
      parse.literal input start falseSlice := by
  simp [parse.value_end, falseSlice, lift]

theorem value_end_true_eq (input : Slice U8) (start depth : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    parse.value_end input start .True depth limits mode =
      parse.literal input start trueSlice := by
  simp [parse.value_end, trueSlice, lift]

theorem value_end_number_ok_iff (input : Slice U8) (start ending depth : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    parse.value_end input start .Number depth limits mode = ok (.Ok ending) ↔
      ∃ number, lex.scan_number input start = ok (.Ok number) ∧
        number.end = ending ∧ (mode = .Canonical → number.spelling = .Canonical) := by
  have total := JsonProtoSpec.scan_number_total input start
  cases eval : lex.scan_number input start with
  | div => simp [eval] at total
  | vis _ _ => simp [eval] at total
  | ret outcome =>
    cases outcome with
    | Err error =>
      simp [parse.value_end, eval, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok number =>
      simp only [parse.value_end, eval, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        JsonProtoSpec.number_spelling_eq, check_spelling_eq]
      cases mode <;> cases hs : number.spelling <;>
        simp [hs, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]

theorem value_end_number_err_of_scan_err {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {err : fictionet_proto_json.Error}
    (scanned : lex.scan_number input start = ok (.Err err)) :
    parse.value_end input start .Number depth limits mode = ok (.Err err) := by
  simp [parse.value_end, scanned, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem value_end_number_err_noncanonical {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {number : lex.Number}
    (scanned : lex.scan_number input start = ok (.Ok number))
    (alt : number.spelling = .Alternate) :
    parse.value_end input start .Number depth limits .Canonical = ok (.Err .NonCanonical) := by
  simp [parse.value_end, scanned, JsonProtoSpec.number_spelling_eq, alt, check_spelling_eq,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Refusal branches of `parse.value_end` on `.Number`. -/
inductive ValueEndNumberErr (input : Slice U8) (start : Usize) (mode : Spelling)
    (err : fictionet_proto_json.Error) : Prop where
  | scan_err (scanned : lex.scan_number input start = ok (.Err err))
  | non_canonical (err_eq : err = .NonCanonical) (is_canon : mode = .Canonical)
      (number : lex.Number) (scanned : lex.scan_number input start = ok (.Ok number))
      (alt : number.spelling = .Alternate)

theorem value_end_number_err_cases {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {err : fictionet_proto_json.Error}
    (refused : parse.value_end input start .Number depth limits mode = ok (.Err err)) :
    ValueEndNumberErr input start mode err := by
  have total := JsonProtoSpec.scan_number_total input start
  cases eval : lex.scan_number input start with
  | div => simp [eval] at total
  | vis _ _ => simp [eval] at total
  | ret outcome =>
    cases outcome with
    | Err e =>
      simp [parse.value_end, eval, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at refused
      exact .scan_err (refused ▸ eval)
    | Ok number =>
      simp only [parse.value_end, eval, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        JsonProtoSpec.number_spelling_eq, check_spelling_eq] at refused
      cases mode <;> cases hs : number.spelling <;>
        simp [hs, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at refused
      exact .non_canonical refused.symm rfl number eval hs

theorem value_end_total (input : Slice U8) (start depth : Usize) (kind : Kind)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (inside : start.val < input.length) :
    WP.spec (parse.value_end input start kind depth limits mode) (fun _ => True) := by
  have literalStart : start.val ≤ input.length := Nat.le_of_lt inside
  cases kind
  case Object =>
    rw [value_end_object_eq]
    split
    · simp
    · have sliceBound := input.length_ineq
      have fits : start.val + (1#usize).val ≤ Usize.max := by scalar_tac
      apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) fits)
      intro _ _
      simp
  case Array =>
    rw [value_end_array_eq]
    split
    · simp
    · have sliceBound := input.length_ineq
      have fits : start.val + (1#usize).val ≤ Usize.max := by scalar_tac
      apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) fits)
      intro _ _
      simp
  case String => exact parse_string_total input start limits mode
  case Number =>
    unfold parse.value_end
    apply WP.spec_bind (JsonProtoSpec.scan_number_total input start)
    intro result _
    cases result with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok number =>
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        JsonProtoSpec.number_spelling_eq, check_spelling_eq]
      cases mode <;> cases number.spelling <;>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  case Null =>
    rw [value_end_null_eq]
    exact WP.spec_mono (literal_spec input nullSlice start literalStart) (fun _ _ => trivial)
  case False =>
    rw [value_end_false_eq]
    exact WP.spec_mono (literal_spec input falseSlice start literalStart) (fun _ _ => trivial)
  case True =>
    rw [value_end_true_eq]
    exact WP.spec_mono (literal_spec input trueSlice start literalStart) (fun _ _ => trivial)

/-! ### `parse.value_parts` and `parse.value` -/

/-- The JSON value kind dispatched from the leading byte by `parse.value_parts`. -/
def byteValueKind (byte : U8) : Option Kind :=
  match byte with
  | 123#uscalar => some .Object
  | 91#uscalar => some .Array
  | 34#uscalar => some .String
  | 110#uscalar => some .Null
  | 116#uscalar => some .True
  | 102#uscalar => some .False
  | 45#uscalar => some .Number
  | _ => if 48#u8 ≤ byte ∧ byte ≤ 57#u8 then some .Number else none

theorem byteValueKind_nonzero {byte : U8} {kind : Kind} (h : byteValueKind byte = some kind) :
    byte ≠ 0#u8 := by
  rintro rfl
  have h0 : byteValueKind 0#u8 = none := by decide
  rw [h0] at h
  cases h

theorem value_parts_at_byte {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {byte : U8}
    (read : parse.byte input start = ok byte) :
    parse.value_parts input start depth limits mode =
      match byteValueKind byte with
      | none => ok (.Err .Syntax)
      | some kind => (do
        let r ← parse.value_end input start kind depth limits mode
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val => ok (.Ok (kind, Span.mk start val))
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Kind × Span) (core.convert.FromSame fictionet_proto_json.Error) residual) := by
  unfold parse.value_parts byteValueKind
  rw [read, bind_ok]
  split
  all_goals try rfl
  by_cases lo : 48#u8 ≤ byte
  · by_cases hi : byte ≤ 57#u8
    · simp only [lo, hi, and_self, ↓reduceIte]
      rfl
    · simp [lo, hi]
  · simp [lo]

/-- Decomposition of a successful `parse.value_parts` call. -/
structure ValuePartsOk (input : Slice U8) (start depth : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (kind : Kind) (span : Span) where
  byte : U8
  read : parse.byte input start = ok byte
  dispatch : byteValueKind byte = some kind
  span_start : span.start = start
  value_end : parse.value_end input start kind depth limits mode = ok (.Ok span.end)

theorem value_parts_ok_of_eval {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {kind : Kind} {span : Span}
    (accepted : parse.value_parts input start depth limits mode = ok (.Ok (kind, span))) :
    Nonempty (ValuePartsOk input start depth limits mode kind span) := by
  obtain ⟨byte, read, _⟩ := ok_value (parser_byte_spec input start)
  rw [value_parts_at_byte read] at accepted
  cases hk : byteValueKind byte with
  | none => simp [hk] at accepted
  | some k =>
    simp only [hk] at accepted
    obtain ⟨res, evalEnd, accepted⟩ := (bind_returns _ _ _).mp accepted
    cases res with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
    | Ok ending =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ok.injEq,
        core.result.Result.Ok.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, hspan⟩ := accepted
      have hstart : span.start = start := by rw [← hspan]
      have hend : span.end = ending := by rw [← hspan]
      exact
        ⟨{ byte := byte
           read := read
           dispatch := hk
           span_start := hstart
           value_end := hend ▸ evalEnd }⟩

theorem value_parts_of_end_ok {input : Slice U8} {start ending depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {byte : U8} {kind : Kind}
    (read : parse.byte input start = ok byte)
    (dispatch : byteValueKind byte = some kind)
    (evalEnd : parse.value_end input start kind depth limits mode = ok (.Ok ending)) :
    parse.value_parts input start depth limits mode = ok (.Ok (kind, Span.mk start ending)) := by
  rw [value_parts_at_byte read, dispatch]
  simp [evalEnd, core.result.Result.Insts.CoreOpsTry.branch]

theorem value_parts_of_end_err {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {byte : U8} {kind : Kind}
    {err : fictionet_proto_json.Error}
    (read : parse.byte input start = ok byte)
    (dispatch : byteValueKind byte = some kind)
    (evalEnd : parse.value_end input start kind depth limits mode = ok (.Err err)) :
    parse.value_parts input start depth limits mode = ok (.Err err) := by
  rw [value_parts_at_byte read, dispatch]
  simp [evalEnd, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem value_parts_err_cases {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {err : fictionet_proto_json.Error}
    (refused : parse.value_parts input start depth limits mode = ok (.Err err)) :
    ∃ byte, parse.byte input start = ok byte ∧
      match byteValueKind byte with
      | none => err = .Syntax
      | some kind => parse.value_end input start kind depth limits mode = ok (.Err err) := by
  obtain ⟨byte, read, _⟩ := ok_value (parser_byte_spec input start)
  rw [value_parts_at_byte read] at refused
  refine ⟨byte, read, ?_⟩
  cases hk : byteValueKind byte with
  | none =>
    simp only [hk, ok.injEq, core.result.Result.Err.injEq] at refused
    exact refused.symm
  | some kind =>
    simp only [hk] at refused
    obtain ⟨res, evalEnd, refused⟩ := (bind_returns _ _ _).mp refused
    cases res with
    | Ok _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at refused
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at refused
      exact refused ▸ evalEnd

theorem value_parts_total (input : Slice U8) (start depth : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    WP.spec (parse.value_parts input start depth limits mode) (fun _ => True) := by
  obtain ⟨byte, read, byteVal⟩ := ok_value (parser_byte_spec input start)
  rw [value_parts_at_byte read]
  cases hk : byteValueKind byte with
  | none => simp
  | some kind =>
    have nz := byteValueKind_nonzero hk
    have inside : start.val < input.length := by
      by_contra! outside
      rw [List.getElem?_eq_none outside] at byteVal
      exact nz byteVal
    apply WP.spec_bind (value_end_total input start depth kind limits mode inside)
    intro res _
    cases res with
    | Ok _ => simp [core.result.Result.Insts.CoreOpsTry.branch]
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem value_eq_of_parts_ok {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {kind : Kind} {span : Span}
    (parts : parse.value_parts input start depth limits mode = ok (.Ok (kind, span))) :
    parse.value input start depth limits mode = ok (.Ok { Node.EMPTY with kind, span }) := by
  simp [parse.value, parts, core.result.Result.Insts.CoreOpsTry.branch]

theorem value_eq_of_parts_err {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {err : fictionet_proto_json.Error}
    (parts : parse.value_parts input start depth limits mode = ok (.Err err)) :
    parse.value input start depth limits mode = ok (.Err err) := by
  simp [parse.value, parts, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem value_ok_iff (input : Slice U8) (start depth : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (node : Node) :
    parse.value input start depth limits mode = ok (.Ok node) ↔
      ∃ kind span, parse.value_parts input start depth limits mode = ok (.Ok (kind, span)) ∧
        node = { Node.EMPTY with kind, span } := by
  constructor
  · intro accepted
    unfold parse.value at accepted
    obtain ⟨res, parts, accepted⟩ := (bind_returns _ _ _).mp accepted
    cases res with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
    | Ok pair =>
      obtain ⟨kind, span⟩ := pair
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at accepted
      exact ⟨kind, span, parts, (core.result.Result.Ok.inj (ok_injective accepted)).symm⟩
  · rintro ⟨kind, span, parts, rfl⟩
    exact value_eq_of_parts_ok parts

theorem value_err_iff (input : Slice U8) (start depth : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) (err : fictionet_proto_json.Error) :
    parse.value input start depth limits mode = ok (.Err err) ↔
      parse.value_parts input start depth limits mode = ok (.Err err) := by
  constructor
  · intro refused
    unfold parse.value at refused
    obtain ⟨res, parts, refused⟩ := (bind_returns _ _ _).mp refused
    cases res with
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at refused
      cases ok_injective refused
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at refused
      exact refused ▸ parts
  · exact value_eq_of_parts_err

theorem value_total (input : Slice U8) (start depth : Usize)
    (limits : fictionet_proto_json.Limits) (mode : Spelling) :
    WP.spec (parse.value input start depth limits mode) (fun _ => True) := by
  unfold parse.value
  apply WP.spec_bind (value_parts_total input start depth limits mode)
  intro res _
  cases res with
  | Ok pair =>
    obtain ⟨_, _⟩ := pair
    simp [core.result.Result.Insts.CoreOpsTry.branch]
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem value_byte_read_of_eval {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {result : core.result.Result Node fictionet_proto_json.Error}
    (_ : parse.value input start depth limits mode = ok result) :
    ∃ byte, parse.byte input start = ok byte := by
  obtain ⟨byte, read, _⟩ := ok_value (parser_byte_spec input start)
  exact ⟨byte, read⟩

theorem value_number_scan_of_eval {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {byte : U8}
    {result : core.result.Result Node fictionet_proto_json.Error}
    (_ : parse.byte input start = ok byte)
    (_ : byte = 45#u8 ∨ 48#u8 ≤ byte ∧ byte ≤ 57#u8)
    (_ : parse.value input start depth limits mode = ok result) :
    ∃ scannedResult, lex.scan_number input start = ok scannedResult := by
  obtain ⟨scannedResult, scan, _⟩ := ok_value (JsonProtoSpec.scan_number_total input start)
  exact ⟨scannedResult, scan⟩

/-! ### `parse.enter_parts` and `parse.enter` -/

theorem enter_eq_enter_parts (slot : Usize) (node : Node) (depth : Usize) :
    parse.enter slot node depth =
      parse.enter_parts slot node.kind node.span.end node.parent depth := by rfl

theorem enter_parts_object_eq {slot ending parent depth nextDepth : Usize}
    (inc : depth + 1#usize = ok nextDepth) :
    parse.enter_parts slot .Object ending parent depth =
      ok (parse.Cursor.mk slot ending nextDepth .First) := by
  simp [parse.enter_parts, inc]

theorem enter_parts_array_eq {slot ending parent depth nextDepth : Usize}
    (inc : depth + 1#usize = ok nextDepth) :
    parse.enter_parts slot .Array ending parent depth =
      ok (parse.Cursor.mk slot ending nextDepth .First) := by
  simp [parse.enter_parts, inc]

theorem enter_parts_scalar_eq {slot ending parent depth : Usize} {kind : Kind}
    (notObj : kind ≠ .Object) (notArr : kind ≠ .Array) :
    parse.enter_parts slot kind ending parent depth =
      ok (parse.Cursor.mk parent ending depth .After) := by
  cases kind <;> first | exact (notObj rfl).elim | exact (notArr rfl).elim | rfl

/-- Outcome of `parse.enter_parts` on either a container or a scalar node. -/
inductive EnterPartsOk (slot : Usize) (kind : Kind) (ending parent depth : Usize)
    (cursor : parse.Cursor) : Prop where
  | container (isContainer : kind = .Object ∨ kind = .Array)
      (nextDepth : Usize) (inc : depth + 1#usize = ok nextDepth)
      (depth_val : nextDepth.val = depth.val + 1)
      (cursor_eq : cursor = parse.Cursor.mk slot ending nextDepth .First) :
      EnterPartsOk slot kind ending parent depth cursor
  | scalar (notObj : kind ≠ .Object) (notArr : kind ≠ .Array)
      (cursor_eq : cursor = parse.Cursor.mk parent ending depth .After) :
      EnterPartsOk slot kind ending parent depth cursor

theorem enter_parts_ok_of_eval {slot : Usize} {kind : Kind} {ending parent depth : Usize}
    {cursor : parse.Cursor}
    (entered : parse.enter_parts slot kind ending parent depth = ok cursor) :
    EnterPartsOk slot kind ending parent depth cursor := by
  cases kind with
  | Object =>
    unfold parse.enter_parts at entered
    obtain ⟨nextDepth, inc, entered⟩ := (bind_returns _ _ _).mp entered
    exact .container (Or.inl rfl) nextDepth inc (advance_value inc) (ok_injective entered).symm
  | Array =>
    unfold parse.enter_parts at entered
    obtain ⟨nextDepth, inc, entered⟩ := (bind_returns _ _ _).mp entered
    exact .container (Or.inr rfl) nextDepth inc (advance_value inc) (ok_injective entered).symm
  | String => exact .scalar (by intro h; cases h) (by intro h; cases h) (ok_injective entered).symm
  | Number => exact .scalar (by intro h; cases h) (by intro h; cases h) (ok_injective entered).symm
  | Null => exact .scalar (by intro h; cases h) (by intro h; cases h) (ok_injective entered).symm
  | False => exact .scalar (by intro h; cases h) (by intro h; cases h) (ok_injective entered).symm
  | True => exact .scalar (by intro h; cases h) (by intro h; cases h) (ok_injective entered).symm

theorem enter_parts_position {slot : Usize} {kind : Kind} {ending parent depth : Usize}
    {cursor : parse.Cursor}
    (entered : parse.enter_parts slot kind ending parent depth = ok cursor) :
    cursor.position = ending := by
  cases enter_parts_ok_of_eval entered <;> simp_all

theorem enter_parts_total (slot : Usize) (kind : Kind) (ending parent depth : Usize)
    (fits : kind = .Object ∨ kind = .Array → depth.val < Usize.max) :
    WP.spec (parse.enter_parts slot kind ending parent depth) (fun _ => True) := by
  cases kind
  case Object =>
    unfold parse.enter_parts
    have bound := fits (Or.inl rfl)
    apply WP.spec_bind (Usize.add_spec (x := depth) (y := 1#usize) (by scalar_tac))
    intro _ _; simp
  case Array =>
    unfold parse.enter_parts
    have bound := fits (Or.inr rfl)
    apply WP.spec_bind (Usize.add_spec (x := depth) (y := 1#usize) (by scalar_tac))
    intro _ _; simp
  all_goals simp [parse.enter_parts]

end JsonProtoSpec.Runtime
