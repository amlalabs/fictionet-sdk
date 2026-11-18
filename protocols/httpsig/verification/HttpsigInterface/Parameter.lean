module

public import HttpsigInterface.Framing
public import HttpsigInterface.Arena

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- The Bare Item parser contract needed by the single-parameter parser. -/
def ParameterBareRefines (represents : sf.Bare → StructuredFields.Bare → Prop)
    (input : Slice U8) : Prop :=
  ∀ reader : sf.Reader, reader.at.val ≤ input.val.length →
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧ next.used = reader.used ∧
      match StructuredFields.bare ((input.val.drop reader.at.val).map charOf) with
      | none => result = .Err .Syntax
      | some (value, tail) =>
        ∃ bare, result = .Ok bare ∧ represents bare value ∧
          (input.val.drop next.at.val).map charOf = tail

/-- The RFC algorithm for one Parameter after its semicolon. -/
def parameterAfterSemicolon (chars : List Char) :
    Option (StructuredFields.Key × StructuredFields.Bare × List Char) := do
  let (key, suffix) ← StructuredFields.key (chars.dropWhile StructuredFields.sp)
  let (value, tail) ← StructuredFields.parameterValue suffix
  some (key, value, tail)

/-- A newly allocated Parameter has no children, parameters, or successor. -/
def parameterNode (key : sf.Span) (value : sf.Bare) : sf.Node :=
  ⟨.Item value, key, sf.NONE, sf.NONE, sf.NONE⟩

private theorem branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) =
      .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

private theorem branch_syntax {α : Type} :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err sf.Error.Syntax) =
      .ok (.Break (.Err sf.Error.Syntax)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) sf.Error.Syntax)
  exact run

private theorem residual_syntax :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Usize (core.convert.FromSame sf.Error) (.Err .Syntax) = .ok (.Err .Syntax) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      Usize (core.convert.FromSame sf.Error) .Syntax .Syntax rfl)
  exact run

private theorem advance (reader : sf.Reader) (input : Slice U8) (delimiter : U8) (suffix : List U8)
    (marker : input.val.drop reader.at.val = delimiter :: suffix) :
    ∃ pos : Usize, reader.at + 1#usize = Aeneas.Std.Result.ok pos ∧
      pos.val = reader.at.val + 1 ∧ pos.val ≤ input.val.length ∧
      input.val.drop pos.val = suffix := by
  have inside : reader.at.val < input.val.length := by
    by_contra! past
    simp [List.drop_eq_nil_of_le past] at marker
  have capacity := Slice.length_ineq input
  obtain ⟨pos, inc, posEq⟩ := returns
    (Usize.add_spec (x := reader.at) (y := 1#usize) (by scalar_tac))
  have atEq : pos.val = reader.at.val + 1 := posEq
  refine ⟨pos, inc, atEq, by omega, ?_⟩
  rw [atEq]
  exact (List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans marker)).2

private theorem key_parts {chars key suffix : List Char}
    (read : StructuredFields.key chars = some (key, suffix)) : chars = key ++ suffix := by
  cases chars with
  | nil => simp [StructuredFields.key, StructuredFields.word] at read
  | cons c rest =>
    cases valid : StructuredFields.keyStart c
    · simp [StructuredFields.key, StructuredFields.word, valid] at read
    · have parts := StructuredFields.scan_reconstruct
        (StructuredFields.takeWhile_sound StructuredFields.keyChar rest)
      simp [StructuredFields.key, StructuredFields.word, valid] at read
      rw [← read.1, ← read.2]
      exact congrArg (c :: ·) parts

private theorem eq_marker (c : U8) : charOf c = '=' ↔ c = 61#u8 := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256, charOf (octet i) = '=' ↔ octet i = 61#u8 := by decide +kernel
  let i : Fin 256 := ⟨c.val, by scalar_tac⟩
  have eq : octet i = c := by
    apply UScalar.eq_imp
    simp [octet, i]
  simpa only [eq] using checked i

/-- The result of parsing one Parameter, including the arena insertion outcome. -/
def ParameterRefines (represents : sf.Bare → StructuredFields.Bare → Prop)
    (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node) (body : List U8) : Prop :=
    ∃ result next out, sf.Reader.parameter reader input nodes = .ok (result, next, out) ∧
      reader.at.val < next.at.val ∧ next.at.val ≤ input.val.length ∧
      next.used.val ≤ nodes.val.length ∧
      match parameterAfterSemicolon (body.map charOf) with
      | none => result = .Err .Syntax ∧ next.used = reader.used ∧ out = nodes
      | some (key, value, tail) =>
        (input.val.drop next.at.val).map charOf = tail ∧
        if reader.used.val < nodes.val.length then
          ∃ keySpan wire,
            keySpan.start.val < keySpan.end.val ∧ keySpan.end.val ≤ next.at.val ∧
            (input.val.slice keySpan.start.val keySpan.end.val).map charOf = key ∧
            represents wire value ∧
            result = .Ok reader.used ∧ next.used.val = reader.used.val + 1 ∧
            out.val = nodes.val.set reader.used.val (parameterNode keySpan wire)
        else result = .Err .Capacity ∧ next.used = reader.used ∧ out = nodes

/-- Single-parameter execution agrees with the RFC Key and value parser.
    Syntax failure leaves the arena unchanged. Successful parsing either
    allocates exactly one node or reports Capacity with the parsed cursor. -/
theorem parameter_refines (represents : sf.Bare → StructuredFields.Bare → Prop)
    (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node) (body : List U8)
    (opening : input.val.drop reader.at.val = 59#u8 :: body)
    (arena : reader.used.val ≤ nodes.val.length)
    (bare : ParameterBareRefines represents input)
    (implicitTrue : represents (.Boolean .True) (.boolean true)) :
    ParameterRefines represents input reader nodes body := by
  unfold ParameterRefines
  obtain ⟨start, inc, startEq, startBound, rest⟩ := advance reader input 59#u8 body opening
  obtain ⟨spaced, spaces, spacedUsed, spacedLow, spacedHigh, _, spacedTail⟩ :=
    spaces_refines { reader with «at» := start } input startBound
  change spaced.used = reader.used at spacedUsed
  change start.val ≤ spaced.at.val at spacedLow
  change (input.val.drop spaced.at.val).map charOf =
    ((input.val.drop start.val).map charOf).dropWhile StructuredFields.sp at spacedTail
  rw [rest] at spacedTail
  have spacedProgress : reader.at.val < spaced.at.val := by omega
  have keyModel := key_refines spaced input
  unfold ReadsWord at keyModel
  cases keyParse : StructuredFields.key ((input.val.drop spaced.at.val).map charOf) with
  | none =>
    have fail : sf.Reader.key spaced input = .ok (.Err .Syntax, spaced) := by
      rw [show StructuredFields.word StructuredFields.keyStart StructuredFields.keyChar
        ((input.val.drop spaced.at.val).map charOf) = none from keyParse] at keyModel
      exact keyModel
    refine ⟨.Err .Syntax, spaced, nodes, ?_, spacedProgress, spacedHigh, by simpa [spacedUsed] using arena, ?_⟩
    · simp [sf.Reader.parameter, inc, spaces, fail, branch_syntax, residual_syntax]
    · rw [parameterAfterSemicolon, ← spacedTail, keyParse]
      exact ⟨rfl, spacedUsed, rfl⟩
  | some pair =>
    obtain ⟨key, suffix⟩ := pair
    obtain ⟨keyEnd, readKey, keyEndEq⟩ := by
      rw [show StructuredFields.word StructuredFields.keyStart StructuredFields.keyChar
        ((input.val.drop spaced.at.val).map charOf) = some (key, suffix) from keyParse] at keyModel
      exact keyModel
    let keySpan : sf.Span := ⟨spaced.at, keyEnd⟩
    let keyed : sf.Reader := { spaced with «at» := keyEnd }
    have keyRun : sf.Reader.key spaced input = .ok (.Ok keySpan, keyed) := readKey
    obtain ⟨_, _, parsedKey, _, keyNonempty, keyBound, _, keyUsed, keyChars⟩ :=
      word_span _ _ spaced input (key_refines spaced input) keyRun
    rw [show StructuredFields.word StructuredFields.keyStart StructuredFields.keyChar
      ((input.val.drop spaced.at.val).map charOf) = some (key, suffix) from keyParse] at parsedKey
    simp only [Option.some.injEq, Prod.mk.injEq] at parsedKey
    obtain ⟨rfl, rfl⟩ := parsedKey
    have keyTail : (input.val.drop keyed.at.val).map charOf = suffix := by
      change (input.val.drop keyEnd.val).map charOf = suffix
      rw [keyEndEq, ← List.drop_drop, List.map_drop, key_parts keyParse, List.drop_left]
    have keyProgress : reader.at.val < keyed.at.val := by
      change reader.at.val < keyEnd.val
      change spaced.at.val < keyEnd.val at keyNonempty
      omega
    have keyedUsed : keyed.used = reader.used := keyUsed.trans spacedUsed
    have keySlice : (input.val.slice keySpan.start.val keySpan.end.val).map charOf = key :=
      keyChars
    have finishParam (finished : sf.Reader) (wire : sf.Bare) (value : StructuredFields.Bare)
        (tail : List Char)
        (parsed : parameterAfterSemicolon (body.map charOf) = some (key, value, tail))
        (represented : represents wire value)
        (tailEq : (input.val.drop finished.at.val).map charOf = tail)
        (used : finished.used = reader.used)
        (forward : keyed.at.val ≤ finished.at.val) (bound : finished.at.val ≤ input.val.length)
        (run : sf.Reader.parameter reader input nodes =
          sf.Reader.push finished nodes (parameterNode keySpan wire)) :
        ParameterRefines represents input reader nodes body := by
      unfold ParameterRefines
      simp only [parsed]
      have insertion := push_capacity finished nodes (parameterNode keySpan wire)
      rw [used] at insertion
      by_cases room : reader.used.val < nodes.val.length
      · rw [ite_eq_left room] at insertion
        obtain ⟨next, out, pushed, atEq, allocated, roomLeft, _, replaced⟩ := insertion
        refine ⟨.Ok reader.used, next, out, run.trans pushed, ?_, ?_, roomLeft, ?_, ?_⟩
        · rw [atEq]; omega
        · simpa only [atEq] using bound
        · simpa only [atEq] using tailEq
        · rw [ite_eq_left room]
          refine ⟨keySpan, wire, keyNonempty, ?_, keySlice, represented, rfl, allocated, replaced⟩
          simpa only [atEq] using forward
      · rw [ite_eq_right room] at insertion
        refine ⟨.Err .Capacity, finished, nodes, run.trans insertion, by omega, bound,
          by simpa only [used] using arena, tailEq, ?_⟩
        rw [ite_eq_right room]
        exact ⟨rfl, used, rfl⟩
    have param (value : StructuredFields.Bare) (tail : List Char)
        (selected : StructuredFields.parameterValue suffix = some (value, tail)) :
        parameterAfterSemicolon (body.map charOf) = some (key, value, tail) := by
      rw [parameterAfterSemicolon, ← spacedTail, keyParse]
      simp [selected]
    have implicitCase (peek : sf.byte input keyed.at = .ok ((input.val.drop keyed.at.val).head?.getD 0#u8))
        (notEqual : ((input.val.drop keyed.at.val).head?.getD 0#u8) ≠ 61#u8)
        (value : StructuredFields.parameterValue suffix = some (.boolean true, suffix)) :
        ParameterRefines represents input reader nodes body := by
      apply finishParam keyed (.Boolean .True) (.boolean true) suffix (param _ _ value)
        implicitTrue keyTail keyedUsed (Nat.le_refl _) keyBound
      simp only [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero] at notEqual
      simp [sf.Reader.parameter, inc, spaces, keyRun, branch_ok, sf.Reader.peek, peek,
        notEqual, sf.Node.new, parameterNode]
    have nextByte := byte_from_drop input keyed.at
    generalize remaining : input.val.drop keyed.at.val = bytes at nextByte
    cases bytes with
    | nil =>
      apply implicitCase (byte_from_drop input keyed.at)
      · simp [remaining]
      · have noTail : suffix = [] := by simpa [remaining] using keyTail.symm
        rw [noTail]
        rfl
    | cons c bytes =>
      by_cases explicit : c = 61#u8
      · subst c
        simp only [List.head?_cons, Option.getD_some] at nextByte
        obtain ⟨eqEnd, eqInc, eqPos, eqBound, eqTail⟩ := advance keyed input 61#u8 bytes remaining
        let bareReader : sf.Reader := { keyed with «at» := eqEnd }
        obtain ⟨bareResult, finished, parsedBare, afterEq, finishBound, used, model⟩ := bare bareReader eqBound
        have bareStart : (input.val.drop bareReader.at.val).map charOf = bytes.map charOf := by
          exact congrArg (List.map charOf) eqTail
        rw [bareStart] at model
        have suffixEq : suffix = '=' :: bytes.map charOf := by
          simpa [remaining, show charOf 61#u8 = '=' by rfl] using keyTail.symm
        have forward : keyed.at.val ≤ finished.at.val := by
          change eqEnd.val ≤ finished.at.val at afterEq
          omega
        have usedEq : finished.used = reader.used := used.trans keyedUsed
        cases rfcBare : StructuredFields.bare (bytes.map charOf) with
        | none =>
          rw [rfcBare] at model
          have parsedSyntax : bareResult = .Err .Syntax := model
          rw [parsedSyntax] at parsedBare
          refine ⟨.Err .Syntax, finished, nodes, ?_, by omega, finishBound,
            by simpa only [usedEq] using arena, ?_⟩
          · simp [sf.Reader.parameter, inc, spaces, keyRun, branch_ok, sf.Reader.peek, nextByte,
              eqInc, show sf.Reader.bare { keyed with «at» := eqEnd } input =
                .ok (.Err .Syntax, finished) from parsedBare, branch_syntax, residual_syntax]
          · rw [parameterAfterSemicolon, ← spacedTail, keyParse]
            simp [suffixEq, StructuredFields.parameterValue, rfcBare, usedEq]
        | some pair =>
          obtain ⟨value, tail⟩ := pair
          rw [rfcBare] at model
          obtain ⟨wire, parsedSyntax, represented, tailEq⟩ := model
          rw [parsedSyntax] at parsedBare
          apply finishParam finished wire value tail
            (param _ _ (by simpa [suffixEq, StructuredFields.parameterValue] using rfcBare))
            represented tailEq usedEq forward finishBound
          simp [sf.Reader.parameter, inc, spaces, keyRun, branch_ok, sf.Reader.peek, nextByte,
            eqInc, show sf.Reader.bare { keyed with «at» := eqEnd } input =
              .ok (.Ok wire, finished) from parsedBare, sf.Node.new, parameterNode]
      · have noEqual : charOf c ≠ '=' := fun eq => explicit ((eq_marker c).mp eq)
        apply implicitCase (byte_from_drop input keyed.at)
        · simp [remaining, explicit]
        · rw [← keyTail, remaining, List.map_cons, StructuredFields.parameterValue.eq_2]
          intro rest eq
          exact noEqual (List.cons.inj eq).1

end HttpsigInterface
