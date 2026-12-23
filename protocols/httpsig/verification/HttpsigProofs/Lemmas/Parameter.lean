module

public import HttpsigProofs.Lemmas.ReaderScans
public import HttpsigProofs.Lemmas.Arena
import all FictionetProtoHttpsig.Groups.sf_Reader_parameter
public import FictionetProtoHttpsig.Groups.sf_NONE
public import FictionetProtoHttpsig.Groups.sf_Node_new
public import FictionetProtoHttpsig.Groups.sf_Reader_parameter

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
            reader.at.val < keySpan.start.val ∧ keySpan.start.val < keySpan.end.val ∧
            keySpan.end.val ≤ next.at.val ∧
            (input.val.slice keySpan.start.val keySpan.end.val).map charOf = key ∧
            represents wire value ∧
            result = .Ok reader.used ∧ next.used.val = reader.used.val + 1 ∧
            out.val = nodes.val.set reader.used.val (parameterNode keySpan wire)
        else result = .Err .Capacity ∧ next.used = reader.used ∧ out = nodes

/-- The translated scans following the semicolon, stopping after the key. -/
inductive ParameterKeyScan (input : Slice U8) (reader : sf.Reader) :
    core.result.Result sf.Span sf.Error → sf.Reader → Nat → Prop where
  | rejected {start : Usize} (step : start.val = reader.at.val + 1)
      (spaces : sf.Reader.spaces {reader with «at» := start} input = .ok spaced)
      (spaceForward : start.val ≤ spaced.at.val)
      (spaceCount : prefixScanWork StructuredFields.sp (input.val.drop start.val) =
        spaced.at.val - start.val + 1)
      (key : sf.Reader.key spaced input = .ok (.Err .Syntax, spaced)) :
      ParameterKeyScan input reader (.Err .Syntax) spaced
        (prefixScanWork StructuredFields.sp (input.val.drop start.val) + 1)
  | accepted {start stop : Usize} (step : start.val = reader.at.val + 1)
      (spaces : sf.Reader.spaces {reader with «at» := start} input = .ok spaced)
      (spaceForward : start.val ≤ spaced.at.val)
      (spaceCount : prefixScanWork StructuredFields.sp (input.val.drop start.val) =
        spaced.at.val - start.val + 1)
      (key : sf.Reader.key spaced input = .ok (.Ok span, {spaced with «at» := stop}))
      (keyForward : spaced.at.val ≤ stop.val)
      (loop : sf.Reader.key_loop spaced.at spaced.used input = .ok stop)
      (keyCount : prefixScanWork StructuredFields.keyChar (input.val.drop spaced.at.val) =
        stop.val - spaced.at.val + 1) :
      ParameterKeyScan input reader (.Ok span) {spaced with «at» := stop}
        (prefixScanWork StructuredFields.sp (input.val.drop start.val) +
          (1 + prefixScanWork StructuredFields.keyChar (input.val.drop spaced.at.val)))

private theorem ParameterKeyScan.reader_scans
    (trace : ParameterKeyScan input reader result next visits) :
    ReaderScanRun input reader.at.val next.at.val visits ∧ reader.at.val < next.at.val ∧
      visits ≤ next.at.val - reader.at.val + 3 := by
  cases trace with
  | rejected step spaces spaceForward spaceCount key =>
    refine ⟨?_, by omega, by omega⟩
    have gap := Nat.le_of_lt (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) step.symm)
    simpa only [Nat.zero_add] using
      ReaderScanRun.sequence (.skipped gap) (ReaderScanRun.sequence (.spaces spaces spaceCount) (.keyRejected key))
  | accepted step spaces spaceForward spaceCount key keyForward loop keyCount =>
    dsimp only
    refine ⟨?_, by omega, by omega⟩
    have gap := Nat.le_of_lt (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) step.symm)
    simpa only [Nat.zero_add] using
      ReaderScanRun.sequence (.skipped gap) (ReaderScanRun.sequence (.spaces spaces spaceCount)
        (.keyAccepted key loop keyCount))

/-- The scanner work of a translated parameter call, including the equals guard
    after an accepted key and the Bare Item scans in the explicit branch. -/
inductive ParameterScanRun (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node) :
    core.result.Result Usize sf.Error → sf.Reader → Slice sf.Node → Nat → Prop where
  | rejected (run : sf.Reader.parameter reader input nodes = .ok (.Err .Syntax, next, nodes))
      (key : ParameterKeyScan input reader (.Err .Syntax) next visits) :
      ParameterScanRun input reader nodes (.Err .Syntax) next nodes visits
  | implicitValue (run : sf.Reader.parameter reader input nodes = .ok (result, next, out))
      (key : ParameterKeyScan input reader (.Ok span) keyed visits)
      (peek : sf.Reader.peek keyed input = .ok c) (implicitMarker : c ≠ 61#u8)
      (stop : next.at = keyed.at) :
      ParameterScanRun input reader nodes result next out (visits + 1)
  | explicitValue {start : Usize} {keyed finished : sf.Reader} (run : sf.Reader.parameter reader input nodes = .ok (result, next, out))
      (key : ParameterKeyScan input reader (.Ok span) keyed visits)
      (peek : sf.Reader.peek keyed input = .ok 61#u8)
      (step : start.val = keyed.at.val + 1)
      (bare : BareRunWork input {keyed with «at» := start} bareResult finished bareVisits)
      (bareForward : start.val ≤ finished.at.val)
      (stop : next.at = finished.at) :
      ParameterScanRun input reader nodes result next out (visits + 1 + bareVisits)

/-- A work derivation erases to its translated run. -/
theorem ParameterScanRun.erase (trace : ParameterScanRun input reader nodes result next out visits) :
    sf.Reader.parameter reader input nodes = .ok (result, next, out) := by
  cases trace with
  | rejected run _ => exact run
  | implicitValue run _ _ _ _ => exact run
  | explicitValue run _ _ _ _ _ _ => exact run

/-- All visits come from the call’s own scanners. Its consumed bytes also
    cover the caller’s loop guard. -/
theorem ParameterScanRun.budget
    (trace : ParameterScanRun input reader nodes result next out visits) :
    ReaderScanRun input reader.at.val next.at.val visits ∧ reader.at.val < next.at.val ∧
      (visits : Int) ≤ 32 * ((next.at.val : Int) - (reader.at.val : Int)) - 1 := by
  cases trace with
  | rejected _ key =>
    obtain ⟨scan, progress, counted⟩ := key.reader_scans
    exact ⟨scan, progress, by omega⟩
  | implicitValue _ key _ _ stop =>
    obtain ⟨scan, progress, counted⟩ := key.reader_scans
    rw [stop]
    exact ⟨.sequence scan .guard, progress, by omega⟩
  | explicitValue _ key _ step bare bareForward stop =>
    obtain ⟨scan, progress, counted⟩ := key.reader_scans
    have bareCount := bare_scan_run_bound bare
    dsimp only at bareCount
    rw [stop]
    refine ⟨?_, by omega, by omega⟩
    have gap := Nat.le_of_lt (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) step.symm)
    simpa only [Nat.zero_add] using
      ReaderScanRun.sequence (.sequence scan .guard) (ReaderScanRun.sequence (.skipped gap) (.bare bare))

/-- Single-parameter execution with a bound on its reader scans. -/
def ParameterRefinesWithScans (represents : sf.Bare → StructuredFields.Bare → Prop)
    (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node) (body : List U8) : Prop :=
    ∃ result next out, sf.Reader.parameter reader input nodes = .ok (result, next, out) ∧
      reader.at.val < next.at.val ∧ next.at.val ≤ input.val.length ∧
      next.used.val ≤ nodes.val.length ∧
      (∃ visits, ParameterScanRun input reader nodes result next out visits ∧
        (visits : Int) ≤ 32 * ((next.at.val : Int) - (reader.at.val : Int)) - 1) ∧
      match parameterAfterSemicolon (body.map charOf) with
      | none => result = .Err .Syntax ∧ next.used = reader.used ∧ out = nodes
      | some (key, value, tail) =>
        (input.val.drop next.at.val).map charOf = tail ∧
        if reader.used.val < nodes.val.length then
          ∃ keySpan wire,
            reader.at.val < keySpan.start.val ∧ keySpan.start.val < keySpan.end.val ∧
            keySpan.end.val ≤ next.at.val ∧
            (input.val.slice keySpan.start.val keySpan.end.val).map charOf = key ∧
            represents wire value ∧
            result = .Ok reader.used ∧ next.used.val = reader.used.val + 1 ∧
            out.val = nodes.val.set reader.used.val (parameterNode keySpan wire)
        else result = .Err .Capacity ∧ next.used = reader.used ∧ out = nodes

/-- Single-parameter execution agrees with the RFC Key and value parser.
    Syntax failure leaves the arena unchanged. Successful parsing either
    allocates exactly one node or reports Capacity with the parsed cursor.
    The committed semicolon and, for an explicit value, the equals sign pay
    for the scanners’ lookahead and reserve one scan for the caller. -/
theorem parameter_refines_with_scans (represents : sf.Bare → StructuredFields.Bare → Prop)
    (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node) (body : List U8)
    (opening : input.val.drop reader.at.val = 59#u8 :: body)
    (arena : reader.used.val ≤ nodes.val.length)
    (bare : ParameterBareRefines represents input)
    (implicitTrue : represents (.Boolean .True) (.boolean true)) :
    ParameterRefinesWithScans represents input reader nodes body := by
  unfold ParameterRefinesWithScans
  obtain ⟨start, inc, startEq, startBound, rest⟩ := advance_input input reader.at 59#u8 body opening
  obtain ⟨spaced, spaces, spacedUsed, spacedLow, spacedHigh, _, spacedTail, spaceCount⟩ :=
    spaces_refines_with_work { reader with «at» := start } input startBound
  change spaced.used = reader.used at spacedUsed
  change start.val ≤ spaced.at.val at spacedLow
  change (input.val.drop spaced.at.val).map charOf =
    ((input.val.drop start.val).map charOf).dropWhile StructuredFields.sp at spacedTail
  rw [rest] at spacedTail
  change prefixScanWork StructuredFields.sp (input.val.drop start.val) =
    spaced.at.val - start.val + 1 at spaceCount
  have spacedProgress : reader.at.val < spaced.at.val := by omega
  have keyModel := key_refines spaced input
  unfold ReadsWord at keyModel
  cases keyParse : StructuredFields.key ((input.val.drop spaced.at.val).map charOf) with
  | none =>
    have fail : sf.Reader.key spaced input = .ok (.Err .Syntax, spaced) := by
      rw [show StructuredFields.word StructuredFields.keyStart StructuredFields.keyChar
        ((input.val.drop spaced.at.val).map charOf) = none from keyParse] at keyModel
      exact keyModel
    have run : sf.Reader.parameter reader input nodes = .ok (.Err .Syntax, spaced, nodes) := by
      simp [sf.Reader.parameter, inc, spaces, fail, branch_syntax, residual_syntax]
    refine ⟨.Err .Syntax, spaced, nodes, run, spacedProgress, spacedHigh, by simpa [spacedUsed] using arena, ?_, ?_⟩
    · let trace := ParameterScanRun.rejected run
        (ParameterKeyScan.rejected startEq spaces spacedLow spaceCount fail)
      exact ⟨_, trace, trace.budget.2.2⟩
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
    obtain ⟨keyStop, keyLoop, keyPos, _, keyCount, _⟩ := key_loop_work input spaced
    have keyStopEq : keyStop = keyEnd := by
      have hlen : key.length = (StructuredFields.takeWhile StructuredFields.keyChar
          ((input.val.drop spaced.at.val).map charOf)).1.length := by
        cases hd : input.val.drop spaced.at.val with
        | nil => simp [hd, StructuredFields.key, StructuredFields.word] at keyParse
        | cons c rest =>
          simp only [hd, List.map_cons, StructuredFields.key, StructuredFields.word] at keyParse
          cases hs : StructuredFields.keyStart (charOf c) with
          | false => simp [hs] at keyParse
          | true =>
            simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at keyParse
            have hk : StructuredFields.keyChar (charOf c) = true := by simp [StructuredFields.keyChar, hs]
            simp [StructuredFields.takeWhile, hk, ← keyParse.1]
      exact UScalar.eq_imp _ _ (by omega)
    subst keyStop
    let keyScans := ParameterKeyScan.accepted startEq spaces spacedLow spaceCount keyRun
      (Nat.le_of_lt keyNonempty) keyLoop keyCount
    have keyTail : (input.val.drop keyed.at.val).map charOf = suffix := by
      change (input.val.drop keyEnd.val).map charOf = suffix
      rw [keyEndEq, ← List.drop_drop, List.map_drop,
        word_parts StructuredFields.keyStart StructuredFields.keyChar keyParse, List.drop_left]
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
        (trace : ∀ result next out, sf.Reader.parameter reader input nodes = .ok (result, next, out) →
          next.at = finished.at → ∃ visits, ParameterScanRun input reader nodes result next out visits)
        (run : sf.Reader.parameter reader input nodes =
          sf.Reader.push finished nodes (parameterNode keySpan wire)) :
        ParameterRefinesWithScans represents input reader nodes body := by
      unfold ParameterRefinesWithScans
      simp only [parsed]
      have insertion := push_capacity finished nodes (parameterNode keySpan wire)
      rw [used] at insertion
      by_cases room : reader.used.val < nodes.val.length
      · rw [ite_eq_left room] at insertion
        obtain ⟨next, out, pushed, atEq, allocated, roomLeft, _, replaced⟩ := insertion
        refine ⟨.Ok reader.used, next, out, run.trans pushed, ?_, ?_, roomLeft, ?_, ?_, ?_⟩
        · rw [atEq]; omega
        · simpa only [atEq] using bound
        · obtain ⟨visits, scan⟩ := trace _ _ _ (run.trans pushed) atEq
          exact ⟨visits, scan, scan.budget.2.2⟩
        · simpa only [atEq] using tailEq
        · rw [ite_eq_left room]
          refine ⟨keySpan, wire, spacedProgress, keyNonempty, ?_, keySlice, represented, rfl, allocated, replaced⟩
          simpa only [atEq] using forward
      · rw [ite_eq_right room] at insertion
        refine ⟨.Err .Capacity, finished, nodes, run.trans insertion, by omega, bound,
          by simpa only [used] using arena, ?_, tailEq, ?_⟩
        · obtain ⟨visits, scan⟩ := trace _ _ _ (run.trans insertion) rfl
          exact ⟨visits, scan, scan.budget.2.2⟩
        · rw [ite_eq_right room]
          exact ⟨rfl, used, rfl⟩
    have param (value : StructuredFields.Bare) (tail : List Char)
        (selected : StructuredFields.parameterValue suffix = some (value, tail)) :
        parameterAfterSemicolon (body.map charOf) = some (key, value, tail) := by
      rw [parameterAfterSemicolon, ← spacedTail, keyParse]
      simp [selected]
    have implicitCase (peek : sf.byte input keyed.at = .ok ((input.val.drop keyed.at.val).head?.getD 0#u8))
        (notEqual : ((input.val.drop keyed.at.val).head?.getD 0#u8) ≠ 61#u8)
        (value : StructuredFields.parameterValue suffix = some (.boolean true, suffix)) :
        ParameterRefinesWithScans represents input reader nodes body := by
      apply finishParam keyed (.Boolean .True) (.boolean true) suffix (param _ _ value)
        implicitTrue keyTail keyedUsed (Nat.le_refl _) keyBound
      · intro result next out run stop
        exact ⟨_, .implicitValue run keyScans (by rw [peek_eq]; exact peek) notEqual stop⟩
      · simp only [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero] at notEqual
        simp [sf.Reader.parameter, inc, spaces, keyRun, branch_ok, peek_eq, peek,
          notEqual, node_new_eq, parameterNode]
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
        obtain ⟨eqEnd, eqInc, eqPos, eqBound, eqTail⟩ := advance_input input keyed.at 61#u8 bytes remaining
        let bareReader : sf.Reader := { keyed with «at» := eqEnd }
        obtain ⟨bareResult, finished, parsedBare, afterEq, finishBound, used, model⟩ := bare bareReader eqBound
        obtain ⟨_, bareScans, _⟩ := bare_run_work input bareReader finished eqBound parsedBare
        have peekEquals : sf.Reader.peek keyed input = .ok 61#u8 := by
          rw [peek_eq]; exact nextByte
        have trace (result next out) (run : sf.Reader.parameter reader input nodes = .ok (result, next, out))
            (stop : next.at = finished.at) :
            ∃ visits, ParameterScanRun input reader nodes result next out visits :=
          ⟨_, .explicitValue run keyScans peekEquals eqPos bareScans afterEq stop⟩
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
          have run : sf.Reader.parameter reader input nodes = .ok (.Err .Syntax, finished, nodes) := by
            simp [sf.Reader.parameter, inc, spaces, keyRun, branch_ok, peek_eq, nextByte,
              eqInc, show sf.Reader.bare { keyed with «at» := eqEnd } input =
                .ok (.Err .Syntax, finished) from parsedBare, branch_syntax, residual_syntax]
          refine ⟨.Err .Syntax, finished, nodes, run, by omega, finishBound,
            by simpa only [usedEq] using arena, ?_, ?_⟩
          · obtain ⟨visits, scan⟩ := trace _ _ _ run rfl
            exact ⟨visits, scan, scan.budget.2.2⟩
          · rw [parameterAfterSemicolon, ← spacedTail, keyParse]
            simp [suffixEq, StructuredFields.parameterValue, rfcBare, usedEq]
        | some pair =>
          obtain ⟨value, tail⟩ := pair
          rw [rfcBare] at model
          obtain ⟨wire, parsedSyntax, represented, tailEq⟩ := model
          rw [parsedSyntax] at parsedBare
          apply finishParam finished wire value tail
            (param _ _ (by simpa [suffixEq, StructuredFields.parameterValue] using rfcBare))
            represented tailEq usedEq forward finishBound trace
          simp [sf.Reader.parameter, inc, spaces, keyRun, branch_ok, peek_eq, nextByte,
            eqInc, show sf.Reader.bare { keyed with «at» := eqEnd } input =
              .ok (.Ok wire, finished) from parsedBare, node_new_eq, parameterNode]
      · have noEqual : charOf c ≠ '=' := fun eq => explicit ((eq_marker c).mp eq)
        apply implicitCase (byte_from_drop input keyed.at)
        · simp [remaining, explicit]
        · rw [← keyTail, remaining, List.map_cons, StructuredFields.parameterValue.eq_2]
          intro rest eq
          exact noEqual (List.cons.inj eq).1

/-- The scan bound can be forgotten when composing the functional refinement. -/
theorem parameter_refines (represents : sf.Bare → StructuredFields.Bare → Prop)
    (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node) (body : List U8)
    (opening : input.val.drop reader.at.val = 59#u8 :: body)
    (arena : reader.used.val ≤ nodes.val.length)
    (bare : ParameterBareRefines represents input)
    (implicitTrue : represents (.Boolean .True) (.boolean true)) :
    ParameterRefines represents input reader nodes body := by
  obtain ⟨result, next, out, run, progress, bound, used, _, model⟩ :=
    parameter_refines_with_scans represents input reader nodes body opening arena bare implicitTrue
  exact ⟨result, next, out, run, progress, bound, used, model⟩

end HttpsigInterface
