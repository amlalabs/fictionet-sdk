module

public import HttpsigProofs.Lemmas.Framing
public import FictionetProtoHttpsig.Groups.sf_printable
public import FictionetProtoHttpsig.Groups.sf_payload_Reader_string_loop
public import FictionetProtoHttpsig.Groups.sf_payload_string_byte
import all FictionetProtoHttpsig.Groups.sf_payload_Reader_string_loop
import all FictionetProtoHttpsig.Groups.sf_payload_string_byte

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem quoted_classifiers (c : U8) :
    (charOf c = '"' ↔ c = 34#u8) ∧
    (charOf c = '\\' ↔ c = 92#u8) ∧
    sf.printable c = .ok (StructuredFields.visible (charOf c)) := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256,
      (charOf (octet i) = '"' ↔ octet i = 34#u8) ∧
      (charOf (octet i) = '\\' ↔ octet i = 92#u8) := by decide +kernel
  let i : Fin 256 := ⟨c.val, by scalar_tac⟩
  have eq : octet i = c := by
    apply UScalar.eq_imp
    simp [octet, i]
  have h := checked i
  rw [eq] at h
  exact ⟨h.1, h.2, printable_visible c⟩

theorem string_byte_quote (wire : Slice U8) (pos : Usize)
    (h : sf.byte wire pos = .ok 34#u8) :
    sf.payload.string_byte wire pos = .ok (.Err .Syntax, pos) := by
  simp [sf.payload.string_byte, h, printable_eq]

theorem string_byte_hidden (wire : Slice U8) (pos : Usize) (c : U8)
    (h : sf.byte wire pos = .ok c) (hvis : StructuredFields.visible (charOf c) = false) :
    sf.payload.string_byte wire pos = .ok (.Err .Syntax, pos) := by
  simp [sf.payload.string_byte, h, printable_visible, hvis]

theorem string_byte_literal (wire : Slice U8) (pos next : Usize) (c : U8)
    (h : sf.byte wire pos = .ok c) (hvis : StructuredFields.visible (charOf c) = true)
    (hq : c ≠ 34#u8) (hs : c ≠ 92#u8) (hinc : (pos + 1#usize) = Result.ok next) :
    sf.payload.string_byte wire pos = .ok (.Ok c, next) := by
  have hsVal : c.val ≠ 92 := fun heq => hs (UScalar.eq_imp _ _ heq)
  simp [sf.payload.string_byte, h, printable_visible, hvis, hq, hsVal, hinc]

theorem string_byte_escaped (wire : Slice U8) (pos mid next : Usize) (e : U8)
    (h : sf.byte wire pos = .ok 92#u8) (hinc1 : (pos + 1#usize) = Result.ok mid)
    (hm : sf.byte wire mid = .ok e) (he : e = 34#u8 ∨ e = 92#u8)
    (hinc2 : (mid + 1#usize) = Result.ok next) :
    sf.payload.string_byte wire pos = .ok (.Ok e, next) := by
  simp [sf.payload.string_byte, h, printable_eq, hinc1, hm, he, hinc2]

theorem string_byte_bad_escape (wire : Slice U8) (pos mid : Usize) (e : U8)
    (h : sf.byte wire pos = .ok 92#u8) (hinc1 : (pos + 1#usize) = Result.ok mid)
    (hm : sf.byte wire mid = .ok e) (hq : e ≠ 34#u8) (hs : e ≠ 92#u8) :
    sf.payload.string_byte wire pos = .ok (.Err .Syntax, mid) := by
  simp [sf.payload.string_byte, h, printable_eq, hinc1, hm, hq, hs]

private theorem advance_string (input : Slice U8) (pos : Usize) (c : U8) (more : List U8)
    (suffix : input.val.drop pos.val = c :: more) :
    ∃ next : Usize, (pos + 1#usize) = Aeneas.Std.Result.ok next ∧ next.val = pos.val + 1 ∧
      input.val.drop next.val = more ∧ next.val ≤ input.val.length := by
  have inside : pos.val < input.val.length := by
    by_contra! past
    simp [List.drop_eq_nil_of_le past] at suffix
  have cap := Slice.length_ineq input
  obtain ⟨next, step, position⟩ := returns
    (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have nextVal : next.val = pos.val + 1 := position
  refine ⟨next, step, nextVal, ?_, by omega⟩
  rw [nextVal]
  exact (List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans suffix)).2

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

private theorem residual_syntax (α : Type) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame sf.Error) (.Err .Syntax) = .ok (.Err .Syntax) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      α (core.convert.FromSame sf.Error) .Syntax .Syntax rfl)
  exact run

/-- The closure and the unconsumed input of a successful String body scan. -/
private def StringResult (input : Slice U8) (start stop : Usize)
    (parsed : Option (List Char × List Char)) (result : core.result.Result sf.Span sf.Error) :
    Prop :=
  match parsed with
  | none => result = .Err .Syntax
  | some (_, tail) =>
    ∃ finish : Usize, result = .Ok ⟨start, finish⟩ ∧ start.val ≤ finish.val ∧
      finish.val + 1 = stop.val ∧
      stop.val ≤ input.val.length ∧ (input.val.drop stop.val).map charOf = tail

/-- Continue exactly when the translated loop reads a String body byte or
    escape. Closing quotes and malformed input both stop the loop. -/
def stringScanStep (input : Slice U8) (pos : Usize) (_ : Unit) :
    Result (Option (Usize × Unit)) := do
  let c ← sf.byte input pos
  if c = 34#u8 then .ok none
  else
    let (read, next) ← sf.payload.string_byte input pos
    match read with
    | .Err _ => .ok none
    | .Ok _ => .ok (some (next, ()))

private theorem string_loop_refines (input : Slice U8) (used start pos : Usize)
    (fuel : Nat) (remaining : List U8) (suffix : input.val.drop pos.val = remaining)
    (length : remaining.length ≤ fuel) (forward : start.val ≤ pos.val)
    (bounded : pos.val ≤ input.val.length) :
    ∃ result stop, sf.payload.Reader.string_loop pos used input start = .ok (result, stop) ∧
      pos.val ≤ stop.val ∧ stop.val ≤ input.val.length ∧
      StringResult input start stop (StructuredFields.parseString (remaining.map charOf)) result ∧
      ∃ work, ScanWork (stringScanStep input) stop pos () work := by
  induction fuel using Nat.strongRecOn generalizing pos remaining with
  | ind fuel ih =>
      cases remaining with
      | nil =>
        refine ⟨.Err .Syntax, pos, ?_, Nat.le_refl _, bounded, rfl, 1, .done ?_ (Nat.le_refl _)⟩
        · rw [sf.payload.Reader.string_loop]
          simp [peek_from_drop, sf.payload.string_byte, byte_from_drop, suffix,
            printable_eq, bind_ok, branch_syntax, residual_syntax]
        · simp [stringScanStep, sf.payload.string_byte, byte_from_drop, suffix, printable_eq, bind_ok]
      | cons c rest =>
        have positive : 0 < fuel := by simp at length; omega
        have peek := byte_from_drop input pos
        simp only [suffix, List.head?_cons, Option.getD_some] at peek
        have cls := quoted_classifiers c
        by_cases quote : c = 34#u8
        · subst c
          obtain ⟨stop, inc, stopVal, drop, bound⟩ := advance_string input pos 34#u8 rest suffix
          refine ⟨.Ok ⟨start, pos⟩, stop, ?_, by omega, bound,
            ⟨pos, rfl, forward, stopVal.symm, bound, ?_⟩, 1, .done ?_ (by omega)⟩
          · rw [sf.payload.Reader.string_loop]
            simp [peek_eq, peek, bind_ok, inc]
          · simpa [charOf, StructuredFields.parseString] using congrArg (List.map charOf) drop
          · simp [stringScanStep, peek, bind_ok]
        · have quoteVal : c.val ≠ 34 := by
            intro eq
            apply quote
            apply UScalar.eq_imp
            exact eq
          have charQuote : charOf c ≠ '"' := fun h => quote (cls.1.mp h)
          by_cases escape : c = 92#u8
          · subst c
            obtain ⟨next, inc, nextVal, dropNext, nextBound⟩ := advance_string input pos 92#u8 rest suffix
            have nextPeek := byte_from_drop input next
            rw [dropNext] at nextPeek
            cases rest with
            | nil =>
              refine ⟨.Err .Syntax, next, ?_, by omega, nextBound, rfl, 1, .done ?_ (by omega)⟩
              · rw [sf.payload.Reader.string_loop]
                simp [peek_eq, peek, bind_ok, sf.payload.string_byte, printable_eq,
                  inc, nextPeek, branch_syntax, residual_syntax]
              · simp [stringScanStep, peek, bind_ok, sf.payload.string_byte, printable_eq, inc, nextPeek]
            | cons escaped tail =>
              have escapedCls := quoted_classifiers escaped
              by_cases valid : escaped = 34#u8 ∨ escaped = 92#u8
              · obtain ⟨after, incAgain, afterVal, dropAfter, afterBound⟩ :=
                  advance_string input next escaped tail dropNext
                obtain ⟨result, stop, run, stopForward, stopBound, checked, work, trace⟩ :=
                  ih (fuel - 1) (by omega) after tail dropAfter (by simp at length; omega) (by omega) afterBound
                refine ⟨result, stop, ?_, by omega, stopBound, ?_, work + 1, .more ?_ (by omega) trace⟩
                · rw [sf.payload.Reader.string_loop]
                  simp [peek_eq, peek, bind_ok, sf.payload.string_byte, printable_eq,
                    inc, nextPeek, valid, incAgain, branch_ok, run]
                · rcases valid with rfl | rfl <;>
                    cases parsed : StructuredFields.parseString (tail.map charOf) <;>
                    simpa [charOf, StructuredFields.parseString, parsed, StringResult] using checked
                · simp [stringScanStep, peek, bind_ok, sf.payload.string_byte, printable_eq,
                    inc, nextPeek, valid, incAgain]
              · have noQuote : charOf escaped ≠ '"' := fun h => valid (.inl (escapedCls.1.mp h))
                have noEscape : charOf escaped ≠ '\\' := fun h => valid (.inr (escapedCls.2.1.mp h))
                refine ⟨.Err .Syntax, next, ?_, by omega, nextBound, ?_, 1, .done ?_ (by omega)⟩
                · rw [sf.payload.Reader.string_loop]
                  simp [peek_eq, peek, bind_ok, sf.payload.string_byte, printable_eq,
                    inc, nextPeek, valid, branch_syntax, residual_syntax]
                · change StringResult input start next
                    (StructuredFields.parseString (charOf 92#u8 :: charOf escaped :: tail.map charOf)) _
                  have slash : charOf 92#u8 = '\\' := rfl
                  simp [slash, StructuredFields.parseString.eq_2, noQuote, noEscape, StringResult]
                · simp [stringScanStep, peek, bind_ok, sf.payload.string_byte, printable_eq,
                    inc, nextPeek, valid]
          · have escapeVal : c.val ≠ 92 := by
              intro eq
              apply escape
              apply UScalar.eq_imp
              exact eq
            have charEscape : charOf c ≠ '\\' := fun h => escape (cls.2.1.mp h)
            cases visible : StructuredFields.visible (charOf c) with
            | false =>
              refine ⟨.Err .Syntax, pos, ?_, Nat.le_refl _, bounded, ?_, 1, .done ?_ (Nat.le_refl _)⟩
              · rw [sf.payload.Reader.string_loop]
                simp [peek_eq, peek, bind_ok, quoteVal, sf.payload.string_byte, cls.2.2,
                  visible, branch_syntax, residual_syntax]
              · rw [List.map_cons, StructuredFields.parseString.eq_4]
                · simp [visible, StringResult]
                · exact charQuote
                · simp [charEscape]
                · simp [charEscape]
              · simp [stringScanStep, peek, bind_ok, quote, sf.payload.string_byte, cls.2.2, visible]
            | true =>
              obtain ⟨next, inc, nextVal, dropNext, nextBound⟩ := advance_string input pos c rest suffix
              obtain ⟨result, stop, run, stopForward, stopBound, checked, work, trace⟩ :=
                ih (fuel - 1) (by omega) next rest dropNext (by simp at length; omega) (by omega) nextBound
              refine ⟨result, stop, ?_, by omega, stopBound, ?_, work + 1, .more ?_ (by omega) trace⟩
              · rw [sf.payload.Reader.string_loop]
                simp [peek_eq, peek, bind_ok, quoteVal, sf.payload.string_byte, cls.2.2,
                  visible, inc, escapeVal, branch_ok, run]
              · rw [List.map_cons, StructuredFields.parseString.eq_4]
                · cases parsed : StructuredFields.parseString (rest.map charOf) <;>
                    simpa [visible, parsed, StringResult] using checked
                · exact charQuote
                · simp [charEscape]
                · simp [charEscape]
              · simp [stringScanStep, peek, bind_ok, quote, sf.payload.string_byte,
                  cls.2.2, visible, inc, escapeVal]

/-- String body loop visits are bounded by the cursor advance plus one on
    success and on malformed or truncated escapes. -/
theorem string_loop_work (input : Slice U8) (used start pos : Usize)
    (forward : start.val ≤ pos.val) (bounded : pos.val ≤ input.val.length) :
    ∃ result stop work, sf.payload.Reader.string_loop pos used input start = .ok (result, stop) ∧
      stop.val ≤ input.val.length ∧ ScanWork (stringScanStep input) stop pos () work ∧
      work ≤ stop.val - pos.val + 1 := by
  obtain ⟨result, stop, run, _, bound, _, work, trace⟩ :=
    string_loop_refines input used start pos _ _ rfl (Nat.le_refl _) forward bounded
  exact ⟨result, stop, work, run, bound, trace, (scan_work_bound trace).2⟩

private theorem bare_quoted (reader : sf.Reader) (input : Slice U8)
    (opening : sf.byte input reader.at = .ok 34#u8) :
    sf.Reader.bare reader input = (do
      let (r, next) ← sf.payload.Reader.string reader input
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue span => .ok (.Ok (.String span), next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          sf.Bare (core.convert.FromSame sf.Error) residual
        .ok (err, next)) :=
  bare_dispatch_string input reader (by rw [peek_eq]; exact opening)

/-- The translated String body scan reached after the opening quote. -/
def StringScanRun (input : Slice U8) (reader next : sf.Reader) (work : Nat) : Prop :=
  ∃ start result,
    sf.Reader.take reader input 34#u8 = .ok (.Ok (), {reader with «at» := start}) ∧
    start.val = reader.at.val + 1 ∧
    sf.payload.Reader.string_loop start reader.used input start = .ok (result, next.at) ∧
    ScanWork (stringScanStep input) next.at start () work

theorem string_scan_run_bound (trace : StringScanRun input reader next work) :
    work ≤ next.at.val - reader.at.val + 1 := by
  obtain ⟨start, result, _, advance, _, run⟩ := trace
  obtain ⟨_, bound⟩ := scan_work_bound run
  omega

/-- On a quoted input, String scanning advances within the input on both
    success and syntax failure and preserves the arena cursor. -/
theorem string_refines_with_work (reader : sf.Reader) (input : Slice U8) (body : List U8)
    (opening : input.val.drop reader.at.val = 34#u8 :: body) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧ next.used = reader.used ∧
      reader.at.val < next.at.val ∧ next.at.val ≤ input.val.length ∧
      (∃ work, StringScanRun input reader next work) ∧
      match StructuredFields.parseString (body.map charOf) with
      | none => result = .Err .Syntax
      | some (value, tail) =>
        ∃ start finish : Usize, result = .Ok (.String ⟨start, finish⟩) ∧
          start.val = reader.at.val + 1 ∧ start.val ≤ finish.val ∧ finish.val + 1 = next.at.val ∧
          next.at.val ≤ input.val.length ∧ (input.val.drop next.at.val).map charOf = tail ∧
          value.length ≤ finish.val - start.val := by
  obtain ⟨start, inc, startVal, drop, bound⟩ := advance_string input reader.at 34#u8 body opening
  have peek := byte_from_drop input reader.at
  simp only [opening, List.head?_cons, Option.getD_some] at peek
  have index : input.val[reader.at.val]? = some 34#u8 := by
    simpa [List.head?_eq_getElem?, List.getElem?_drop] using congrArg List.head? opening
  obtain ⟨inside, first⟩ := List.getElem?_eq_some_iff.mp index
  have atBound : ¬reader.at ≥ Slice.len input := by
    rw [show reader.at ≥ Slice.len input ↔ (Slice.len input).val ≤ reader.at.val from
      UScalar.le_equiv _ _]
    simpa using inside
  have take : sf.Reader.take reader input 34#u8 = .ok (.Ok (), { reader with «at» := start }) := by
    have tref := take_refines reader input 34#u8
    rw [opening] at tref; simp only [ite_true] at tref
    obtain ⟨n, hrun, hnval, _, _⟩ := tref
    have hns : n = start := UScalar.eq_imp _ _ (by omega)
    rwa [hns] at hrun
  obtain ⟨result, stop, run, stopForward, stopBound, checked, work, trace⟩ :=
    string_loop_refines input reader.used start start body.length body drop (Nat.le_refl _) (Nat.le_refl _) bound
  have advances : reader.at.val < stop.val := by omega
  have read : sf.payload.Reader.string reader input = .ok (result, { reader with «at» := stop }) := by
    simp [sf.payload.Reader.string, take, branch_ok, bind_ok, run]
  have scan : StringScanRun input reader { reader with «at» := stop } work :=
    ⟨start, result, take, startVal, run, trace⟩
  cases parsed : StructuredFields.parseString (body.map charOf) with
  | none =>
    simp only [parsed, StringResult] at checked
    refine ⟨.Err .Syntax, { reader with «at» := stop }, ?_, rfl, advances, stopBound, ⟨work, scan⟩, rfl⟩
    simp [bare_quoted reader input peek, bind_ok, read, checked, branch_syntax, residual_syntax]
  | some value =>
    simp only [parsed, StringResult] at checked
    obtain ⟨finish, rfl, forward, finishVal, bounded, tail⟩ := checked
    have bodyLength : body.length = input.val.length - start.val := by
      rw [← drop, List.length_drop]
    have tailLength : value.2.length = input.val.length - stop.val := by
      rw [← tail, List.length_map, List.length_drop]
    have fits : value.1.length ≤ finish.val - start.val := by
      have count := StructuredFields.parseString_size parsed
      rw [List.length_map, bodyLength, tailLength] at count
      omega
    refine ⟨.Ok (.String ⟨start, finish⟩), { reader with «at» := stop }, ?_, rfl, advances, stopBound, ⟨work, scan⟩,
      ⟨start, finish, rfl, startVal, forward, finishVal, bounded, tail, fits⟩⟩
    simp [bare_quoted reader input peek, bind_ok, read, branch_ok]

theorem string_refines_bounded (reader : sf.Reader) (input : Slice U8) (body : List U8)
    (opening : input.val.drop reader.at.val = 34#u8 :: body) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧ next.used = reader.used ∧
      reader.at.val < next.at.val ∧ next.at.val ≤ input.val.length ∧
      match StructuredFields.parseString (body.map charOf) with
      | none => result = .Err .Syntax
      | some (value, tail) =>
        ∃ start finish : Usize, result = .Ok (.String ⟨start, finish⟩) ∧
          start.val = reader.at.val + 1 ∧ start.val ≤ finish.val ∧ finish.val + 1 = next.at.val ∧
          next.at.val ≤ input.val.length ∧ (input.val.drop next.at.val).map charOf = tail ∧
          value.length ≤ finish.val - start.val := by
  obtain ⟨result, next, run, used, forward, bound, _, correct⟩ :=
    string_refines_with_work reader input body opening
  exact ⟨result, next, run, used, forward, bound, correct⟩

/-- On the String branch, the translated Bare Item reader accepts exactly
    the RFC String prefixes, preserves the arena, and returns the bounds of
    the encoded body with the reader positioned after its closing quote.
    The RFC-decoded value fits in the encoded span's length. -/
theorem string_refines (reader : sf.Reader) (input : Slice U8) (body : List U8)
    (opening : input.val.drop reader.at.val = 34#u8 :: body) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧ next.used = reader.used ∧
      match StructuredFields.parseString (body.map charOf) with
      | none => result = .Err .Syntax
      | some (value, tail) =>
        ∃ start finish : Usize, result = .Ok (.String ⟨start, finish⟩) ∧
          start.val = reader.at.val + 1 ∧ start.val ≤ finish.val ∧ finish.val + 1 = next.at.val ∧
          next.at.val ≤ input.val.length ∧ (input.val.drop next.at.val).map charOf = tail ∧
          value.length ≤ finish.val - start.val := by
  obtain ⟨result, next, run, used, _, _, model⟩ := string_refines_bounded reader input body opening
  exact ⟨result, next, run, used, model⟩

end HttpsigInterface
