module

public import HttpsigProofs.Lemmas.Interface
public import StructuredFields
public import FictionetProtoHttpsig.Groups.sf_Reader_key_loop
public import FictionetProtoHttpsig.Groups.sf_Reader_token_loop
public import FictionetProtoHttpsig.Groups.sf_printable
public import FictionetProtoHttpsig.Groups.sf_Reader_bare
import all FictionetProtoHttpsig.Groups.sf_Reader_bare
import all FictionetProtoHttpsig.Groups.sf_Reader_key_loop
import all FictionetProtoHttpsig.Groups.sf_Reader_peek
import all FictionetProtoHttpsig.Groups.sf_Reader_token_loop
import all FictionetProtoHttpsig.Groups.sf_alpha
import all FictionetProtoHttpsig.Groups.sf_byte
import all FictionetProtoHttpsig.Groups.sf_digit
import all FictionetProtoHttpsig.Groups.sf_key_char
import all FictionetProtoHttpsig.Groups.sf_key_start
import all FictionetProtoHttpsig.Groups.sf_lower
import all FictionetProtoHttpsig.Groups.sf_printable
import all FictionetProtoHttpsig.Groups.sf_token_char
import all FictionetProtoHttpsig.Groups.sf_token_start

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- ASCII interpretation of a byte used by the RFC parser. -/
def charOf (c : U8) : Char := Char.ofNat c.val

private def lowerByte (c : U8) : Bool := (c >= 97#u8) && (c <= 122#u8)
private def alphaByte (c : U8) : Bool := lowerByte c || ((c >= 65#u8) && (c <= 90#u8))
private def digitByte (c : U8) : Bool := (c >= 48#u8) && (c <= 57#u8)
private def keyStartByte (c : U8) : Bool := lowerByte c || (c = 42#u8)
private def keyByte (c : U8) : Bool :=
  (((keyStartByte c || digitByte c) || (c = 95#u8)) || (c = 45#u8)) || (c = 46#u8)
private def tokenStartByte (c : U8) : Bool := alphaByte c || (c = 42#u8)
private def tokenByte (c : U8) : Bool :=
  (alphaByte c || digitByte c) ||
    ([33, 35, 36, 37, 38, 39, 42, 43, 45, 46, 94, 95, 96, 124, 126, 58, 47] : List Nat).contains c.val

private theorem token_byte (c : U8) : sf.token_char c = .ok (tokenByte c) := by
  unfold sf.token_char
  simp only [sf.alpha, sf.lower, sf.digit, bind_ok, tokenByte, alphaByte, lowerByte, digitByte]
  split
  · rename_i h
    rw [h, Bool.true_or]
  · rename_i h
    simp only [Bool.not_eq_true] at h
    rw [h, Bool.false_or]
    split <;> (simp_all; scalar_tac_preprocess; tauto)

/-- The four translated classifier functions agree with the RFC for every octet. -/
theorem word_classifiers (c : U8) :
    sf.key_start c = .ok (StructuredFields.keyStart (charOf c)) ∧
    sf.key_char c = .ok (StructuredFields.keyChar (charOf c)) ∧
    sf.token_start c = .ok (StructuredFields.tokenStart (charOf c)) ∧
    sf.token_char c = .ok (StructuredFields.tokenChar (charOf c)) := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256,
      keyStartByte (octet i) = StructuredFields.keyStart (charOf (octet i)) ∧
      keyByte (octet i) = StructuredFields.keyChar (charOf (octet i)) ∧
      tokenStartByte (octet i) = StructuredFields.tokenStart (charOf (octet i)) ∧
      tokenByte (octet i) = StructuredFields.tokenChar (charOf (octet i)) := by
    decide +kernel
  let i : Fin 256 := ⟨c.val, by scalar_tac⟩
  have eq : octet i = c := by
    apply UScalar.eq_imp
    simp [octet, i]
  have verified := checked i
  simp only [eq] at verified
  obtain ⟨keyStart, keyChar, tokenStart, tokenChar⟩ := verified
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← keyStart]
    simp [sf.key_start, sf.lower, keyStartByte, lowerByte, bind_ok]
  · rw [← keyChar]
    simp [sf.key_char, sf.key_start, sf.lower, sf.digit, keyByte,
      keyStartByte, digitByte, lowerByte, bind_ok]
  · rw [← tokenStart]
    simp [sf.token_start, sf.alpha, sf.lower, tokenStartByte, alphaByte, lowerByte, bind_ok]
  · rw [← tokenChar]
    exact token_byte c

/-- An in-range read returns the corresponding byte. End of input yields the
    sentinel used by the scanners. -/
theorem byte_at (input : Slice U8) (pos : Usize) :
    sf.byte input pos = .ok (input.val[pos.val]?.getD 0#u8) := by
  unfold sf.byte
  dsimp only
  split
  · rename_i h
    have bound : pos.val < input.val.length := by
      simpa using (UScalar.lt_equiv _ _).mp h
    simp [Slice.index_usize, List.getElem?_eq_getElem bound]
  · rename_i h
    have bound : input.val.length ≤ pos.val := Nat.le_of_not_lt fun lt =>
      h ((UScalar.lt_equiv _ _).mpr (by simpa))
    simp [List.getElem?_eq_none bound]

/-- A read at the cursor sees the first byte of the remaining input. -/
theorem byte_from_drop (input : Slice U8) (pos : Usize) :
    sf.byte input pos = .ok ((input.val.drop pos.val).head?.getD 0#u8) := by
  rw [byte_at, List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]

theorem peek_eq (reader : sf.Reader) (input : Slice U8) :
    sf.Reader.peek reader input = sf.byte input reader.at := by rfl

theorem peek_at (reader : sf.Reader) (input : Slice U8) :
    sf.Reader.peek reader input = .ok (input.val[reader.at.val]?.getD 0#u8) :=
  byte_at input reader.at

theorem peek_from_drop (reader : sf.Reader) (input : Slice U8) :
    sf.Reader.peek reader input = .ok ((input.val.drop reader.at.val).head?.getD 0#u8) :=
  byte_from_drop input reader.at

theorem lower_eq (c : U8) : sf.lower c = .ok ((c >= 97#u8) && (c <= 122#u8)) := by rfl

theorem digit_eq (c : U8) : sf.digit c = .ok ((c >= 48#u8) && (c <= 57#u8)) := by rfl

theorem printable_eq (c : U8) : sf.printable c = .ok ((c >= 32#u8) && (c <= 126#u8)) := by rfl

theorem printable_visible (c : U8) :
    sf.printable c = .ok (StructuredFields.visible (charOf c)) := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256,
      ((octet i >= 32#u8) && (octet i <= 126#u8)) = StructuredFields.visible (charOf (octet i)) := by
    decide +kernel
  let i : Fin 256 := ⟨c.val, by scalar_tac⟩
  have eq : octet i = c := by apply UScalar.eq_imp; simp [octet, i]
  rw [printable_eq, ← eq, checked i]

/-- One charge per loop guard, including the stopping guard at a delimiter
    or at end of input. Each continuing guard consumes exactly one octet. -/
def prefixScanWork (test : Char → Bool) : List U8 → Nat
  | [] => 1
  | c :: rest => if test (charOf c) then 1 + prefixScanWork test rest else 1

/-- The endpoint, remaining input, and cost of one complete prefix scan. -/
def PrefixScan (input : Slice U8) (test : Char → Bool) (pos : Usize) (suffix : List U8)
    (result : Result Usize) : Prop :=
  ∃ stop, result = .ok stop ∧
    stop.val = pos.val + (StructuredFields.takeWhile test (suffix.map charOf)).1.length ∧
    (input.val.drop stop.val).map charOf = (StructuredFields.takeWhile test (suffix.map charOf)).2 ∧
    prefixScanWork test suffix = stop.val - pos.val + 1 ∧
    prefixScanWork test suffix ≤ suffix.length + 1

/-- A translated prefix loop returns the RFC prefix endpoint and suffix.
    Its metered execution performs one test per consumed byte and one
    stopping test. The proof follows the translated loop equation. -/
theorem scan_prefix_with_work
    (test : Char → Bool) (loop : Usize → Result Usize) (input : Slice U8)
    (endStops : test (charOf 0#u8) = false)
    (step : ∀ pos, loop pos = (do
      let c ← sf.byte input pos
      if test (charOf c) then let next ← pos + 1#usize; loop next else .ok pos))
    (suffix : List U8) :
    ∀ pos, input.val.drop pos.val = suffix → PrefixScan input test pos suffix (loop pos) := by
  induction suffix with
  | nil =>
    intro pos dropEq
    unfold PrefixScan
    rw [step pos]
    refine ⟨pos, ?_, rfl, ?_, by simp [prefixScanWork], by simp [prefixScanWork]⟩
    · simp [byte_from_drop, dropEq, endStops, bind_ok]
    · rw [dropEq]
      rfl
  | cons c rest ih =>
    intro pos dropEq
    unfold PrefixScan
    rw [step pos]
    simp only [byte_from_drop, dropEq, List.head?_cons, Option.getD_some,
      bind_ok, List.map_cons, StructuredFields.takeWhile, prefixScanWork]
    cases matched : test (charOf c) with
    | false =>
      refine ⟨pos, rfl, rfl, ?_, by simp, by simp⟩
      rw [dropEq]
      rfl
    | true =>
      have bound : pos.val < input.val.length := by
        by_contra! empty
        simp [List.drop_eq_nil_of_le empty] at dropEq
      have cap := Slice.length_ineq input
      obtain ⟨next, inc, nextEq⟩ := returns
        (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
      have nextVal : next.val = pos.val + 1 := nextEq
      have dropNext : input.val.drop next.val = rest := by
        rw [nextVal]
        exact (List.cons.inj ((List.drop_eq_getElem_cons bound).symm.trans dropEq)).2
      obtain ⟨stop, run, stopVal, tail, count, work⟩ := ih next dropNext
      refine ⟨stop, by simp [inc, bind_ok, run], ?_, ?_, ?_, ?_⟩
      · change stop.val = pos.val + ((StructuredFields.takeWhile test (rest.map charOf)).1.length + 1)
        omega
      · simpa using tail
      · change 1 + prefixScanWork test rest = stop.val - pos.val + 1
        omega
      · change 1 + prefixScanWork test rest ≤ rest.length + 1 + 1
        omega

private theorem scan_suffix
    (test : Char → Bool) (check : U8 → Result Bool) (loop : Usize → Result Usize)
    (input : Slice U8) (used : Usize)
    (classify : ∀ c, check c = .ok (test (charOf c)))
    (endStops : test (charOf 0#u8) = false)
    (step : ∀ pos, loop pos = (do
      let c ← sf.Reader.peek ⟨pos, used⟩ input
      let matched ← check c
      if matched then let next ← pos + 1#usize; loop next else .ok pos))
    (suffix : List U8) (pos : Usize) (dropEq : input.val.drop pos.val = suffix) :
    PrefixScan input test pos suffix (loop pos) := by
  have equation (cursor : Usize) := step cursor
  simp only [sf.Reader.peek, classify, bind_ok] at equation
  exact scan_prefix_with_work test loop input endStops equation suffix pos dropEq

theorem key_loop_work (input : Slice U8) (reader : sf.Reader) :
    PrefixScan input StructuredFields.keyChar reader.at (input.val.drop reader.at.val)
      (sf.Reader.key_loop reader.at reader.used input) :=
  scan_suffix _ sf.key_char (fun pos => sf.Reader.key_loop pos reader.used input)
    input reader.used (fun c => (word_classifiers c).2.1) (by decide)
    (fun pos => by rw [sf.Reader.key_loop]) _ reader.at rfl

theorem token_loop_work (input : Slice U8) (reader : sf.Reader) :
    PrefixScan input StructuredFields.tokenChar reader.at (input.val.drop reader.at.val)
      (sf.Reader.token_loop reader.at reader.used input) :=
  scan_suffix _ sf.token_char (fun pos => sf.Reader.token_loop pos reader.used input)
    input reader.used (fun c => (word_classifiers c).2.2.2) (by decide)
    (fun pos => by rw [sf.Reader.token_loop]) _ reader.at rfl

abbrev TokenBranch (c : U8) : Prop :=
  c.val ∉ ([34, 37, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 63, 64] : List Nat)

theorem token_dispatch (input : Slice U8) (reader : sf.Reader) (c : U8)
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

theorem bare_dispatch_number (input : Slice U8) (reader : sf.Reader) (c : U8)
    (peek : sf.Reader.peek reader input = .ok c)
    (hc : charOf c = '-' ∨ StructuredFields.digits (charOf c) = true) :
    sf.Reader.bare reader input = sf.Reader.number reader input := by
  have hmem : c = 45#u8 ∨ c = 48#u8 ∨ c = 49#u8 ∨ c = 50#u8 ∨ c = 51#u8 ∨
      c = 52#u8 ∨ c = 53#u8 ∨ c = 54#u8 ∨ c = 55#u8 ∨ c = 56#u8 ∨ c = 57#u8 := by
    let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
    have checked : ∀ i : Fin 256,
        (charOf (octet i) = '-' ∨ StructuredFields.digits (charOf (octet i)) = true) →
        octet i = 45#u8 ∨ octet i = 48#u8 ∨ octet i = 49#u8 ∨ octet i = 50#u8 ∨ octet i = 51#u8 ∨
        octet i = 52#u8 ∨ octet i = 53#u8 ∨ octet i = 54#u8 ∨ octet i = 55#u8 ∨ octet i = 56#u8 ∨
        octet i = 57#u8 := by decide +kernel
    let i : Fin 256 := ⟨c.val, by scalar_tac⟩
    have eq : octet i = c := by apply UScalar.eq_imp; simp [octet, i]
    rw [← eq] at hc ⊢; exact checked i hc
  simp only [sf.Reader.bare, peek, bind_ok]
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem bare_dispatch_string (input : Slice U8) (reader : sf.Reader)
    (peek : sf.Reader.peek reader input = .ok 34#u8) :
    sf.Reader.bare reader input = (do
      let (r, next) ← sf.payload.Reader.string reader input
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue span => Result.ok (.Ok (.String span), next)
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          sf.Bare (core.convert.FromSame sf.Error) residual
        .ok (error, next)) := by
  simp only [sf.Reader.bare, peek, bind_ok]; rfl

theorem bare_dispatch_bytes (input : Slice U8) (reader : sf.Reader)
    (peek : sf.Reader.peek reader input = .ok 58#u8) :
    sf.Reader.bare reader input = (do
      let (r, next) ← sf.payload.Reader.bytes reader input
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue span => Result.ok (.Ok (.Bytes span), next)
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          sf.Bare (core.convert.FromSame sf.Error) residual
        .ok (error, next)) := by
  simp only [sf.Reader.bare, peek, bind_ok]; rfl

theorem bare_dispatch_boolean (input : Slice U8) (reader : sf.Reader)
    (peek : sf.Reader.peek reader input = .ok 63#u8) :
    sf.Reader.bare reader input = sf.Reader.boolean reader input := by
  simp only [sf.Reader.bare, peek, bind_ok]; rfl

theorem bare_dispatch_date (input : Slice U8) (reader : sf.Reader)
    (peek : sf.Reader.peek reader input = .ok 64#u8) :
    sf.Reader.bare reader input = sf.Reader.date reader input := by
  simp only [sf.Reader.bare, peek, bind_ok]; rfl

theorem bare_dispatch_display (input : Slice U8) (reader : sf.Reader)
    (peek : sf.Reader.peek reader input = .ok 37#u8) :
    sf.Reader.bare reader input = (do
      let (r, next) ← sf.payload.Reader.display reader input
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue span => Result.ok (.Ok (.Display span), next)
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          sf.Bare (core.convert.FromSame sf.Error) residual
        .ok (error, next)) := by
  simp only [sf.Reader.bare, peek, bind_ok]; rfl

theorem bare_byte_cases (c : U8) :
    c = 34#u8 ∨ c = 37#u8 ∨ c = 58#u8 ∨ c = 63#u8 ∨ c = 64#u8 ∨
    (charOf c = '-' ∨ StructuredFields.digits (charOf c) = true) ∨ TokenBranch c := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256,
      octet i = 34#u8 ∨ octet i = 37#u8 ∨ octet i = 58#u8 ∨ octet i = 63#u8 ∨ octet i = 64#u8 ∨
      (charOf (octet i) = '-' ∨ StructuredFields.digits (charOf (octet i)) = true) ∨
      TokenBranch (octet i) := by decide +kernel
  let i : Fin 256 := ⟨c.val, by scalar_tac⟩
  have eq : octet i = c := by apply UScalar.eq_imp; simp [octet, i]
  rw [← eq]; exact checked i

theorem bare_branches (c : U8) :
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

/-- A charge for each loop visit, following the scanner's translated guard
    and body. Continuing visits must consume input. A stopping visit may
    leave the cursor in place or advance it before returning. -/
inductive ScanWork {State : Type} (step : Usize → State → Result (Option (Usize × State)))
    (stop : Usize) : Usize → State → Nat → Prop where
  | done {pos : Usize} {state : State}
      (halt : step pos state = .ok none) (forward : pos.val ≤ stop.val) :
    ScanWork step stop pos state 1
  | more {pos next : Usize} {state state' : State} {work : Nat}
      (resume : step pos state = .ok (some (next, state')))
      (forward : pos.val < next.val) (rest : ScanWork step stop next state' work) :
    ScanWork step stop pos state (work + 1)

theorem scan_work_bound {State : Type} {step : Usize → State → Result (Option (Usize × State))}
    {stop pos : Usize} {state : State} {work : Nat}
    (run : ScanWork step stop pos state work) : pos.val ≤ stop.val ∧ work ≤ stop.val - pos.val + 1 := by
  induction run with
  | done _ forward => omega
  | more _ forward _ ih => obtain ⟨_, _⟩ := ih; omega

/-- The Rust transition returns exactly the slice extent prescribed by the
    RFC recognizer. A rejected word leaves the reader untouched. -/
def ReadsWord (start rest : Char → Bool) (reader : sf.Reader) (input : Slice U8)
    (result : Result (core.result.Result sf.Span sf.Error × sf.Reader)) : Prop :=
  match StructuredFields.word start rest ((input.val.drop reader.at.val).map charOf) with
  | none => result = .ok (.Err .Syntax, reader)
  | some (word, _) =>
    ∃ stop, result = .ok (.Ok ⟨reader.at, stop⟩, { reader with «at» := stop }) ∧
      stop.val = reader.at.val + word.length

private theorem word_refines
    (start rest : Char → Bool) (check : U8 → Result Bool) (loop : Usize → Result Usize)
    (reader : sf.Reader) (input : Slice U8)
    (classify : ∀ c, check c = .ok (start (charOf c)))
    (eof : start (charOf 0#u8) = false)
    (startRest : ∀ c, start c = true → rest c = true)
    (scan : ∀ suffix, input.val.drop reader.at.val = suffix →
      ∃ stop, loop reader.at = .ok stop ∧
        stop.val = reader.at.val + (StructuredFields.takeWhile rest (suffix.map charOf)).1.length) :
    ReadsWord start rest reader input (do
      let c ← sf.Reader.peek reader input
      let accepted ← check c
      if accepted then
        let stop ← loop reader.at
        .ok (.Ok ⟨reader.at, stop⟩, { reader with «at» := stop })
      else .ok (.Err .Syntax, reader)) := by
  unfold ReadsWord
  rw [sf.Reader.peek, byte_from_drop]
  generalize dropEq : input.val.drop reader.at.val = suffix
  cases suffix with
  | nil => simp [StructuredFields.word, classify, eof, bind_ok]
  | cons c more =>
    cases accepted : start (charOf c) with
    | false => simp [StructuredFields.word, classify, accepted, bind_ok]
    | true =>
      have valid := startRest (charOf c) accepted
      obtain ⟨stop, run, stopVal⟩ := scan (c :: more) dropEq
      cases bodyEq : StructuredFields.takeWhile rest (more.map charOf) with
      | mk body remaining =>
        simpa [StructuredFields.word, StructuredFields.takeWhile, classify,
          accepted, bind_ok, run, bodyEq, valid] using stopVal

/-- Keys accepted by the translated reader are exactly the RFC Key prefixes. -/
theorem key_refines (reader : sf.Reader) (input : Slice U8) :
    ReadsWord StructuredFields.keyStart StructuredFields.keyChar reader input
      (sf.Reader.key reader input) := by
  unfold sf.Reader.key
  refine word_refines _ _ sf.key_start (fun pos => sf.Reader.key_loop pos reader.used input) _ _
    (fun c => (word_classifiers c).1)
    (by decide)
    (by intro c h; simp [StructuredFields.keyChar, h]) ?_
  intro suffix eq
  have scan := key_loop_work input reader
  rw [eq] at scan
  obtain ⟨stop, run, position, _, _, _⟩ := scan
  exact ⟨stop, run, position⟩

/-- Tokens accepted by the translated reader are exactly the RFC Token prefixes. -/
theorem token_refines (reader : sf.Reader) (input : Slice U8) :
    ReadsWord StructuredFields.tokenStart StructuredFields.tokenChar reader input
      (sf.Reader.token reader input) := by
  unfold sf.Reader.token
  refine word_refines _ _ sf.token_start (fun pos => sf.Reader.token_loop pos reader.used input) _ _
    (fun c => (word_classifiers c).2.2.1)
    (by decide)
    (by
      intro c h
      simp only [StructuredFields.tokenStart, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with alpha | rfl
      · simp [StructuredFields.tokenChar, alpha]
      · decide) ?_
  intro suffix eq
  have scan := token_loop_work input reader
  rw [eq] at scan
  obtain ⟨stop, run, position, _, _, _⟩ := scan
  exact ⟨stop, run, position⟩

/-- A successfully recognized word and its suffix reconstruct the original input. -/
theorem word_parts (start rest : Char → Bool) {input value suffix : List Char}
    (read : StructuredFields.word start rest input = some (value, suffix)) :
    input = value ++ suffix := by
  cases input with
  | nil => simp [StructuredFields.word] at read
  | cons c more =>
    cases accepted : start c with
    | false => simp [StructuredFields.word, accepted] at read
    | true =>
      have parts := StructuredFields.scan_reconstruct (StructuredFields.takeWhile_sound rest more)
      simp [StructuredFields.word, accepted] at read
      rw [← read.1, ← read.2]
      exact congrArg (c :: ·) parts

/-- Successful word reads return the exact RFC word as an in-bounds, nonempty
    span of the input, advance to its end, and preserve arena usage. -/
theorem word_span (start rest : Char → Bool) (reader : sf.Reader) (input : Slice U8)
    {result span next} (refines : ReadsWord start rest reader input result)
    (success : result = .ok (.Ok span, next)) :
    ∃ value suffix,
      StructuredFields.word start rest ((input.val.drop reader.at.val).map charOf) =
        some (value, suffix) ∧
      span.start = reader.at ∧ span.start.val < span.end.val ∧ span.end.val ≤ input.val.length ∧
      next.at = span.end ∧ next.used = reader.used ∧
      ((input.val.drop span.start.val).take (span.end.val - span.start.val)).map charOf = value := by
  unfold ReadsWord at refines
  split at refines
  · rename_i h
    rw [refines] at success
    simp at success
  · rename_i value suffix read
    obtain ⟨stop, run, stopVal⟩ := refines
    rw [run] at success
    simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at success
    obtain ⟨rfl, rfl⟩ := success
    have parts := word_parts start rest read
    have consumed := StructuredFields.word_progress read
    have lengths := congrArg List.length parts
    simp only [List.length_map, List.length_drop, List.length_append] at consumed lengths
    refine ⟨value, suffix, read, rfl, ?_, ?_, rfl, rfl, ?_⟩
    · change reader.at.val < stop.val
      omega
    · change stop.val ≤ input.val.length
      omega
    · change ((input.val.drop reader.at.val).take (stop.val - reader.at.val)).map charOf = value
      rw [List.map_take, parts, show stop.val - reader.at.val = value.length by omega]
      simp

end HttpsigInterface
