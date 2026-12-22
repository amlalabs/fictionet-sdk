module

public import HttpsigProofs.Lemmas.Lexical
public import FictionetProtoHttpsig.Groups.sf_Reader_ows_loop
import all FictionetProtoHttpsig.Groups.sf_Reader
import all FictionetProtoHttpsig.Groups.sf_Reader_ows_loop
import all FictionetProtoHttpsig.Groups.sf_Reader_peek
import all FictionetProtoHttpsig.Groups.sf_Reader_spaces_loop
public import FictionetProtoHttpsig.Groups.sf_Reader_spaces_loop
import all FictionetProtoHttpsig.Groups.sf_Bare_Insts_CoreCmpPartialEqBare_eq
import all FictionetProtoHttpsig.Groups.sf_Error_Insts_CoreCmpPartialEqError_eq
import all FictionetProtoHttpsig.Groups.sf_FieldKind_Insts_CoreCmpPartialEqFieldKind_eq
import all FictionetProtoHttpsig.Groups.sf_Node_Insts_CoreCmpPartialEqNode_eq
import all FictionetProtoHttpsig.Groups.sf_Span_Insts_CoreCmpPartialEqSpan_eq
import all FictionetProtoHttpsig.Groups.sf_Truth_Insts_CoreCmpPartialEqTruth_eq
import all FictionetProtoHttpsig.Groups.sf_Value_Insts_CoreCmpPartialEqValue_eq
import all FictionetProtoHttpsig.Groups.signature_Error_Insts_CoreCmpPartialEqError_eq

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem space_classifiers (c : U8) :
    (decide (c = 32#u8) = StructuredFields.sp (charOf c)) ∧
    ((decide (c = 32#u8) || decide (c = 9#u8)) = StructuredFields.ows (charOf c)) := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256,
      (decide (octet i = 32#u8) = StructuredFields.sp (charOf (octet i))) ∧
      ((decide (octet i = 32#u8) || decide (octet i = 9#u8)) =
        StructuredFields.ows (charOf (octet i))) := by decide +kernel
  let i : Fin 256 := ⟨c.val, by scalar_tac⟩
  have eq : octet i = c := by
    apply UScalar.eq_imp
    simp [octet, i]
  simpa only [eq] using checked i

/-- Consume one known input octet without overflowing the machine cursor. -/
theorem advance_input (input : Slice U8) (pos : Usize) (first : U8) (rest : List U8)
    (remaining : input.val.drop pos.val = first :: rest) :
    ∃ next : Usize, (pos + 1#usize) = Aeneas.Std.Result.ok next ∧
      next.val = pos.val + 1 ∧ next.val ≤ input.val.length ∧
      input.val.drop next.val = rest := by
  have inside : pos.val < input.val.length := by
    by_contra! past
    simp [List.drop_eq_nil_of_le past] at remaining
  have capacity := Slice.length_ineq input
  obtain ⟨next, inc, nextEq⟩ := returns
    (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have nextVal : next.val = pos.val + 1 := nextEq
  refine ⟨next, inc, nextVal, by omega, ?_⟩
  rw [nextVal]
  exact (List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans remaining)).2

private theorem scan_whitespace (test : Char → Bool) (loop : sf.Reader → Result sf.Reader)
    (input : Slice U8) (eof : test (charOf 0#u8) = false)
    (step : ∀ reader, loop reader = (do
      let c ← sf.Reader.peek reader input
      if test (charOf c) then
        let next ← reader.at + 1#usize
        loop { reader with «at» := next }
      else .ok reader))
    (remaining : List U8) :
    ∀ reader : sf.Reader, reader.at.val ≤ input.val.length →
      input.val.drop reader.at.val = remaining →
      ∃ next, loop reader = .ok next ∧ next.used = reader.used ∧
        reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
        (input.val.drop next.at.val).map charOf = (remaining.map charOf).dropWhile test ∧
        prefixScanWork test remaining = next.at.val - reader.at.val + 1 := by
  induction remaining with
  | nil =>
    intro reader bounded suffix
    exact ⟨reader, by rw [step]; simp [sf.Reader.peek, byte_from_drop, suffix, eof, bind_ok],
      rfl, Nat.le_refl _, bounded, by rw [suffix]; rfl, by simp [prefixScanWork]⟩
  | cons c rest ih =>
    intro reader bounded suffix
    have peek := byte_from_drop input reader.at
    simp only [suffix, List.head?_cons, Option.getD_some] at peek
    cases matched : test (charOf c) with
    | false =>
      refine ⟨reader, ?_, rfl, Nat.le_refl _, bounded, ?_, by simp [prefixScanWork, matched]⟩
      · rw [step]
        simp [sf.Reader.peek, peek, bind_ok, matched]
      · simp [suffix, matched]
    | true =>
      obtain ⟨pos, advanceOne, posEq, posBound, dropNext⟩ := advance_input input reader.at c rest suffix
      obtain ⟨next, run, used, forward, bound, tail, work⟩ :=
        ih { reader with «at» := pos } posBound dropNext
      change pos.val ≤ next.at.val at forward
      refine ⟨next, ?_, used, by omega, bound, ?_, ?_⟩
      · rw [step]
        simp [sf.Reader.peek, peek, bind_ok, matched, advanceOne, run]
      · simpa [List.dropWhile, matched] using tail
      · simp only [prefixScanWork, matched, ite_true]
        change prefixScanWork test rest = next.at.val - pos.val + 1 at work
        omega

private theorem whitespace_cursor (reader next : sf.Reader) (input : Slice U8) (test : Char → Bool)
    (initial : reader.at.val ≤ input.val.length) (bounded : next.at.val ≤ input.val.length)
    (tail : (input.val.drop next.at.val).map charOf =
      ((input.val.drop reader.at.val).map charOf).dropWhile test) :
    next.at.val = reader.at.val + ((input.val.drop reader.at.val).map charOf).length -
      (((input.val.drop reader.at.val).map charOf).dropWhile test).length := by
  have length := congrArg List.length tail
  simp only [List.length_map, List.length_drop] at length ⊢
  omega

/-- One translated SP guard per consumed byte and one stopping guard. -/
theorem spaces_refines_with_work (reader : sf.Reader) (input : Slice U8)
    (bounded : reader.at.val ≤ input.val.length) :
    let chars := (input.val.drop reader.at.val).map charOf
    let rest := chars.dropWhile StructuredFields.sp
    ∃ next, sf.Reader.spaces reader input = .ok next ∧ next.used = reader.used ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      next.at.val = reader.at.val + chars.length - rest.length ∧
      (input.val.drop next.at.val).map charOf = rest ∧
      prefixScanWork StructuredFields.sp (input.val.drop reader.at.val) = next.at.val - reader.at.val + 1 := by
  have step (self : sf.Reader) : sf.Reader.spaces self input = (do
      let c ← sf.Reader.peek self input
      if StructuredFields.sp (charOf c) then
        let next ← self.at + 1#usize
        sf.Reader.spaces { self with «at» := next } input
      else .ok self) := by
    rw [sf.Reader.spaces, sf.Reader.spaces_loop]
    congr 1
    funext c
    rw [← (space_classifiers c).1]
    simp
  obtain ⟨next, run, used, forward, bound, tail, work⟩ :=
    scan_whitespace StructuredFields.sp (fun r => sf.Reader.spaces r input) input
      (by decide) step _ reader bounded rfl
  exact ⟨next, run, used, forward, bound, whitespace_cursor reader next input _ bounded bound tail, tail, work⟩

/-- One translated OWS guard per consumed byte and one stopping guard. -/
theorem ows_refines_with_work (reader : sf.Reader) (input : Slice U8)
    (bounded : reader.at.val ≤ input.val.length) :
    let chars := (input.val.drop reader.at.val).map charOf
    let rest := chars.dropWhile StructuredFields.ows
    ∃ next, sf.Reader.ows reader input = .ok next ∧ next.used = reader.used ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      next.at.val = reader.at.val + chars.length - rest.length ∧
      (input.val.drop next.at.val).map charOf = rest ∧
      prefixScanWork StructuredFields.ows (input.val.drop reader.at.val) = next.at.val - reader.at.val + 1 := by
  have step (self : sf.Reader) : sf.Reader.ows self input = (do
      let c ← sf.Reader.peek self input
      if StructuredFields.ows (charOf c) then
        let next ← self.at + 1#usize
        sf.Reader.ows { self with «at» := next } input
      else .ok self) := by
    rw [sf.Reader.ows]
    congr 1
    funext c
    rw [sf.Reader.ows_loop, ← (space_classifiers c).2]
    rfl
  obtain ⟨next, run, used, forward, bound, tail, work⟩ :=
    scan_whitespace StructuredFields.ows (fun r => sf.Reader.ows r input) input
      (by decide) step _ reader bounded rfl
  exact ⟨next, run, used, forward, bound, whitespace_cursor reader next input _ bounded bound tail, tail, work⟩

/-- The translated SP scan consumes the maximal RFC SP prefix, with an
    in-bounds cursor and unchanged arena usage. -/
theorem spaces_refines (reader : sf.Reader) (input : Slice U8)
    (bounded : reader.at.val ≤ input.val.length) :
    let chars := (input.val.drop reader.at.val).map charOf
    let rest := chars.dropWhile StructuredFields.sp
    ∃ next, sf.Reader.spaces reader input = .ok next ∧ next.used = reader.used ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      next.at.val = reader.at.val + chars.length - rest.length ∧
      (input.val.drop next.at.val).map charOf = rest := by
  obtain ⟨next, run, used, forward, bound, cursor, tail, _⟩ := spaces_refines_with_work reader input bounded
  exact ⟨next, run, used, forward, bound, cursor, tail⟩

/-- The translated OWS scan consumes the maximal RFC SP or HTAB prefix,
    with an in-bounds cursor and unchanged arena usage. -/
theorem ows_refines (reader : sf.Reader) (input : Slice U8)
    (bounded : reader.at.val ≤ input.val.length) :
    let chars := (input.val.drop reader.at.val).map charOf
    let rest := chars.dropWhile StructuredFields.ows
    ∃ next, sf.Reader.ows reader input = .ok next ∧ next.used = reader.used ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      next.at.val = reader.at.val + chars.length - rest.length ∧
      (input.val.drop next.at.val).map charOf = rest := by
  obtain ⟨next, run, used, forward, bound, cursor, tail, _⟩ := ows_refines_with_work reader input bounded
  exact ⟨next, run, used, forward, bound, cursor, tail⟩

/-- A matching delimiter consumes one byte and preserves arena usage. A
    mismatch or end of input returns a syntax error with the original reader. -/
theorem take_refines (reader : sf.Reader) (input : Slice U8) (expected : U8) :
    match input.val.drop reader.at.val with
    | first :: rest =>
      if first = expected then
        ∃ next : Usize, sf.Reader.take reader input expected =
          .ok (.Ok (), { reader with «at» := next }) ∧
          next.val = reader.at.val + 1 ∧ next.val ≤ input.val.length ∧
          input.val.drop next.val = rest
      else sf.Reader.take reader input expected = .ok (.Err .Syntax, reader)
    | [] => sf.Reader.take reader input expected = .ok (.Err .Syntax, reader) := by
  generalize suffix : input.val.drop reader.at.val = remaining
  cases remaining with
  | nil =>
    have past : reader.at ≥ Slice.len input := by
      have length := congrArg List.length suffix
      simp only [List.length_drop, List.length_nil] at length
      simpa using (show input.val.length ≤ reader.at.val by omega)
    simp [sf.Reader.take, past]
  | cons first rest =>
    have inside : reader.at.val < input.val.length := by
      by_contra! past
      simp [List.drop_eq_nil_of_le past] at suffix
    have notPast : ¬ reader.at ≥ Slice.len input := by
      simpa using (show ¬ input.val.length ≤ reader.at.val by omega)
    have byteEq : input.val[reader.at.val] = first :=
      (List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans suffix)).1
    by_cases matched : first = expected
    · obtain ⟨next, inc, nextEq, bounded, tail⟩ := advance_input input reader.at first rest suffix
      have run : sf.Reader.take reader input expected =
          .ok (.Ok (), { reader with «at» := next }) := by
        simp [sf.Reader.take, notPast, Slice.index_usize, inside, byteEq, matched, bind_ok, inc]
      simpa only [ite_eq_left matched] using
        (show ∃ n : Usize, sf.Reader.take reader input expected =
          .ok (.Ok (), { reader with «at» := n }) ∧
          n.val = reader.at.val + 1 ∧ n.val ≤ input.val.length ∧
          input.val.drop n.val = rest from ⟨next, run, nextEq, bounded, tail⟩)
    · have different : first.val ≠ expected.val := by
        intro eq
        apply matched
        apply UScalar.eq_imp
        exact eq
      simp [sf.Reader.take, notPast, Slice.index_usize, inside, byteEq, matched, bind_ok, different]

end HttpsigInterface
