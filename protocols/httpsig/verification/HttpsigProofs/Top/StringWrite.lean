module

public import HttpsigProofs.Top.FieldRfc
public import FictionetProtoHttpsig.Groups.sf_payload_write_string_loop
import all FictionetProtoHttpsig.Groups.sf_payload_write_string_loop
import all FictionetProtoHttpsig.Groups.sf_printable

@[expose] public section

/-! # The public String writer against RFC 9651 §4.1.6

`sf::payload::write_string` serializes unescaped ASCII as a String Item:
the RFC's `serializeBare (.string _)`, or a refusal where the RFC refuses. -/

namespace HttpsigInterface

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

private theorem write_branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) = .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

private theorem write_branch_err {α : Type} (e : sf.Error) :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err e) = .ok (.Break (.Err e)) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) e)
  exact run

private theorem write_residual (e : sf.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Usize (core.convert.FromSame sf.Error) (.Err e) = .ok (.Err e) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      Usize (core.convert.FromSame sf.Error) e e rfl)
  exact run

/-- The octets `write_string` emits for one source octet. -/
def escapeOctet (b : U8) : List U8 := if (b = 34#u8) || (b = 92#u8) then [92#u8, b] else [b]

private theorem octet_facts (b : U8) :
    ((b >= 32#u8) && (b <= 126#u8)) = StructuredFields.visible (charOf b) ∧
      (escapeOctet b).map charOf = StructuredFields.stringEscape (charOf b) := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256,
      ((octet i >= 32#u8) && (octet i <= 126#u8)) = StructuredFields.visible (charOf (octet i)) ∧
        (escapeOctet (octet i)).map charOf = StructuredFields.stringEscape (charOf (octet i)) := by
    decide +kernel
  let i : Fin 256 := ⟨b.val, by scalar_tac⟩
  have eq : octet i = b := by
    apply UScalar.eq_imp
    simp [octet, i]
  simpa only [eq] using checked i

private theorem escaped_chars (bytes : List U8) :
    (bytes.flatMap escapeOctet).map charOf = (bytes.map charOf).flatMap StructuredFields.stringEscape := by
  induction bytes with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, ih, (octet_facts b).2]

private theorem printable_eq (c : U8) :
    sf.printable c = .ok ((c >= 32#u8) && (c <= 126#u8)) := rfl

private theorem loop_continue (value : Slice U8) (start : Usize)
    (inside : start.val < value.val.length) :
    start ≠ Slice.len value := by
  intro h
  have := congrArg UScalar.val h
  simp at this
  omega

private theorem string_loop_writes (value : Slice U8) (fuel : Nat) :
    ∀ (writer : sf.payload.Writer) (start : Usize) (out : Slice U8),
      value.val.length - start.val = fuel → start.val ≤ value.val.length →
      ((value.val.drop start.val).map charOf).all StructuredFields.visible = true →
      writer.at.val + ((value.val.drop start.val).flatMap escapeOctet).length + 1 ≤ out.val.length →
      ∃ written result, sf.payload.write_string_loop value out writer start = .ok (.Ok written, result) ∧
        written.val = writer.at.val + ((value.val.drop start.val).flatMap escapeOctet).length + 1 ∧
        OutputAt out result writer.at.val ((value.val.drop start.val).flatMap escapeOctet ++ [34#u8]) := by
  induction fuel with
  | zero =>
    intro writer start out remaining bound _ room
    have atEnd : start.val = value.val.length := by omega
    have stop : start = Slice.len value := by
      apply UScalar.eq_imp
      simp [atEnd]
    have dropped : value.val.drop start.val = [] := by simp [atEnd]
    rw [dropped] at room ⊢
    simp only [List.flatMap_nil, List.length_nil, List.nil_append, Nat.add_zero] at room ⊢
    obtain ⟨next, result, push, cursor, layout⟩ := push_output writer out 34#u8 (by omega)
    refine ⟨next.at, result, ?_, cursor, layout⟩
    rw [sf.payload.write_string_loop]
    simp [stop, push, write_branch_ok]
  | succ fuel ih =>
    intro writer start out remaining bound visible room
    have inside : start.val < value.val.length := by omega
    have notEnd := loop_continue value start inside
    obtain ⟨c, read, cEq⟩ := returns (Slice.index_usize_spec value start inside)
    have split : value.val.drop start.val = c :: value.val.drop (start.val + 1) := by
      rw [List.drop_eq_getElem_cons inside, cEq]
    obtain ⟨next, increment, nextEq⟩ := returns
      (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = start.val + 1 := nextEq
    rw [split] at visible room ⊢
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at visible
    have isPrintable : ((c >= 32#u8) && (c <= 126#u8)) = true := by
      rw [(octet_facts c).1]
      exact visible.1
    have restVisible : ((value.val.drop next.val).map charOf).all StructuredFields.visible = true := by
      rw [nextVal]
      exact visible.2
    have printOk : sf.printable c = .ok true := by rw [printable_eq, isPrintable]
    simp only [List.flatMap_cons, List.length_append] at room ⊢
    rw [sf.payload.write_string_loop]
    by_cases special : c = 34#u8 ∨ c = 92#u8
    · have escaped : escapeOctet c = [92#u8, c] := by simp [escapeOctet, special]
      rw [escaped] at room ⊢
      simp only [List.length_cons, List.length_nil] at room
      obtain ⟨w1, o1, push1, cursor1, layout1⟩ := push_output writer out 92#u8 (by omega)
      obtain ⟨w2, o2, push2, cursor2, layout2⟩ := push_output w1 o1 c (by rw [layout1.1]; omega)
      obtain ⟨written, result, run, count, layout⟩ :=
        ih w2 next o2 (by omega) (by omega) restVisible
          (by rw [layout2.1, layout1.1, nextVal]; omega)
      refine ⟨written, result, ?_, ?_, ?_⟩
      · simp [notEnd, read, printOk, special, push1, push2, write_branch_ok, increment, run]
      · rw [count, nextVal, cursor2, cursor1]
        simp only [List.length_cons, List.length_nil]
        omega
      · rw [nextVal] at layout
        have first := outputAt_append layout1 (by rw [List.length_singleton, ← cursor1]; exact layout2)
        have whole := outputAt_append first
          (by rw [List.length_append, List.length_singleton, List.length_singleton, ← Nat.add_assoc,
            ← cursor1, ← cursor2]; exact layout)
        simpa only [List.singleton_append, List.cons_append, List.nil_append, List.append_assoc] using whole
    · have escaped : escapeOctet c = [c] := by simp [escapeOctet, special]
      rw [escaped] at room ⊢
      simp only [List.length_cons, List.length_nil] at room
      obtain ⟨w1, o1, push1, cursor1, layout1⟩ := push_output writer out c (by omega)
      obtain ⟨written, result, run, count, layout⟩ :=
        ih w1 next o1 (by omega) (by omega) restVisible
          (by rw [layout1.1, nextVal]; omega)
      refine ⟨written, result, ?_, ?_, ?_⟩
      · simp [notEnd, read, printOk, special, push1, write_branch_ok, increment, run]
      · rw [count, nextVal, cursor1]
        simp only [List.length_cons, List.length_nil]
        omega
      · rw [nextVal] at layout
        have whole := outputAt_append layout1 (by rw [List.length_singleton, ← cursor1]; exact layout)
        simpa only [List.singleton_append, List.cons_append, List.append_assoc] using whole

private theorem string_loop_refuses (value : Slice U8) (fuel : Nat) :
    ∀ (writer : sf.payload.Writer) (start : Usize) (out : Slice U8),
      value.val.length - start.val = fuel → start.val ≤ value.val.length →
      ((value.val.drop start.val).map charOf).all StructuredFields.visible = false →
      ∃ e result, sf.payload.write_string_loop value out writer start = .ok (.Err e, result) := by
  induction fuel with
  | zero =>
    intro writer start out remaining bound refused
    have dropped : value.val.drop start.val = [] := by simp; omega
    simp [dropped] at refused
  | succ fuel ih =>
    intro writer start out remaining bound refused
    have inside : start.val < value.val.length := by omega
    have notEnd := loop_continue value start inside
    obtain ⟨c, read, cEq⟩ := returns (Slice.index_usize_spec value start inside)
    have split : value.val.drop start.val = c :: value.val.drop (start.val + 1) := by
      rw [List.drop_eq_getElem_cons inside, cEq]
    obtain ⟨next, increment, nextEq⟩ := returns
      (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = start.val + 1 := nextEq
    rw [split] at refused
    simp only [List.map_cons, List.all_cons, Bool.and_eq_false_iff] at refused
    rw [sf.payload.write_string_loop]
    by_cases printable : ((c >= 32#u8) && (c <= 126#u8)) = true
    · have printOk : sf.printable c = .ok true := by rw [printable_eq, printable]
      have restRefused : ((value.val.drop next.val).map charOf).all StructuredFields.visible = false := by
        rw [nextVal]
        rcases refused with notVisible | rest
        · rw [← (octet_facts c).1, printable] at notVisible
          exact absurd notVisible (by decide)
        · exact rest
      have rest : ∀ w' o', ∃ e result,
          sf.payload.write_string_loop value o' w' next = .ok (.Err e, result) :=
        fun w' o' => ih w' next o' (by omega) (by omega) restRefused
      have step := write_byte_capacity writer out (if c = 34#u8 ∨ c = 92#u8 then 92#u8 else c)
      by_cases special : c = 34#u8 ∨ c = 92#u8
      · simp only [special, ite_true] at step
        by_cases room1 : writer.at.val < out.val.length
        · rw [ite_eq_left room1] at step
          obtain ⟨w1, o1, push1, _⟩ := step
          have step2 := write_byte_capacity w1 o1 c
          by_cases room2 : w1.at.val < o1.val.length
          · rw [ite_eq_left room2] at step2
            obtain ⟨w2, o2, push2, _⟩ := step2
            obtain ⟨e, result, run⟩ := rest w2 o2
            exact ⟨e, result, by
              simp [notEnd, read, printOk, special, push1, push2, write_branch_ok, increment, run]⟩
          · rw [ite_eq_right room2] at step2
            exact ⟨.Capacity, o1, by
              simp [notEnd, read, printOk, special, push1, step2, write_branch_ok, write_branch_err,
                write_residual]⟩
        · rw [ite_eq_right room1] at step
          exact ⟨.Capacity, out, by
            simp [notEnd, read, printOk, special, step, write_branch_err, write_residual]⟩
      · simp only [special, ite_false] at step
        by_cases room1 : writer.at.val < out.val.length
        · rw [ite_eq_left room1] at step
          obtain ⟨w1, o1, push1, _⟩ := step
          obtain ⟨e, result, run⟩ := rest w1 o1
          exact ⟨e, result, by
            simp [notEnd, read, printOk, special, push1, write_branch_ok, increment, run]⟩
        · rw [ite_eq_right room1] at step
          exact ⟨.Capacity, out, by
            simp [notEnd, read, printOk, special, step, write_branch_err, write_residual]⟩
    · have printNo : sf.printable c = .ok false := by
        rw [Bool.not_eq_true] at printable
        rw [printable_eq, printable]
      exact ⟨.Syntax, out, by simp [notEnd, read, printNo]⟩

/-- The public String writer emits the RFC 9651 §4.1.6 serialization of the
    String whose characters are the given octets, read as ASCII, and leaves
    the rest of the output as it was. Where the RFC refuses to serialize
    (an octet outside %x20-7E), the writer refuses too. -/
theorem string_write_rfc (value out : Slice U8) :
    (StructuredFields.serializeBare (.string (value.val.map fun b => Char.ofNat b.val)) = none →
      ∃ e after, sf.payload.write_string value out = .ok (.Err e, after)) ∧
    ∀ wire, StructuredFields.serializeBare (.string (value.val.map fun b => Char.ofNat b.val)) = some wire →
      wire.length ≤ out.val.length →
      ∃ written encoded, sf.payload.write_string value out = .ok (.Ok written, encoded) ∧
        encoded.val.length = out.val.length ∧
        (encoded.val.take written.val).map (fun b => Char.ofNat b.val) = wire ∧
        encoded.val.drop written.val = out.val.drop written.val := by
  have chars : (value.val.map fun b => Char.ofNat b.val) = value.val.map charOf := rfl
  rw [chars]
  simp only [StructuredFields.serializeBare]
  have start := write_byte_capacity ⟨0#usize⟩ out 34#u8
  refine ⟨fun refused => ?_, fun wire encoded room => ?_⟩
  · have notAll : (value.val.map charOf).all StructuredFields.visible = false := by
      by_contra all
      simp only [Bool.not_eq_false] at all
      simp [all] at refused
    by_cases nonempty : (⟨0#usize⟩ : sf.payload.Writer).at.val < out.val.length
    · rw [ite_eq_left nonempty] at start
      obtain ⟨w1, o1, push, cursor, _⟩ := start
      obtain ⟨e, result, run⟩ := string_loop_refuses value value.val.length w1 0#usize o1
        (by simp) (by simp) (by simpa using notAll)
      exact ⟨e, result, by simp [sf.payload.write_string, push, write_branch_ok, run]⟩
    · rw [ite_eq_right nonempty] at start
      exact ⟨.Capacity, out, by simp [sf.payload.write_string, start, write_branch_err, write_residual]⟩
  · by_cases all : (value.val.map charOf).all StructuredFields.visible = true
    · simp only [all, ite_true, Option.some.injEq] at encoded
      subst wire
      have escapes := escaped_chars value.val
      have width : (value.val.flatMap escapeOctet).length =
          ((value.val.map charOf).flatMap StructuredFields.stringEscape).length := by
        rw [← escapes, List.length_map]
      simp only [List.length_cons, List.length_append, List.length_nil] at room
      have zero : (⟨0#usize⟩ : sf.payload.Writer).at.val = 0 := rfl
      have zeroIndex : (0#usize : Usize).val = 0 := rfl
      obtain ⟨w1, o1, push, cursor, layout1⟩ :=
        push_output ⟨0#usize⟩ out 34#u8 (by rw [zero]; omega)
      rw [zero] at cursor layout1
      obtain ⟨written, result, run, count, layout⟩ :=
        string_loop_writes value value.val.length w1 0#usize o1 (by rw [zeroIndex]; omega)
          (by rw [zeroIndex]; omega) (by rw [zeroIndex, List.drop_zero]; exact all)
          (by rw [layout1.1, cursor, zeroIndex, List.drop_zero, width]; omega)
      rw [zeroIndex, List.drop_zero] at count layout
      have whole := outputAt_append layout1 (by rw [List.length_singleton, ← cursor]; exact layout)
      have flat := outputAt_zero out result _ whole
      have size : written.val = ([34#u8] ++ (value.val.flatMap escapeOctet ++ [34#u8])).length := by
        rw [count, cursor, List.length_append, List.length_append]
        simp only [List.length_singleton]
        omega
      refine ⟨written, result, ?_, whole.1, ?_, ?_⟩
      · simp [sf.payload.write_string, push, write_branch_ok, run]
      · rw [flat, size, List.take_left]
        simp only [List.map_append, List.map_cons, List.map_nil, List.singleton_append]
        rw [show (fun b : U8 => Char.ofNat b.val) = charOf from rfl, escapes]
        rfl
      · rw [flat, size, List.drop_left]
    · simp [all] at encoded

end HttpsigInterface
