module

public import FictionetProtoHpack
public import HuffmanProofs.Lemmas.Decode
public import PrefixIntProofs.Top.Work

@[expose] public section

set_option autoImplicit false

/-! The only data-dependent inner loop in the concrete HPACK wire parser
drains the Huffman decoder. Its count is a machine U8, and every successful
symbol removes one. This proof covers arbitrary machine states, rather than
assuming successful input validation in order to establish a work bound.
-/

open Aeneas Aeneas.Std Result Library
open fictionet_proto_hpack
open fictionet_proto_huffman

namespace HpackParserWork

abbrev Decoder := huffman.Decode
abbrev Status := core.result.Result Unit hpack.Error

/-- The parser's explicit comparison with a machine length limit makes the
following cast exact on both supported platform widths. It is the bridge
used where a wire u64 length meets a native slice length. -/
theorem checked_length_cast (length : U64) (limit : Usize)
    (fits : length ≤ UScalar.cast .U64 limit) : (UScalar.cast .Usize length).val = length.val := by
  have widened : (UScalar.cast .U64 limit).val = limit.val := by
    apply UScalar.cast_val_mod_pow_greater_numBits_eq
    simp only [UScalarTy.numBits]
    cases System.Platform.numBits_eq <;> simp_all
  have permitted : length.val ≤ Usize.max := by
    have guard := (UScalar.le_equiv _ _).mp fits
    rw [widened] at guard
    have maximum := limit.hmax
    scalar_tac
  have exactCast := UScalar.cast_inBounds_spec .Usize length
    (by rw [UScalar.max_USize_eq]; exact permitted)
  simpa [lift] using exactCast

abbrev next := huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next

theorem symbol_closure_spec (capture : hpack.LiteralParser.advance_byte.closure) (symbol : U8) :
    hpack.LiteralParser.advance_byte.closure.Insts.CoreOpsFunctionFnOnceTupleU8Tuple.call_once
      capture symbol = ok () := rfl

theorem error_closure_spec (capture : hpack.LiteralParser.advance_byte.closure_1)
    (error : huffman.Error) :
    hpack.LiteralParser.advance_byte.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
      capture error = ok .Huffman := rfl

theorem symbol_decreases {before after : Decoder} {symbol : U8}
    (step : next before = ok (some (.Ok symbol), after)) :
    after.count.val + 1 = before.count.val := by
  obtain ⟨out, final, executes, shape⟩ := HuffmanRefines.next_progress before
  have equal := Result.ok_injective (step.symm.trans executes)
  cases equal
  rcases shape with ⟨_, count⟩ | ⟨impossible, _⟩ | ⟨impossible, _⟩
  · exact count
  · cases impossible
  · cases impossible

/-- Iterations of the actual drain loop, including its final condition
check. No constructor changes the Huffman state except its actual `next`. -/
inductive Drain : Decoder → Status → Bool → Nat → Decoder → Status → Prop
  | stopped (d : Decoder) (valid : Status) : Drain d valid false 1 d valid
  | failed (d : Decoder) (error : hpack.Error) : Drain d (.Err error) true 1 d (.Err error)
  | empty {before after : Decoder} (step : next before = ok (none, after)) :
      Drain before (.Ok ()) true 2 after (.Ok ())
  | error {before after : Decoder} (step : next before = ok (some (.Err .Code), after)) :
      Drain before (.Ok ()) true 2 after (.Err .Huffman)
  | symbol {before middle after : Decoder} {symbol : U8} {iterations : Nat} {valid : Status}
      (step : next before = ok (some (.Ok symbol), middle))
      (rest : Drain middle (.Ok ()) true iterations after valid) :
      Drain before (.Ok ()) true (iterations + 1) after valid

theorem Drain.bound {before after : Decoder} {valid final : Status} {reading : Bool} {iterations : Nat}
    (trace : Drain before valid reading iterations after final) : iterations ≤ before.count.val + 2 := by
  induction trace with
  | stopped => omega
  | failed => omega
  | empty => omega
  | error => omega
  | symbol step rest ih =>
      have count := symbol_decreases step
      omega

theorem Drain.realizes {before after : Decoder} {valid final : Status} {reading : Bool} {iterations : Nat}
    (trace : Drain before valid reading iterations after final) :
    hpack.LiteralParser.advance_byte_loop before valid reading = ok (after, final) := by
  induction trace with
  | stopped => rw [hpack.LiteralParser.advance_byte_loop]; rfl
  | failed =>
      rw [hpack.LiteralParser.advance_byte_loop]
      simp [core.result.Result.is_ok, bind_ok]
  | empty step =>
      rw [hpack.LiteralParser.advance_byte_loop]
      simp only [core.result.Result.is_ok, bind_ok, step, ↓reduceIte]
      change hpack.LiteralParser.advance_byte_loop _ (.Ok ()) false = _
      rw [hpack.LiteralParser.advance_byte_loop]
      rfl
  | @error before after step =>
      rw [hpack.LiteralParser.advance_byte_loop]
      simp only [core.result.Result.is_ok, bind_ok, step, ↓reduceIte]
      change (do
        let found ← core.result.Result.map
          hpack.LiteralParser.advance_byte.closure.Insts.CoreOpsFunctionFnOnceTupleU8Tuple (.Err .Code) ()
        let status ← core.result.Result.map_err
          hpack.LiteralParser.advance_byte.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError found ()
        hpack.LiteralParser.advance_byte_loop after status true) = ok (after, .Err .Huffman)
      simp [error_closure_spec]
      rw [hpack.LiteralParser.advance_byte_loop]
      simp [core.result.Result.is_ok, bind_ok]
  | @symbol before middle after symbol iterations valid step rest ih =>
      rw [hpack.LiteralParser.advance_byte_loop]
      simp only [core.result.Result.is_ok, bind_ok, step, ↓reduceIte]
      change (do
        let found ← core.result.Result.map
          hpack.LiteralParser.advance_byte.closure.Insts.CoreOpsFunctionFnOnceTupleU8Tuple (.Ok symbol) ()
        let status ← core.result.Result.map_err
          hpack.LiteralParser.advance_byte.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError found ()
        hpack.LiteralParser.advance_byte_loop middle status true) = ok (after, valid)
      simpa [symbol_closure_spec] using ih

theorem drain_exists (d : Decoder) : ∃ iterations after valid,
    Drain d (.Ok ()) true iterations after valid := by
  generalize count : d.count.val = number
  induction number using Nat.strong_induction_on generalizing d with
  | h number ih =>
      obtain ⟨out, after, executes, shape⟩ := HuffmanRefines.next_progress d
      rcases shape with ⟨rfl, decreases⟩ | ⟨rfl, zero⟩ | ⟨rfl, zero⟩
      · obtain ⟨iterations, final, valid, rest⟩ :=
          ih after.count.val (by omega) after rfl
        exact ⟨iterations + 1, final, valid, .symbol executes rest⟩
      · exact ⟨2, after, .Err .Huffman, .error executes⟩
      · exact ⟨2, after, .Ok (), .empty executes⟩

/-- No HPACK input can make the drain exceed the pending machine count
plus two checks. U8 bounds it by 257 even in an arbitrary parser state. -/
theorem translated_drain_bound (d : Decoder) (valid : Status) (reading : Bool) :
    ∃ iterations after final,
      Drain d valid reading iterations after final ∧
      hpack.LiteralParser.advance_byte_loop d valid reading = ok (after, final) ∧ iterations ≤ 257 := by
  have pending : d.count.val < 256 := HuffmanRefines.u8_lt d.count
  cases reading with
  | false =>
      exact ⟨1, d, valid, .stopped d valid, (Drain.stopped d valid).realizes, by omega⟩
  | true =>
      cases valid with
      | Err error =>
          exact ⟨1, d, .Err error, .failed d error, (Drain.failed d error).realizes, by omega⟩
      | Ok payload =>
          cases payload
          obtain ⟨iterations, after, final, trace⟩ := drain_exists d
          have bound := trace.bound
          exact ⟨iterations, after, final, trace, trace.realizes, by omega⟩

/-- A byte outside the coded body performs only scalar record operations
and a prefix-integer step. A coded body additionally performs two fixed-table
nibble transitions and the proved drain. Two hundred pays for the position,
length, finish, output and error branches on every path. -/
noncomputable def literal (state : hpack.LiteralParser) (byte : U8) : Nat :=
  200 + match state.state with
    | .Start | .Length => PrefixIntRefines.Work.byte state.length byte
    | .Body =>
        if state.coded then
          10000 + match (huffman.Decode.Insts.Fictionet_codecParseBytewise.byte state.decode byte).match with
            | .ok decoded => 20 * (decoded.count.val + 2)
            | _ => 1
        else 1
    | .Given => 1

theorem literal_bound (state : hpack.LiteralParser) (byte : U8) : literal state byte ≤ 15400 := by
  have integer := PrefixIntRefines.Work.byte_bound state.length byte
  cases phase : state.state <;> simp only [literal, phase]
  · omega
  · omega
  · split
    · split
      · rename_i decoded step
        have count := HuffmanRefines.u8_lt decoded.count
        change 200 + (10000 + 20 * (decoded.count.val + 2)) ≤ 15400
        rw [← Nat.add_assoc]
        omega
      · norm_num
    · omega
  · omega

/-- Representation dispatch performs a fixed amount of scalar work. The
charge includes both potential child readers even though only one receives
the byte in an actual dispatch. -/
noncomputable def representation (state : hpack.Representations) (byte : U8) : Nat :=
  200 + PrefixIntRefines.Work.byte state.number byte + literal state.strings byte

theorem representation_bound (state : hpack.Representations) (byte : U8) :
    representation state byte ≤ 16000 := by
  have integer := PrefixIntRefines.Work.byte_bound state.number byte
  have string := literal_bound state.strings byte
  unfold representation
  omega

/-- Cost-labelled actual translated byte transition. The only inner loop
is covered by `translated_drain_bound`, including malformed Huffman and
arbitrary machine counts. Dynamic-table processing is an engine duty. -/
def Transition (before : hpack.Representations) (byte : U8)
    (after : hpack.Representations) (work : Nat) : Prop :=
  hpack.Representations.Insts.Fictionet_codecParseBytewise.byte before byte = ok after ∧
    work = representation before byte

theorem transition_bound {before after : hpack.Representations} {byte : U8} {work : Nat}
    (transition : Transition before byte after work) : work ≤ 16000 := by
  rw [transition.2]
  exact representation_bound before byte

inductive Run : hpack.Representations → List U8 → hpack.Representations → Nat → Prop
  | nil (state : hpack.Representations) : Run state [] state 0
  | cons {before middle after : hpack.Representations} {byte : U8} {rest : List U8}
      {headWork tailWork : Nat} :
      Transition before byte middle headWork → Run middle rest after tailWork →
      Run before (byte :: rest) after (headWork + tailWork)

theorem run_bound {before after : hpack.Representations} {input : List U8} {work : Nat}
    (trace : Run before input after work) : work ≤ 16000 * input.length := by
  induction trace with
  | nil => simp
  | cons step rest ih =>
      have head := transition_bound step
      simp only [List.length_cons]
      omega

#print axioms checked_length_cast
#print axioms translated_drain_bound
#print axioms transition_bound
#print axioms run_bound

end HpackParserWork
