module

public import FictionetProtoHpack
public import HuffmanProofs.Lemmas.Decode
public import PrefixIntProofs.Top.Work
import all FictionetProtoHpack.Groups.hpack_LiteralParser_advance_byte_closure
import all FictionetProtoHpack.Groups.hpack_LiteralParser_advance_byte_closure_1
import FictionetProtoHpack.Groups.hpack_LiteralParser_advance_byte_loop
import all FictionetProtoHpack.Groups.hpack_LiteralParser_advance_byte_loop

@[expose] public section

set_option autoImplicit false

/-! # Effect lemmas for `hpack.LiteralParser.advance_byte_loop`

Single owning `Effect` module for `hpack.LiteralParser.advance_byte_loop`
and its closures. -/

open Aeneas Aeneas.Std Result Library
open fictionet_proto_hpack
open fictionet_proto_huffman

namespace HpackParserWork

abbrev Decoder := huffman.Decode
abbrev Status := core.result.Result Unit hpack.Error

abbrev next := huffman.Decode.symbol

theorem symbol_closure_spec (capture : hpack.LiteralParser.advance_byte.closure) (symbol : U8) :
    hpack.LiteralParser.advance_byte.closure.Insts.CoreOpsFunctionFnOnceTupleU8Tuple.call_once
      capture symbol = ok () := by rfl

theorem error_closure_spec (capture : hpack.LiteralParser.advance_byte.closure_1)
    (error : huffman.Error) :
    hpack.LiteralParser.advance_byte.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
      capture error = ok .Huffman := by rfl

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
      cases shape with
      | inl h =>
        obtain ⟨rfl, decreases⟩ := h
        obtain ⟨iterations, final, valid, rest⟩ :=
          ih after.count.val (by omega) after rfl
        exact ⟨iterations + 1, final, valid, .symbol executes rest⟩
      | inr h =>
        cases h with
        | inl h =>
          obtain ⟨rfl, zero⟩ := h
          exact ⟨2, after, .Err .Huffman, .error executes⟩
        | inr h =>
          obtain ⟨rfl, zero⟩ := h
          exact ⟨2, after, .Ok (), .empty executes⟩

/-- No HPACK input can make the drain exceed the pending machine count
plus two checks. U8 bounds it by 257 even in an arbitrary parser state. -/
theorem translated_drain_bound (d : Decoder) (valid : Status) (reading : Bool) :
    ∃ iterations after final,
      Drain d valid reading iterations after final ∧
      hpack.LiteralParser.advance_byte_loop d valid reading = ok (after, final) ∧ iterations ≤ 257 := by
  have pending : d.count.val < 256 := HuffmanRefines.u8_lt d.count
  cases reading with
  | false =>
      exists 1, d, valid
      exact ⟨.stopped d valid, (Drain.stopped d valid).realizes, by omega⟩
  | true =>
      cases valid with
      | Err error =>
          exists 1, d, .Err error
          exact ⟨.failed d error, (Drain.failed d error).realizes, by omega⟩
      | Ok payload =>
          cases payload
          obtain ⟨iterations, after, final, trace⟩ := drain_exists d
          have bound := trace.bound
          exists iterations, after, final
          exact ⟨trace, trace.realizes, by omega⟩

end HpackParserWork
