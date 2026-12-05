import MptcpProofs.Effect.Decode

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp

namespace MptcpProofs.Effect

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Parser byte step. -/
abbrev parserByte := mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte

/-- Initial fields of `MptcpOption::parser`. -/
structure ParserInit (s : mptcp.Parser) : Prop where
  atZero : s.at.val = 0
  notDone : s.done = false
  outNone : s.out = none
  bytesZero : s.bytes.val = List.replicate 40 0#u8
  lenZero : s.length.val = 0

theorem parser_init_effect :
    ∃ s, mptcp.MptcpOption.parser = ok s ∧ ParserInit s := by
  refine ⟨_, rfl, {
    atZero := rfl
    notDone := rfl
    outNone := rfl
    bytesZero := by simp [Std.Array.repeat_val]
    lenZero := rfl
  }⟩

theorem parser_full_effect (s : mptcp.Parser) :
    mptcp.Parser.Insts.Fictionet_codecParseBytewise.full s =
      ok (s.done || s.out.isSome) := by
  unfold mptcp.Parser.Insts.Fictionet_codecParseBytewise.full
  cases s.done <;> cases s.out <;> simp [core.option.Option.is_some]

theorem parser_next_effect (s : mptcp.Parser) :
    mptcp.Parser.Insts.Fictionet_codecMachineSourceResultFedMptcpOptionError.next s =
      ok (s.out, { s with out := none }) := rfl

theorem parser_byte_done_effect (s : mptcp.Parser) (hs : s.done = true) (b : U8) :
    parserByte s b = ok s := by
  unfold parserByte mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte
  rw [parser_full_effect, hs]
  simp

theorem set_opt_some (l : List U8) (i : Nat) (x : U8) : l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons hd tl ih =>
    cases i with
    | zero => simp
    | succ i => simp [List.set_opt, ih]

/-- The buffer once `store` writes `b` at `at`. -/
def stored (s : mptcp.Parser) (b : U8) : Std.Array U8 40#usize :=
  Array.from_slice s.bytes ((Array.to_slice s.bytes).set_opt (core.convert.num.FromUsizeU8.from s.at) (some b))

theorem stored_val (s : mptcp.Parser) (b : U8) :
    (stored s b).val = s.bytes.val.set s.at.val b := by
  unfold stored
  rw [Array.from_slice_val]
  · simp [Slice.set_opt, Array.to_slice, set_opt_some, core.convert.num.FromUsizeU8.from_val_eq]
  · simp [Slice.set_opt, Array.to_slice]

theorem u8_succ (x : U8) (h : x.val < 40) : ∃ y : U8, x + 1#u8 = ok y ∧ y.val = x.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := returns (U8.add_spec (x := x) (y := 1#u8) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-- What the parser holds once it has decoded: the value as the last item, or the error. -/
def conv : core.result.Result mptcp.MptcpOption mptcp.Error →
    core.result.Result (fictionet_codec.parse.Fed mptcp.MptcpOption) mptcp.Error
  | .Ok v => .Ok (.Last v)
  | .Err e => .Err e

/-- Outcome of `Parser::store` before the final octet. -/
structure StoreMoreOutcome (s : mptcp.Parser) (b : U8) where
  next : mptcp.Parser
  call : mptcp.Parser.store s b = ok (.Ok (), next)
  atVal : next.at.val = s.at.val + 1
  bytesVal : next.bytes.val = s.bytes.val.set s.at.val b
  lengthEq : next.length = s.length
  doneEq : next.done = s.done
  outEq : next.out = s.out

theorem parser_store_more_effect (s : mptcp.Parser) (b : U8) (h : s.at.val < 40)
    (hne : s.at.val + 1 ≠ s.length.val) :
    Nonempty (StoreMoreOutcome s b) := by
  obtain ⟨y, hy, hyv⟩ := u8_succ s.at h
  have hi : (core.convert.num.FromUsizeU8.from s.at).val < (Array.to_slice s.bytes).length := by
    simp [core.convert.num.FromUsizeU8.from_val_eq, Array.to_slice]; omega
  have hne' : ¬ y = s.length := fun e => hne (by rw [← hyv, e])
  have hi2 : s.at.val < s.bytes.val.length := by simp; omega
  refine ⟨{
    next := { s with «at» := y, bytes := stored s b }
    call := by
      unfold mptcp.Parser.store
      simp [lift, Array.to_slice_mut, core.slice.Slice.get_mut, hy, hne', Slice.getElem?_Usize_eq,
        List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2]
      rfl
    atVal := hyv
    bytesVal := stored_val s b
    lengthEq := rfl
    doneEq := rfl
    outEq := rfl
  }⟩

/-- Outcome of `Parser::store` at the final octet. -/
structure StoreLastOutcome (s : mptcp.Parser) (b : U8)
    (r : core.result.Result mptcp.MptcpOption mptcp.Error) where
  next : mptcp.Parser
  call : mptcp.Parser.store s b = ok (.Ok (), next)
  doneTrue : next.done = true
  outEq : next.out = some (conv r)

theorem parser_store_last_effect (s : mptcp.Parser) (b : U8) (h : s.at.val < 40)
    (heq : s.at.val + 1 = s.length.val)
    (r : core.result.Result mptcp.MptcpOption mptcp.Error)
    (hr : mptcp.decode (stored s b) s.length = ok r) :
    Nonempty (StoreLastOutcome s b r) := by
  obtain ⟨y, hy, hyv⟩ := u8_succ s.at h
  have hi : (core.convert.num.FromUsizeU8.from s.at).val < (Array.to_slice s.bytes).length := by
    simp [core.convert.num.FromUsizeU8.from_val_eq, Array.to_slice]; omega
  have heq' : y = s.length := UScalar.eq_of_val_eq (by rw [hyv, heq])
  have hi2 : s.at.val < s.bytes.val.length := by simp; omega
  cases r with
  | Ok v =>
    refine ⟨{
      next := { s with «at» := s.length, bytes := stored s b, done := true, out := some (.Ok (.Last v)) }
      call := by
        unfold mptcp.Parser.store
        simp [lift, Array.to_slice_mut, core.slice.Slice.get_mut, hy, heq', Slice.getElem?_Usize_eq,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2]
        rw [show (Array.from_slice s.bytes ((Array.to_slice s.bytes).set_opt
          (core.convert.num.FromUsizeU8.from s.at) (some b))) = stored s b from rfl, hr]
        simp
      doneTrue := rfl
      outEq := rfl
    }⟩
  | Err e =>
    refine ⟨{
      next := { s with «at» := s.length, bytes := stored s b, done := true, out := some (.Err e) }
      call := by
        unfold mptcp.Parser.store
        simp [lift, Array.to_slice_mut, core.slice.Slice.get_mut, hy, heq', Slice.getElem?_Usize_eq,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2]
        rw [show (Array.from_slice s.bytes ((Array.to_slice s.bytes).set_opt
          (core.convert.num.FromUsizeU8.from s.at) (some b))) = stored s b from rfl, hr]
        simp
      doneTrue := rfl
      outEq := rfl
    }⟩

theorem parser_byte_kind_ok_effect (s : mptcp.Parser) (b : U8)
    (hd : s.done = false) (ho : s.out = none) (hat : s.at = 0#u8) (hb : b.val = 30)
    (s1 : mptcp.Parser) (hs1 : mptcp.Parser.store s b = ok (.Ok (), s1)) :
    parserByte s b = ok s1 := by
  unfold parserByte mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte
  rw [parser_full_effect, hd, ho]
  simp [mptcp.Parser.advance_byte, hat, kind_bne, hb, hs1]

theorem parser_byte_kind_err_effect (s : mptcp.Parser) (b : U8)
    (hd : s.done = false) (ho : s.out = none) (hat : s.at = 0#u8) (hb : b.val ≠ 30) :
    parserByte s b = ok { s with done := true, out := some (.Err .Kind) } := by
  unfold parserByte mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte
  rw [parser_full_effect, hd, ho]
  simp [mptcp.Parser.advance_byte, hat, kind_bne, hb]

theorem parser_byte_len_ok_effect (s : mptcp.Parser) (b : U8)
    (hd : s.done = false) (ho : s.out = none) (hat : s.at = 1#u8)
    (hb : 3 ≤ b.val ∧ b.val ≤ 40)
    (s1 : mptcp.Parser) (hs1 : mptcp.Parser.store { s with length := b } b = ok (.Ok (), s1)) :
    parserByte s b = ok s1 := by
  unfold parserByte mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte
  rw [parser_full_effect, hd, ho]
  rw [hat] at hs1
  simp [mptcp.Parser.advance_byte, hat, max_len_eq, UScalar.cast_val_eq, lift,
    show ¬ b.val < 3 by omega, show ¬ 40 < b.val by omega, hs1]

theorem parser_byte_len_err_effect (s : mptcp.Parser) (b : U8)
    (hd : s.done = false) (ho : s.out = none) (hat : s.at = 1#u8)
    (hb : ¬ (3 ≤ b.val ∧ b.val ≤ 40)) :
    parserByte s b = ok { s with done := true, out := some (.Err .Length) } := by
  unfold parserByte mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte
  rw [parser_full_effect, hd, ho]
  have hb' : b.val < 3 ∨ 40 < b.val := by omega
  simp [mptcp.Parser.advance_byte, hat, max_len_eq, UScalar.cast_val_eq, lift, hb']

theorem parser_byte_body_effect (s : mptcp.Parser) (b : U8)
    (hd : s.done = false) (ho : s.out = none) (h0 : s.at ≠ 0#u8) (h1 : s.at ≠ 1#u8)
    (s1 : mptcp.Parser) (hs1 : mptcp.Parser.store s b = ok (.Ok (), s1)) :
    parserByte s b = ok s1 := by
  unfold parserByte mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte
  rw [parser_full_effect, hd, ho]
  simp [mptcp.Parser.advance_byte, h0, h1, hs1]

end MptcpProofs.Effect
