import Http3Proofs.Effect.ReadFrame

set_option autoImplicit false

/-! # Effect lemmas for `http3.ReadFrame.byte` and `http3.ReadFrame.advance_byte`

Single owning `Effect` module for `http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte`
and `http3.ReadFrame.advance_byte`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Pair Http3Rfc.Kinds

namespace Http3Rfc.Frame

/-- One octet to the frame reader. -/
noncomputable abbrev frByte := http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte

theorem byte_done (s : http3.ReadFrame) (h : s.at = .Done) (b : U8) : frByte s b = ok s := by
  simp [frByte, http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte, full_eq, h]

/-- One payload octet: `payload_byte`, then `finish_byte` unless refused, then `settle`. -/
theorem byte_body (s : http3.ReadFrame) (c : U8) (u : Usize)
    (hu : Usize.checked_add s.used 1#usize = some u) (l : U64)
    (hl : U64.checked_sub s.left 1#u64 = some l) (ha : s.at ≠ .Header) (hd : s.at ≠ .Done)
    (ho : s.out = none) (r : core.result.Result Unit http3.Error) (s1 : http3.ReadFrame)
    (hp : http3.ReadFrame.payload_byte { s with used := u, left := l } c = ok (r, s1)) :
    frByte s c = (match r with
      | .Ok () => do
        let (o, s2) ← http3.ReadFrame.finish_byte s1
        http3.ReadFrame.settle s2 o
      | .Err e => http3.ReadFrame.settle s1 (.Err e)) := by
  have hha : decide (s.at = .Header) = false := by simp [ha]
  simp only [frByte, http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte, full_open s hd ho,
    Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadFrame.advance_byte, lift, hu,
    core.option.Option.ok_or, Library.result_branch_ok, at_eq, hha, hl, hp, uncurry_apply_pair]
  cases r with
  | Ok u => cases u; simp only [Library.result_branch_ok, bind_ok]
  | Err e => simp only [Library.result_branch_err, bind_ok, Library.result_residual_same, uncurry_apply_pair]

theorem clear_head (rp : http3.ReadPair http3.FrameHeader) (h : rp.out = none) :
    { rp with out := none } = rp := by
  cases rp; simp_all

/-- A header octet the header reader keeps. -/
theorem head_none (s : http3.ReadFrame) (c : U8) (u : Usize)
    (hu : Usize.checked_add s.used 1#usize = some u) (ha : s.at = .Header) (ho : s.out = none)
    (rp : http3.ReadPair http3.FrameHeader) (hrp : pairByte FPI s.head c = ok rp)
    (hout : rp.out = none) :
    frByte s c = ok { s with head := rp, used := u } := by
  simp only [pairByte] at hrp
  simp only [frByte, http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte,
    full_open s (by simp [ha]) ho, Bool.false_eq_true, ↓reduceIte, bind_ok,
    http3.ReadFrame.advance_byte, lift, hu, core.option.Option.ok_or, Library.result_branch_ok,
    at_eq, ha, decide_true, hrp]
  rw [Pair.next_eq]
  simp only [bind_ok, uncurry_apply_pair, hout]
  rw [found_none]
  simp only [bind_ok, Library.result_branch_ok, clear_head rp hout, uncurry_apply_pair]
  rw [settle_none]

/-- A header octet the header reader refuses. -/
theorem head_err (s : http3.ReadFrame) (c : U8) (u : Usize)
    (hu : Usize.checked_add s.used 1#usize = some u) (ha : s.at = .Header) (ho : s.out = none)
    (rp : http3.ReadPair http3.FrameHeader) (hrp : pairByte FPI s.head c = ok rp)
    (e : http3.Error) (hout : rp.out = some (.Err e)) :
    frByte s c = ok { s with head := { rp with out := none }, used := u, «at» := .Done, out := some (.Err e) } := by
  simp only [pairByte] at hrp
  simp only [frByte, http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte,
    full_open s (by simp [ha]) ho, Bool.false_eq_true, ↓reduceIte, bind_ok,
    http3.ReadFrame.advance_byte, lift, hu, core.option.Option.ok_or, Library.result_branch_ok,
    at_eq, ha, decide_true, hrp]
  rw [Pair.next_eq]
  simp only [bind_ok, uncurry_apply_pair, hout]
  rw [found_err]
  simp only [bind_ok, Library.result_branch_err, Library.result_residual_same, uncurry_apply_pair]
  rw [settle_err]

/-- The last header octet: `begin`. -/
theorem head_hdr (s : http3.ReadFrame) (c : U8) (u : Usize)
    (hu : Usize.checked_add s.used 1#usize = some u) (ha : s.at = .Header) (ho : s.out = none)
    (rp : http3.ReadPair http3.FrameHeader) (hrp : pairByte FPI s.head c = ok rp)
    (H : http3.FrameHeader) (hout : rp.out = some (.Ok (.Last H))) :
    frByte s c = (do
      let (o, s2) ← http3.ReadFrame.begin { s with head := { rp with out := none }, used := u } H
      http3.ReadFrame.settle s2 o) := by
  simp only [pairByte] at hrp
  simp only [frByte, http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte,
    full_open s (by simp [ha]) ho, Bool.false_eq_true, ↓reduceIte, bind_ok,
    http3.ReadFrame.advance_byte, lift, hu, core.option.Option.ok_or, Library.result_branch_ok,
    at_eq, ha, decide_true, hrp]
  rw [Pair.next_eq]
  simp only [bind_ok, uncurry_apply_pair, hout]
  rw [found_last]
  simp only [bind_ok, Library.result_branch_ok]

end Http3Rfc.Frame
