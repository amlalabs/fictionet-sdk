import Http2Proofs.Lemmas.Model
import Http2.Facts.Core
import CodecMeaning.Checksum

/-! # The frame header a sender writes (RFC 9113 §4.1)

`header_emitter_rfc`: `FrameHeader::emitter` accepts exactly the headers a
sender may write (`Http2.FrameHeader.sendValid`, the receiver's
SETTINGS_MAX_FRAME_SIZE at its largest value, the reserved bit unset), and
the nine octets it writes are the spec's `Http2.encodeHeader`. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

/-- The wire prelude's big-endian octets are the HTTP/2 spec's. -/
theorem wire_beBytes (k n : Nat) : (Wire.beBytes k n).map oct = Http2.beBytes n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Wire.beBytes, List.map_cons, Http2.beBytes, ih]
    rfl

/-- The wire prelude's big-endian number is the HTTP/2 spec's. -/
theorem wire_beNat (l : List U8) : Http2.beNat (l.map oct) = Wire.beNat l := by
  unfold Http2.beNat Wire.beNat
  rw [List.foldl_map]
  rfl

/-- The flags each frame type defines, as `defined_flags` gives them. -/
def definedN (k : Nat) : Nat :=
  if k = 0 then 9 else if k = 1 then 45 else if k = 4 ∨ k = 6 then 1 else if k = 5 then 12
  else if k = 9 then 4 else if k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 8 then 0 else 255

theorem defined_flags_eq (k : U8) : http2.defined_flags k = ok (u8 (definedN k.val)) := by
  unfold http2.defined_flags definedN
  split <;> simp_all [UScalar.eq_equiv, CodecMeaning.uscalar_mk_val] <;> rfl

theorem not_u8 (d : Nat) (hd : d < 256) : ~~~ (u8 d) = u8 (255 - d) := by
  apply UScalar.eq_of_val_eq
  rw [u8_val]
  show (~~~ (BitVec.ofNat 8 d)).toNat = _
  rw [BitVec.toNat_not, BitVec.toNat_ofNat]
  omega

theorem ofNat_oct (b : U8) : UInt8.ofNat b.val = oct b := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', oct_toNat]
  exact Nat.mod_eq_of_lt (u8_lt b)

/-- `sendValid` at SETTINGS_MAX_FRAME_SIZE 2^24-1, reserved bit unset, on numbers. -/
theorem sendValid_eq (l k f s : Nat) (hk : k < 256) (hf : f < 256) :
    Http2.FrameHeader.sendValid Http2.maxMaxFrameSize ⟨l, k, f, false, s⟩ =
      (decide (l ≤ 16777215) && decide (s ≤ 2147483647) && (f &&& (255 - definedN k) == 0)) := by
  have land_eq : ∀ a b : Nat, Nat.land a b = a &&& b := fun _ _ => rfl
  have flagsDef : ∀ x : Http2.FrameType, x.definedFlags = match x with
      | .data => some 9 | .headers => some 45 | .priority => some 0 | .rstStream => some 0
      | .settings => some 1 | .pushPromise => some 12 | .ping => some 1 | .goaway => some 0
      | .windowUpdate => some 0 | .continuation => some 4 | .unknown _ => none := by
    intro x; cases x <;> rfl
  unfold Http2.FrameHeader.sendValid Http2.FrameHeader.inRange
  rw [flagsDef]
  simp only [Http2.maxStreamId, Http2.maxMaxFrameSize, Bool.not_false, Bool.and_true, land_eq]
  have kcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      10 ≤ k := by omega
  rcases kcases with h | h | h | h | h | h | h | h | h | h | h
  all_goals
    first
      | (subst h
         by_cases a : l ≤ 16777215 <;> by_cases b : s ≤ 2147483647 <;>
           simp [a, b, hf, Http2.FrameType.ofNat, definedN] <;> omega)
      | (have hu : Http2.FrameType.ofNat k = .unknown k := by
           unfold Http2.FrameType.ofNat; split <;> first | rfl | omega
         have hd : definedN k = 255 := by unfold definedN; split_ifs <;> omega
         rw [hu, hd]
         by_cases a : l ≤ 16777215 <;> by_cases b : s ≤ 2147483647 <;>
           simp [a, b, hf, hk] <;> omega)

set_option quotPrecheck false in
/-- The spec's octets for translated octets. -/
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- §4.1: `FrameHeader::emitter` accepts exactly the headers a sender may
write when the receiver allows the largest frames (`sendValid` at
SETTINGS_MAX_FRAME_SIZE 2^24-1, the reserved bit unset: length in 24 bits,
stream identifier in 31, no unused flag of a defined frame type), and the
nine octets it puts out, from the first, are the spec's `encodeHeader`. -/
theorem header_emitter_rfc (h : http2.FrameHeader) :
    ∃ r, http2.FrameHeader.emitter h = ok r ∧
      match r with
      | .Ok put =>
        Http2.FrameHeader.sendValid Http2.maxMaxFrameSize
          ⟨h.length.val, h.kind.val, h.flags.val, false, h.stream.val⟩ = true ∧
        put.at.val = 0 ∧
        octs put.bytes.val =
          Http2.encodeHeader ⟨h.length.val, h.kind.val, h.flags.val, false, h.stream.val⟩
      | .Err _ =>
        Http2.FrameHeader.sendValid Http2.maxMaxFrameSize
          ⟨h.length.val, h.kind.val, h.flags.val, false, h.stream.val⟩ = false := by
  obtain ⟨len, kind, flags, stream⟩ := h
  have hk := u8_lt kind
  have hf := u8_lt flags
  have hl := u32_lt len
  have hs := u32_lt stream
  have cmax : UScalar.cast .U32 http2.MAX_FRAME_SIZE = u32 16777215 := by
    unfold http2.MAX_FRAME_SIZE
    apply UScalar.eq_of_val_eq; rw [u32_val]; simp [UScalar.cast_val_eq]
  have hmw : (http2.MAX_WINDOW).val = 2147483647 := by simp [http2.MAX_WINDOW]
  have hlm : (u32 16777215).val = 16777215 := by rw [u32_val]; decide
  unfold http2.FrameHeader.emitter
  simp only [lift, bind_ok, cmax]
  have hsv := sendValid_eq len.val kind.val flags.val stream.val hk hf
  by_cases a : 16777215 < len.val
  · have : len > u32 16777215 := by show (u32 16777215).val < len.val; rw [hlm]; exact a
    refine ⟨.Err .Length, by simp [this], ?_⟩
    rw [hsv]; simp; omega
  have : ¬ len > u32 16777215 := by show ¬ (u32 16777215).val < len.val; rw [hlm]; exact a
  simp only [this, ↓reduceIte]
  by_cases b : 2147483647 < stream.val
  · have : stream > http2.MAX_WINDOW := by show http2.MAX_WINDOW.val < stream.val; omega
    refine ⟨.Err .Stream, by simp [this], ?_⟩
    rw [hsv]; simp; omega
  have : ¬ stream > http2.MAX_WINDOW := by show ¬ http2.MAX_WINDOW.val < stream.val; omega
  simp only [this, ↓reduceIte, defined_flags_eq, bind_ok]
  have hd : definedN kind.val < 256 := by unfold definedN; split_ifs <;> omega
  rw [not_u8 _ hd]
  have hand : (flags &&& u8 (255 - definedN kind.val)).val =
      flags.val &&& (255 - definedN kind.val) := by
    rw [UScalar.val_and, u8_val, Nat.mod_eq_of_lt (by omega)]
  by_cases c : flags.val &&& (255 - definedN kind.val) = 0
  · have : ¬ (flags &&& u8 (255 - definedN kind.val) != 0#u8) = true := by
      have e : flags &&& u8 (255 - definedN kind.val) = 0#u8 :=
        UScalar.eq_of_val_eq (by rw [hand, c]; rfl)
      simp [e]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    have hlb := CodecMeaning.u32_to_be_bytes len
    have hsb := CodecMeaning.u32_to_be_bytes stream
    obtain ⟨l, hlv⟩ : ∃ l, (core.num.U32.to_be_bytes len).val = l := ⟨_, rfl⟩
    obtain ⟨m, hmv⟩ : ∃ m, (core.num.U32.to_be_bytes stream).val = m := ⟨_, rfl⟩
    have hll : l.length = 4 := by rw [← hlv]; simp
    have hml : m.length = 4 := by rw [← hmv]; simp
    match l, hll, m, hml with
    | [l0, l1, l2, l3], _, [s0, s1, s2, s3], _ =>
      have ix : ∀ (arr : Std.Array U8 4#usize) (x0 x1 x2 x3 : U8), arr.val = [x0, x1, x2, x3] →
          Std.Array.index_usize arr 0#usize = ok x0 ∧ Std.Array.index_usize arr 1#usize = ok x1 ∧
          Std.Array.index_usize arr 2#usize = ok x2 ∧ Std.Array.index_usize arr 3#usize = ok x3 := by
        intro arr x0 x1 x2 x3 hv
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Pz.arr_index _ _ (by decide), hv] <;> rfl
      obtain ⟨-, i1, i2, i3⟩ := ix _ _ _ _ _ hlv
      obtain ⟨j0, j1, j2, j3⟩ := ix _ _ _ _ _ hmv
      refine ⟨.Ok ⟨Std.Array.make 9#usize [l1, l2, l3, kind, flags, s0, s1, s2, s3], 0#usize⟩,
        by simp [i1, i2, i3, j0, j1, j2, j3, fictionet_codec.emit.PutArray.new], ?_, rfl, ?_⟩
      · rw [hsv]; simp; omega
      · rw [hlv] at hlb
        rw [hmv] at hsb
        have e1 := congrArg (List.map oct) hlb
        have e2 := congrArg (List.map oct) hsb
        rw [wire_beBytes] at e1 e2
        simp only [Http2.encodeHeader, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have h3 : Http2.beBytes len.val 3 = (Http2.beBytes len.val 4).drop 1 := by
          simp [Http2.beBytes]
        rw [h3, ← e1, ← e2]
        simp [Std.Array.make, ofNat_oct]
  · have : (flags &&& u8 (255 - definedN kind.val) != 0#u8) = true := by
      have e : flags &&& u8 (255 - definedN kind.val) ≠ 0#u8 := fun h =>
        c (by have := congrArg UScalar.val h; rw [hand] at this; exact this)
      simp [e]
    refine ⟨.Err .Flags, by simp [this], ?_⟩
    rw [hsv]; simp [c]

end ProtoHttp2
