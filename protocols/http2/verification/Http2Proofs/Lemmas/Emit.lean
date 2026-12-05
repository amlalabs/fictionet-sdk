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

theorem ofNat_oct (b : U8) : UInt8.ofNat b.val = oct b := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', oct_toNat]
  exact Nat.mod_eq_of_lt (u8_lt b)

/-- Named helper to build `Http2.FrameHeader` without positional 5-slot syntax. -/
abbrev mkFrameHeader (l k f s : Nat) : Http2.FrameHeader :=
  { length := l, type := k, flags := f, reserved := false, streamId := s }

/-- `sendValid` at SETTINGS_MAX_FRAME_SIZE 2^24-1, reserved bit unset, on numbers. -/
theorem sendValid_eq (l k f s : Nat) (hk : k < 256) (hf : f < 256) :
    Http2.FrameHeader.sendValid Http2.maxMaxFrameSize (mkFrameHeader l k f s) =
      hdrEmitOk l k f s := by
  have land_eq : ∀ a b : Nat, Nat.land a b = a &&& b := fun _ _ => rfl
  have flagsDef : ∀ x : Http2.FrameType, x.definedFlags = match x with
      | .data => some 9 | .headers => some 45 | .priority => some 0 | .rstStream => some 0
      | .settings => some 1 | .pushPromise => some 12 | .ping => some 1 | .goaway => some 0
      | .windowUpdate => some 0 | .continuation => some 4 | .unknown _ => none := by
    intro x; cases x <;> rfl
  unfold Http2.FrameHeader.sendValid Http2.FrameHeader.inRange hdrEmitOk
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

theorem hdrWireBytes_octs (len : Nat) (kind flags : U8) (stream : Nat) :
    octs (hdrWireBytes len kind flags stream) =
      Http2.encodeHeader (mkFrameHeader len kind.val flags.val stream) := by
  simp only [hdrWireBytes, Http2.encodeHeader, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
    List.map_append, List.map_cons, List.map_nil, wire_beBytes, ofNat_oct]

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
          { length := h.length.val
            type := h.kind.val
            flags := h.flags.val
            reserved := false
            streamId := h.stream.val } = true ∧
        put.at.val = 0 ∧
        octs put.bytes.val =
          Http2.encodeHeader
            { length := h.length.val
              type := h.kind.val
              flags := h.flags.val
              reserved := false
              streamId := h.stream.val }
      | .Err _ =>
        Http2.FrameHeader.sendValid Http2.maxMaxFrameSize
          { length := h.length.val
            type := h.kind.val
            flags := h.flags.val
            reserved := false
            streamId := h.stream.val } = false := by
  obtain ⟨r, hr, hm⟩ := header_emitter_effect h
  have hsv := sendValid_eq h.length.val h.kind.val h.flags.val h.stream.val (u8_lt h.kind) (u8_lt h.flags)
  refine ⟨r, hr, ?_⟩
  cases r with
  | Ok put =>
    obtain ⟨hem, hat, hbytes⟩ := hm
    refine ⟨?_, hat, ?_⟩
    · rw [hsv]; exact hem
    · rw [hbytes]; exact hdrWireBytes_octs h.length.val h.kind h.flags h.stream.val
  | Err e =>
    rw [hsv]; exact hm

end ProtoHttp2
