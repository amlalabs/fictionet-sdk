import FictionetProtoIp
import IpCodecWire
import Ip.Facts.ProtoSpec
import Ip.Facts.Receive4
import Ipv4Options
import Ipv4HeaderRfc
import Ipv4Encode
import CodecMeaning.Checksum

/-! # The IPv4 header over a slice against RFC 791 3.1 and RFC 1122 3.2.1

`ipv4::decode` reads a datagram where it lies. On receipt it makes the
checks of `rfc/ip`'s receiver `decode4`, in its order, and gives its answer
(`decode_spec`): the same error, or the datagram `decode4` accepts, with
every field of its header read from the octets. `decode4` meets the receive
contract (`decode4_contract`): so `ipv4::decode` refuses only octets that
break a rule a receiver must reject for, refuses every such octets, and
accepts with the datagram's meaning (`ipv4_header_decode`).

The options are checked by `ip::check_v4_option_contents` on the header
copied beside them; `Ipv4Options` states that check against the spec's
framing and the rules each option breaks. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip FictionetSpec.Ip.Witness

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Ipv4Decode

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- A run, read twice. -/
theorem spec_both {α : Type} {m : Result α} {P Q : α → Prop} (h1 : m ⦃ P ⦄) (h2 : m ⦃ Q ⦄) :
    m ⦃ fun x => P x ∧ Q x ⦄ := by
  cases m <;> simp_all

/-! ## Octets and numbers -/

theorem bits_lt (x : U8) : x.val < 256 := by
  have := x.hBounds; simpa using this

theorem byteAt_w (m : List U8) (i : Nat) (h : i < m.length) : byteAt (wire m) i = m[i]!.val := by
  simp [byteAt, List.getElem?_eq_getElem h, getElem!_pos m i h]

theorem byteAt_lt (b : Bytes) (i : Nat) : byteAt b i < 256 := by
  unfold byteAt
  cases b[i]? with
  | none => simp
  | some x => simpa using x.toNat_lt

theorem be16_eq (b : Bytes) (i : Nat) : be16 b i = byteAt b i * 256 + byteAt b (i + 1) := by
  simp [be16, beNat, List.range_succ]

theorem be32_eq (b : Bytes) (i : Nat) :
    be32 b i = ((byteAt b i * 256 + byteAt b (i + 1)) * 256 + byteAt b (i + 2)) * 256 +
      byteAt b (i + 3) := by
  simp [be32, beNat, List.range_succ]

/-- An or of two numbers whose bits do not meet is their sum. -/
theorem lor_eq_add (a b k : Nat) (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) : a ||| b = a + b := by
  have e : a = (a / 2 ^ k) <<< k := by
    rw [Nat.shiftLeft_eq]; exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)).symm
  rw [e, Nat.shiftLeft_add_eq_or_of_lt hb]

theorem and_pow_ne_zero (x i : Nat) : (x &&& 2 ^ i ≠ 0) ↔ x / 2 ^ i % 2 = 1 := by
  rw [Ne, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x / 2 ^ i % 2 = 1 <;> simp [h]

theorem u16_bne (x y : U16) : (x != y) = decide (x.val ≠ y.val) := by
  by_cases h : x.val = y.val
  · have := UScalar.eq_of_val_eq h
    subst this
    simp
  · have hne : x ≠ y := fun e => h (by rw [e])
    simp [hne, h]

/-! ## The fields of the fixed header -/

theorem be16_spec (p : Slice U8) (i : Usize) (h : i.val + 1 < p.length) :
    ipv4.be16 p i ⦃ v => v.val = be16 (wire p.val) i.val ⦄ := by
  unfold ipv4.be16
  step as ⟨x, hx⟩
  step as ⟨c, hc⟩
  step as ⟨s, hs, _⟩
  step as ⟨j, hj⟩
  step as ⟨y, hy⟩
  step as ⟨d, hd⟩
  simp only [WP.spec_ok, UScalar.val_or]
  have hx' : x.val = byteAt (wire p.val) i.val := by
    rw [byteAt_w _ _ (by scalar_tac), hx]; simp [getElem!_pos p.val i.val (by scalar_tac)]
  have hy' : y.val = byteAt (wire p.val) (i.val + 1) := by
    rw [byteAt_w _ _ (by scalar_tac), hy]; simp [hj, getElem!_pos p.val (i.val + 1) (by scalar_tac)]
  have bx := bits_lt x
  have by' := bits_lt y
  rw [hs, hc, hd, U8.cast_U16_val_eq, U8.cast_U16_val_eq, be16_eq, ← hx', ← hy', Nat.shiftLeft_eq]
  have u : U16.size = 65536 := by simp [U16.size, U16.numBits]
  rw [u, Nat.mod_eq_of_lt (by omega)]
  exact lor_eq_add _ _ 8 (by simp) (by omega)

theorem be32_spec (p : Slice U8) (i : Usize) (h : i.val + 3 < p.length) :
    ipv4.be32 p i ⦃ v => v.val = be32 (wire p.val) i.val ⦄ := by
  unfold ipv4.be32
  step as ⟨x0, h0⟩
  step as ⟨c0, hc0⟩
  step as ⟨s0, hs0, _⟩
  step as ⟨j1, hj1⟩
  step as ⟨x1, h1⟩
  step as ⟨c1, hc1⟩
  step as ⟨s1, hs1, _⟩
  step as ⟨o1, ho1⟩
  step as ⟨j2, hj2⟩
  step as ⟨x2, h2⟩
  step as ⟨c2, hc2⟩
  step as ⟨s2, hs2, _⟩
  step as ⟨o2, ho2⟩
  step as ⟨j3, hj3⟩
  step as ⟨x3, h3⟩
  step as ⟨c3, hc3⟩
  simp only [WP.spec_ok, UScalar.val_or]
  have e : ∀ (k : Nat) (x : U8), i.val + k < p.length → p.val[i.val + k]! = x →
      x.val = byteAt (wire p.val) (i.val + k) := by
    intro k x hk hx
    rw [byteAt_w _ _ (by scalar_tac), ← hx]
  have b0 : x0.val = byteAt (wire p.val) i.val := by
    rw [byteAt_w _ _ (by scalar_tac), h0]; simp [getElem!_pos p.val i.val (by scalar_tac)]
  have b1 := e 1 x1 (by scalar_tac) (by rw [h1]; simp [hj1, getElem!_pos p.val (i.val + 1) (by scalar_tac)])
  have b2 := e 2 x2 (by scalar_tac) (by rw [h2]; simp [hj2, getElem!_pos p.val (i.val + 2) (by scalar_tac)])
  have b3 := e 3 x3 (by scalar_tac) (by rw [h3]; simp [hj3, getElem!_pos p.val (i.val + 3) (by scalar_tac)])
  have l0 := bits_lt x0
  have l1 := bits_lt x1
  have l2 := bits_lt x2
  have l3 := bits_lt x3
  have u : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  have v0 : s0.val = x0.val * 2 ^ 24 := by
    rw [hs0, hc0, U8.cast_U32_val_eq, u, Nat.shiftLeft_eq]; simp; omega
  have v1 : s1.val = x1.val * 2 ^ 16 := by
    rw [hs1, hc1, U8.cast_U32_val_eq, u, Nat.shiftLeft_eq]; simp; omega
  have v2 : s2.val = x2.val * 2 ^ 8 := by
    rw [hs2, hc2, U8.cast_U32_val_eq, u, Nat.shiftLeft_eq]; simp; omega
  rw [ho2, UScalar.val_or, ho1, UScalar.val_or, v0, v1, v2, hc3, U8.cast_U32_val_eq, be32_eq,
    ← b0, ← b1, ← b2, ← b3]
  have e1 : x0.val * 2 ^ 24 ||| x1.val * 2 ^ 16 = x0.val * 2 ^ 24 + x1.val * 2 ^ 16 :=
    lor_eq_add _ _ 24 (by rw [Nat.mul_mod_left]) (by omega)
  have e2 : x0.val * 2 ^ 24 + x1.val * 2 ^ 16 ||| x2.val * 2 ^ 8 =
      x0.val * 2 ^ 24 + x1.val * 2 ^ 16 + x2.val * 2 ^ 8 :=
    lor_eq_add _ _ 16 (by omega) (by omega)
  have e3 : x0.val * 2 ^ 24 + x1.val * 2 ^ 16 + x2.val * 2 ^ 8 ||| x3.val =
      x0.val * 2 ^ 24 + x1.val * 2 ^ 16 + x2.val * 2 ^ 8 + x3.val :=
    lor_eq_add _ _ 8 (by omega) (by omega)
  rw [e1, e2, e3]
  ring

/-- The fields `fields` gives, as the spec reads the octets of a datagram of
at least twenty octets. -/
def Fields (B : Bytes) (h : ipv4.Header) : Prop :=
  h.tos.val = v4Tos B ∧ h.identification.val = v4Identification B ∧
  h.reserved = v4ReservedFlag B ∧ h.dont_fragment = v4DF B ∧ h.more_fragments = v4MF B ∧
  h.fragment_offset.val = v4FragmentOffset B ∧ h.ttl.val = v4Ttl B ∧ h.protocol.val = v4Protocol B ∧
  h.checksum.val = v4Checksum B ∧ h.source.val = v4Src B ∧ h.destination.val = v4Dst B

theorem flag_bit (f : U16) (c : U16) (k : Nat) (hc : c.val = 2 ^ (8 + k)) (hk : k < 8)
    (b6 b7 : Nat) (h6 : b6 < 256) (h7 : b7 < 256) (hf : f.val = b6 * 256 + b7) :
    ((f &&& c) != 0#u16) = decide (b6 / 2 ^ k % 2 = 1) := by
  rw [u16_bne, UScalar.val_and, hc]
  have : (0#u16 : U16).val = 0 := rfl
  rw [this]
  have iff := and_pow_ne_zero f.val (8 + k)
  have div : f.val / 2 ^ (8 + k) = b6 / 2 ^ k := by
    rw [hf, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    congr 1
    omega
  rw [div] at iff
  by_cases h : b6 / 2 ^ k % 2 = 1
  · simp [h, iff.mpr h]
  · have : ¬ (f.val &&& 2 ^ (8 + k) ≠ 0) := fun e => h (iff.mp e)
    simp [h, this]

theorem fields_spec (p : Slice U8) (hl tl : Usize) (h20 : 20 ≤ p.length) :
    ipv4.fields p hl tl ⦃ h => h.header_len = hl ∧ h.total_len = tl ∧ Fields (wire p.val) h ⦄ := by
  unfold ipv4.fields
  step with be16_spec as ⟨flags, hflags⟩
  step as ⟨tos, htos⟩
  step with be16_spec as ⟨ident, hident⟩
  step as ⟨m15, hm15⟩
  step as ⟨m14, hm14⟩
  step as ⟨m13, hm13⟩
  step as ⟨off, hoff⟩
  step as ⟨ttl, httl⟩
  step as ⟨proto, hproto⟩
  step with be16_spec as ⟨sum, hsum⟩
  step with be32_spec as ⟨src, hsrc⟩
  step with be32_spec as ⟨dst, hdst⟩
  have b6 := byteAt_lt (wire p.val) 6
  have b7 := byteAt_lt (wire p.val) 7
  have hf : flags.val = byteAt (wire p.val) 6 * 256 + byteAt (wire p.val) 7 := by
    rw [hflags, be16_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htos, v4Tos, byteAt_w _ 1 (by scalar_tac)]
    simp [getElem!_pos p.val 1 (by scalar_tac)]
  · rw [hident]; rfl
  · show (m15 != 0#u16) = _
    rw [show m15 = flags &&& 32768#u16 from UScalar.eq_of_val_eq hm15, flag_bit flags 32768#u16 7 (by simp) (by omega) _ _ b6 b7 hf]
    simp [v4ReservedFlag]
  · show (m14 != 0#u16) = _
    rw [show m14 = flags &&& 16384#u16 from UScalar.eq_of_val_eq hm14, flag_bit flags 16384#u16 6 (by simp) (by omega) _ _ b6 b7 hf]
    simp [v4DF]
  · show (m13 != 0#u16) = _
    rw [show m13 = flags &&& 8192#u16 from UScalar.eq_of_val_eq hm13, flag_bit flags 8192#u16 5 (by simp) (by omega) _ _ b6 b7 hf]
    simp [v4MF]
  · show off.val = _
    rw [hoff, UScalar.val_and]
    show flags.val &&& (2 ^ 13 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, hflags]
    rfl
  · rw [httl, v4Ttl, byteAt_w _ 8 (by scalar_tac)]
    simp [getElem!_pos p.val 8 (by scalar_tac)]
  · rw [hproto, v4Protocol, byteAt_w _ 9 (by scalar_tac)]
    simp [getElem!_pos p.val 9 (by scalar_tac)]
  · rw [hsum]; rfl
  · rw [hsrc]; rfl
  · rw [hdst]; rfl

/-! ## The options -/

theorem interpret_iff (items : List (Nat × RawOption)) :
    (∃ os, interpretAll items = .ok os) ↔ ∀ p r, (p, r) ∈ items → ipv4OptionErrors p r = [] := by
  constructor
  · rintro ⟨os, h⟩
    exact interpretAll_ok h
  · intro h
    exact ⟨_, Ipv4Encode.interpret_ok items false h⟩

/-- Octets laid at the front of a longer list, read back. -/
theorem take_setSlice (l s : List U8) (h : s.length ≤ l.length) :
    (l.setSlice! 0 s).take s.length = s := by
  unfold List.setSlice!
  simp [Nat.min_eq_left h]

/-- The options area of the octets `m` from header offset 20 to `L`, as the
spec reads it, from the header held beside them. -/
theorem area_eq (m : List U8) (L : Nat) (held : Std.Array U8 60#usize)
    (hheld : held.val.take L = m.take L) :
    (Ipv4Options.hb held L).drop 20 = slice (wire m) 20 (L - 20) := by
  unfold Ipv4Options.hb slice
  rw [← List.map_take, hheld, List.map_take, List.drop_take]

/-- The options check on receipt: true exactly when the spec frames the
options area of the header of `hl` octets without error and every framed
option breaks no rule of its definition. -/
theorem options_ok_spec (p : Slice U8) (hl : Usize) (h20 : 20 ≤ hl.val) (h60 : hl.val ≤ 60)
    (hp : hl.val ≤ p.length) :
    ipv4.options_ok p hl .Receive ⦃ b =>
      b = true ↔ (frameIpv4Options 20 (slice (wire p.val) 20 (hl.val - 20))).error = none ∧
        ∃ os, interpretAll (frameIpv4Options 20 (slice (wire p.val) 20 (hl.val - 20))).items = .ok os ⦄ := by
  unfold ipv4.options_ok
  split
  · rename_i hle
    have e : hl.val = 20 := by
      have : hl.val ≤ 20 := by
        have := hle; simp [ipv4.HEADER_MIN] at this; scalar_tac
      omega
    simp only [WP.spec_ok, e, Nat.sub_self, slice, List.take_zero, true_iff]
    exact ⟨by simp [frameIpv4Options], [], by simp [frameIpv4Options, interpretAll]⟩
  · unfold ipv4.options_checked
    step as ⟨s, back, hs, hslen, hback⟩
    step as ⟨src, hsrc, hsrclen⟩
    step as ⟨s2, hs2⟩
    have hheld : (back s2).val.take hl.val = p.val.take hl.val := by
      have hlen : src.val.length = hl.val := by simpa [Slice.length] using hsrclen
      rw [hback, hs2, hsrc]
      have e : (p.val.slice 0 hl.val) = p.val.take hl.val := by simp [List.slice]
      rw [e]
      have := take_setSlice (Std.Array.repeat 60#usize 0#u8).val (p.val.take hl.val)
        (by simp; omega)
      simpa [show (p.val.take hl.val).length = hl.val by simp; omega] using this
    have area := area_eq p.val hl.val (back s2) hheld
    by_cases hfr : (frameIpv4Options 20 (slice (wire p.val) 20 (hl.val - 20))).error = none
    · have c := Ipv4Options.contents_spec (back s2) hl h20 h60 (by rw [area]; exact hfr)
      rw [area] at c
      apply WP.spec_bind c
      intro r ⟨hr, iff⟩
      rcases hr with rfl | rfl
      · simp only [WP.spec_ok, true_iff]
        exact ⟨hfr, (interpret_iff _).mpr (iff.mp rfl)⟩
      · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
        intro _ hi
        have := iff.mpr ((interpret_iff _).mp hi)
        cases this
    · have fr := Ipv4Options.loop_frames (back s2) hl .Receive h60 (hl.val - 20) 20#usize 0#u8
        (by simp) (by simp; omega)
      have tot := Ipv4Options.contents_total (back s2) hl .Receive h60
      unfold ip.check_v4_option_contents at tot ⊢
      simp only [show (20#usize : Usize).val = 20 by simp, area] at fr
      apply WP.spec_bind (spec_both fr tot)
      intro r ⟨hok, hr⟩
      rcases hr with rfl | rfl
      · exact absurd (hok rfl) hfr
      · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
        intro h; exact absurd h hfr

/-! ## `decode` is `decode4` -/

/-- The answer `decode` gives, as `decode4` gives it on the same octets. -/
def Agrees (B : Bytes) : core.result.Result ipv4.Header ipv4.Error → Prop
  | .Ok h => ∃ d, decode4 B = .ok d ∧ h.header_len.val = v4HeaderLen B ∧
      h.total_len.val = v4TotalLength B ∧ Fields B h
  | .Err .Truncated => decode4 B = .error .truncated
  | .Err .BadVersion => decode4 B = .error .badVersion
  | .Err .BadIhl => decode4 B = .error .badIhl
  | .Err .BadChecksum => decode4 B = .error .badChecksum
  | .Err .BadTotalLength => decode4 B = .error .badTotalLength
  | .Err .Option => ∃ e, decode4 B = .error e ∧ optionKind e = true ∧ e.mandatory = true

theorem decode4_short {B : Bytes} (h : B.length < 20) : decode4 B = .error .truncated := by
  unfold decode4; simp [h]

theorem decode4_bad_version {B : Bytes} (h1 : ¬ B.length < 20) (h2 : v4Version B ≠ 4) :
    decode4 B = .error .badVersion := by
  unfold decode4; simp [h1, h2]

theorem decode4_bad_ihl {B : Bytes} (h1 : ¬ B.length < 20) (h2 : v4Version B = 4) (h3 : v4Ihl B < 5) :
    decode4 B = .error .badIhl := by
  unfold decode4; simp [h1, h2, h3]

theorem decode4_header_cut {B : Bytes} (h1 : ¬ B.length < 20) (h2 : v4Version B = 4) (h3 : ¬ v4Ihl B < 5)
    (h4 : B.length < v4HeaderLen B) : decode4 B = .error .truncated := by
  unfold decode4; simp [h1, h2, h3, h4]

theorem decode4_bad_checksum {B : Bytes} (h1 : ¬ B.length < 20) (h2 : v4Version B = 4) (h3 : ¬ v4Ihl B < 5)
    (h4 : ¬ B.length < v4HeaderLen B) (h5 : ¬ ChecksumVerifies (B.take (v4HeaderLen B))) :
    decode4 B = .error .badChecksum := by
  have h5' : ¬ Wire.onesSum (toWire (B.take (v4HeaderLen B))) = 65535 := h5
  unfold decode4; simp [h1, h2, h3, h4, h5']

theorem decode4_bad_total_length {B : Bytes} (h1 : ¬ B.length < 20) (h2 : v4Version B = 4) (h3 : ¬ v4Ihl B < 5)
    (h4 : ¬ B.length < v4HeaderLen B) (h5 : ChecksumVerifies (B.take (v4HeaderLen B)))
    (h6 : v4TotalLength B < v4HeaderLen B) : decode4 B = .error .badTotalLength := by
  unfold decode4
  have h5' : Wire.onesSum (toWire (B.take (v4HeaderLen B))) = 65535 := h5
  simp [h1, h2, h3, h4, h5', h6]

theorem decode4_total_past_end {B : Bytes} (h1 : ¬ B.length < 20) (h2 : v4Version B = 4) (h3 : ¬ v4Ihl B < 5)
    (h4 : ¬ B.length < v4HeaderLen B) (h5 : ChecksumVerifies (B.take (v4HeaderLen B)))
    (h6 : ¬ v4TotalLength B < v4HeaderLen B) (h7 : B.length < v4TotalLength B) :
    decode4 B = .error .truncated := by
  unfold decode4
  have h5' : Wire.onesSum (toWire (B.take (v4HeaderLen B))) = 65535 := h5
  simp [h1, h2, h3, h4, h5', h6, h7]

theorem decode4_options {B : Bytes} (h1 : ¬ B.length < 20) (h2 : v4Version B = 4) (h3 : ¬ v4Ihl B < 5)
    (h4 : ¬ B.length < v4HeaderLen B) (h5 : ChecksumVerifies (B.take (v4HeaderLen B)))
    (h6 : ¬ v4TotalLength B < v4HeaderLen B) (h7 : ¬ B.length < v4TotalLength B) :
    (∀ e, (frame4 B).error = some e → decode4 B = .error e) ∧
    (∀ e, (frame4 B).error = none → interpretAll (frame4 B).items = .error e →
      decode4 B = .error e) ∧
    (∀ os d, (frame4 B).error = none → interpretAll (frame4 B).items = .ok os →
      ipv4Meaning B = some d → decode4 B = .ok d) := by
  have h5' : Wire.onesSum (toWire (B.take (v4HeaderLen B))) = 65535 := h5
  refine ⟨fun e fe => ?_, fun e fe ie => ?_, fun os d fe ie md => ?_⟩
  all_goals
    unfold decode4
    simp only [h1, h2, h3, h4, h5', h6, h7, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true]
  · simp [fe]
  · simp [fe, ie]
  · simp [fe, ie, md]

theorem header_min : ipv4.HEADER_MIN = 20#usize := by unfold ipv4.HEADER_MIN; rfl

theorem be32_split (b : Bytes) (k : Nat) :
    be32 b k = (byteAt b k * 256 + byteAt b (k + 1)) * 65536 +
      (byteAt b (k + 2) * 256 + byteAt b (k + 3)) := by
  rw [be32_eq]; ring

theorem words16_chunk4 (l : List U8) (k n : Nat) (h : k + 4 ≤ l.length) :
    (Wire.words16 ((l.drop k).take (n + 4))).sum =
      (byteAt (wire l) k * 256 + byteAt (wire l) (k + 1)) +
      (byteAt (wire l) (k + 2) * 256 + byteAt (wire l) (k + 3)) +
      (Wire.words16 ((l.drop (k + 4)).take n)).sum := by
  have h0 : k < l.length := by omega
  have h1 : k + 1 < l.length := by omega
  have h2 : k + 2 < l.length := by omega
  have h3 : k + 3 < l.length := by omega
  have e : (l.drop k).take (n + 4) =
      l[k] :: l[k + 1] :: l[k + 2] :: l[k + 3] :: (l.drop (k + 4)).take n := by
    rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1,
      List.drop_eq_getElem_cons h2, List.drop_eq_getElem_cons h3]
    rfl
  rw [e]
  simp only [Wire.words16, List.sum_cons, byteAt_w _ _ h0, byteAt_w _ _ h1,
    byteAt_w _ _ h2, byteAt_w _ _ h3, getElem!_pos l k h0, getElem!_pos l (k + 1) h1,
    getElem!_pos l (k + 2) h2, getElem!_pos l (k + 3) h3]
  ring

theorem foldCarries_five_be32 (l : List U8) (h : 20 ≤ l.length) :
    Wire.foldCarries (be32 (wire l) 0 + be32 (wire l) 4 + be32 (wire l) 8 +
      be32 (wire l) 12 + be32 (wire l) 16) = Wire.onesSum (l.take 20) := by
  unfold Wire.onesSum
  have htake : l.take 20 = (l.drop 0).take (16 + 4) := by simp
  rw [htake,
    words16_chunk4 l 0 16 (by omega),
    words16_chunk4 l 4 12 (by omega),
    words16_chunk4 l 8 8 (by omega),
    words16_chunk4 l 12 4 (by omega),
    words16_chunk4 l 16 0 (by omega)]
  simp only [List.take_zero, Wire.words16, List.sum_nil, Nat.add_zero]
  rw [be32_split _ 0, be32_split _ 4, be32_split _ 8, be32_split _ 12, be32_split _ 16]
  exact CodecMeaning.foldCarries_congr (by omega) (by omega)

theorem decode_other_spec (p : Slice U8) (first : U8) (hp20 : 20 ≤ p.length)
    (b0 : byteAt (wire p.val) 0 = first.val) :
    ipv4.decode_other p first .Receive ⦃ r => Agrees (wire p.val) r ⦄ := by
  have hB : (wire p.val).length = p.length := by simp [Slice.length]
  have n20 : ¬ (wire p.val).length < 20 := by rw [hB]; omega
  unfold ipv4.decode_other
  step as ⟨v, hv, _⟩
  have hver : v4Version (wire p.val) = v.val := by
    rw [v4Version, b0, hv, Nat.shiftRight_eq_div_pow]
  split
  · rename_i hne
    simp only [WP.spec_ok, Agrees]
    apply decode4_bad_version n20
    rw [hver]
    intro e; apply (bne_iff_ne).mp hne; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  rename_i heq
  have ver4 : v4Version (wire p.val) = 4 := by
    rw [hver]
    have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr heq)
    rw [this]; rfl
  step as ⟨low, hlow⟩
  step as ⟨wide, hwide⟩
  step as ⟨hl, hhl⟩
  have hihl : v4Ihl (wire p.val) = first.val % 16 := by rw [v4Ihl, b0]
  have hhlv : hl.val = v4HeaderLen (wire p.val) := by
    rw [hhl, hwide, U8.cast_Usize_val_eq, hlow, UScalar.val_and, v4HeaderLen, hihl]
    rw [show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  split
  · rename_i hlt
    simp only [WP.spec_ok, Agrees]
    apply decode4_bad_ihl n20 ver4
    have : hl.val < 20 := by rw [header_min] at hlt; scalar_tac
    rw [v4HeaderLen] at hhlv
    omega
  rename_i hge
  have h5 : ¬ v4Ihl (wire p.val) < 5 := by
    have : 20 ≤ hl.val := by rw [header_min] at hge; scalar_tac
    rw [v4HeaderLen] at hhlv
    omega
  split
  · rename_i hcut
    simp only [WP.spec_ok, Agrees]
    exact decode4_header_cut n20 ver4 h5 (by rw [hB, ← hhlv]; scalar_tac)
  rename_i hin
  have hin' : ¬ (wire p.val).length < v4HeaderLen (wire p.val) := by rw [hB, ← hhlv]; scalar_tac
  step as ⟨hdr, hhdr, hhdrlen⟩
  step with IpCodecWire.checksum_verifies as ⟨sum, hsum⟩
  have cv : sum.val = 0 ↔ ChecksumVerifies ((wire p.val).take (v4HeaderLen (wire p.val))) := by
    rw [hsum, hhdr, ← hhlv]
    simp [IpCodecWire.octets, List.slice, List.map_take]
  split
  · rename_i hbad
    simp only [WP.spec_ok, Agrees]
    apply decode4_bad_checksum n20 ver4 h5 hin'
    rw [← cv]
    intro z; apply (bne_iff_ne).mp hbad; exact UScalar.eq_of_val_eq (by rw [z]; rfl)
  rename_i hgood
  have csum : ChecksumVerifies ((wire p.val).take (v4HeaderLen (wire p.val))) := by
    rw [← cv]
    have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr hgood)
    rw [this]; rfl
  step with be16_spec as ⟨t16, ht16⟩
  step as ⟨tl, htl⟩
  have htlv : tl.val = v4TotalLength (wire p.val) := by
    rw [htl, U16.cast_Usize_val_eq, ht16]; rfl
  split
  · rename_i hsmall
    simp only [WP.spec_ok, Agrees]
    exact decode4_bad_total_length n20 ver4 h5 hin' csum (by rw [← htlv, ← hhlv]; scalar_tac)
  rename_i hbig
  have h6 : ¬ v4TotalLength (wire p.val) < v4HeaderLen (wire p.val) := by
    rw [← htlv, ← hhlv]; scalar_tac
  split
  · rename_i hpast
    simp only [WP.spec_ok, Agrees]
    exact decode4_total_past_end n20 ver4 h5 hin' csum h6 (by rw [hB, ← htlv]; scalar_tac)
  rename_i hthere
  have h7 : ¬ (wire p.val).length < v4TotalLength (wire p.val) := by rw [hB, ← htlv]; scalar_tac
  obtain ⟨d4f, d4i, d4o⟩ := decode4_options n20 ver4 h5 hin' csum h6 h7
  have h20' : 20 ≤ hl.val := by rw [hhlv]; rw [v4HeaderLen]; omega
  have h60 : hl.val ≤ 60 := by rw [hhlv, v4HeaderLen, hihl]; omega
  have hpl : hl.val ≤ p.length := by scalar_tac
  have area : frame4 (wire p.val) = frameIpv4Options 20 (slice (wire p.val) 20 (hl.val - 20)) := by
    rw [hhlv]
  step with options_ok_spec p hl h20' h60 hpl as ⟨ok', hok⟩
  split
  · rename_i yes
    step with fields_spec p hl tl (by scalar_tac) as ⟨h, hh1, hh2, hf⟩
    obtain ⟨fe, os, ho⟩ := hok.mp yes
    rw [← area] at fe ho
    obtain ⟨d, hd⟩ := meaning_some (by omega) (by omega) (by rw [← htlv, ← hhlv]; omega)
      (by omega) fe ho
    exact ⟨d, d4o os d fe ho hd, by rw [hh1, hhlv], by rw [hh2, htlv], hf⟩
  · rename_i no
    simp only [WP.spec_ok, Agrees]
    have nok : ¬ ((frame4 (wire p.val)).error = none ∧
        ∃ os, interpretAll (frame4 (wire p.val)).items = .ok os) := by
      rw [area]; intro hh; exact no (hok.mpr hh)
    cases fe : (frame4 (wire p.val)).error with
    | some e =>
      obtain ⟨k, m⟩ := frame_error_kind _ _ e fe
      exact ⟨e, d4f e fe, k, m⟩
    | none =>
      cases hi : interpretAll (frame4 (wire p.val)).items with
      | error e =>
        obtain ⟨q, r, mem, err⟩ := interpretAll_error hi
        obtain ⟨k, m⟩ := optionErrors_kind q r false e err
        exact ⟨e, d4i e fe hi, k, m⟩
      | ok os => exact absurd ⟨fe, os, hi⟩ nok

theorem decode_spec (p : Slice U8) :
    ipv4.decode p .Receive ⦃ r => Agrees (wire p.val) r ⦄ := by
  have hB : (wire p.val).length = p.length := by simp [Slice.length]
  unfold ipv4.decode
  dsimp only
  split
  · rename_i h
    simp only [WP.spec_ok, Agrees]
    rw [header_min] at h
    exact decode4_short (by rw [hB]; scalar_tac)
  rename_i h20
  rw [header_min] at h20
  have hp20 : 20 ≤ p.length := by scalar_tac
  have n20 : ¬ (wire p.val).length < 20 := by rw [hB]; omega
  step with be32_spec p 0#usize (by scalar_tac) as ⟨w0, hw0⟩
  step as ⟨i1, hi1, _⟩
  step as ⟨first, hfirst⟩
  have b_lt : ∀ k, byteAt (wire p.val) k < 256 := byteAt_lt (wire p.val)
  have hw0_eq : w0.val = ((byteAt (wire p.val) 0 * 256 + byteAt (wire p.val) 1) * 256 +
      byteAt (wire p.val) 2) * 256 + byteAt (wire p.val) 3 := by
    simpa only [Nat.zero_add, Nat.reduceAdd] using hw0.trans (be32_eq (wire p.val) 0)
  have hu8 : 2 ^ UScalarTy.U8.numBits = 256 := rfl
  have hu16 : 2 ^ UScalarTy.U16.numBits = 65536 := rfl
  have b0 : byteAt (wire p.val) 0 = first.val := by
    have hb0 := b_lt 0; have hb1 := b_lt 1; have hb2 := b_lt 2; have hb3 := b_lt 3
    rw [hfirst, UScalar.cast_val_eq, hi1, Nat.shiftRight_eq_div_pow, hw0_eq, hu8]
    omega
  split
  · exact decode_other_spec p first hp20 b0
  rename_i h69
  have hf69 : first.val = 69 := by
    have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr h69)
    rw [this]; rfl
  have b0_69 : byteAt (wire p.val) 0 = 69 := b0.trans hf69
  have ver4 : v4Version (wire p.val) = 4 := by rw [v4Version, b0_69]
  have hihl : v4Ihl (wire p.val) = 5 := by rw [v4Ihl, b0_69]
  have h5 : ¬ v4Ihl (wire p.val) < 5 := by omega
  have hhlv : v4HeaderLen (wire p.val) = 20 := by rw [v4HeaderLen, hihl]
  have hin' : ¬ (wire p.val).length < v4HeaderLen (wire p.val) := by rw [hhlv]; exact n20
  step with be32_spec p 4#usize (by scalar_tac) as ⟨w1, hw1⟩
  step with be32_spec p 8#usize (by scalar_tac) as ⟨w2, hw2⟩
  step with be32_spec p 12#usize (by scalar_tac) as ⟨source, hsrc⟩
  step with be32_spec p 16#usize (by scalar_tac) as ⟨destination, hdst⟩
  simp only [lift, bind_ok]
  have f0 := core.convert.num.FromU64U32.from_val_eq w0
  have f1 := core.convert.num.FromU64U32.from_val_eq w1
  have f2 := core.convert.num.FromU64U32.from_val_eq w2
  have f3 := core.convert.num.FromU64U32.from_val_eq source
  have f4 := core.convert.num.FromU64U32.from_val_eq destination
  have l0 : w0.val < 2 ^ 32 := by have := w0.hBounds; simpa using this
  have l1 : w1.val < 2 ^ 32 := by have := w1.hBounds; simpa using this
  have l2 : w2.val < 2 ^ 32 := by have := w2.hBounds; simpa using this
  have l3 : source.val < 2 ^ 32 := by have := source.hBounds; simpa using this
  have l4 : destination.val < 2 ^ 32 := by have := destination.hBounds; simpa using this
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, hs3⟩
  step as ⟨sum, hsum⟩
  have hsum_val : sum.val = w0.val + w1.val + w2.val + source.val + destination.val := by omega
  step with CodecMeaning.of_total_spec sum as ⟨st, hst_odd, hst_sum⟩
  step with CodecMeaning.value_spec st as ⟨ck, hck⟩
  have hfold : Wire.foldCarries sum.val = Wire.onesSum (toWire ((wire p.val).take 20)) := by
    have htw : toWire ((wire p.val).take 20) = p.val.take 20 := by
      rw [← List.map_take]
      exact IpCodecWire.toWire_octets (p.val.take 20)
    rw [htw, hsum_val, hw0, hw1, hw2, hsrc, hdst]
    exact foldCarries_five_be32 p.val (by simpa [Slice.length] using hp20)
  have cv : ck.val = 0 ↔ ChecksumVerifies ((wire p.val).take (v4HeaderLen (wire p.val))) := by
    rw [hhlv, ChecksumVerifies, hck]
    simp only [CodecMeaning.pendingSum, hst_odd]
    rw [hst_sum, hfold]
    have hlt : Wire.onesSum (toWire ((wire p.val).take 20)) < 65536 := Wire.foldCarries_lt _
    omega
  split
  · rename_i hbad
    simp only [WP.spec_ok, Agrees]
    apply decode4_bad_checksum n20 ver4 h5 hin'
    rw [← cv]
    intro z; apply (bne_iff_ne).mp hbad; exact UScalar.eq_of_val_eq (by rw [z]; rfl)
  rename_i hgood
  have csum : ChecksumVerifies ((wire p.val).take (v4HeaderLen (wire p.val))) := by
    rw [← cv]
    have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr hgood)
    rw [this]; rfl
  have hw0_lo : (w0 &&& 65535#u32).val = v4TotalLength (wire p.val) := by
    rw [UScalar.val_and, show (65535#u32 : U32).val = 2 ^ 16 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, hw0_eq, v4TotalLength, be16_eq]
    have hb2 := b_lt 2; have hb3 := b_lt 3
    simp only [Nat.reduceAdd]
    omega
  have htlv : (UScalar.cast .Usize (w0 &&& 65535#u32)).val = v4TotalLength (wire p.val) := by
    rw [UScalar.cast_val_eq, hw0_lo]
    have hb2 := b_lt 2; have hb3 := b_lt 3
    have htl_lt : v4TotalLength (wire p.val) < 65536 := by
      rw [v4TotalLength, be16_eq]; simp only [Nat.reduceAdd]; omega
    have husize : 65536 ≤ 2 ^ UScalarTy.Usize.numBits := by
      simp only [UScalarTy.numBits]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
    exact Nat.mod_eq_of_lt (by omega)
  split
  · rename_i hsmall
    simp only [WP.spec_ok, Agrees]
    rw [header_min] at hsmall
    exact decode4_bad_total_length n20 ver4 h5 hin' csum (by rw [hhlv, ← htlv]; scalar_tac)
  rename_i hbig
  rw [header_min] at hbig
  have h6 : ¬ v4TotalLength (wire p.val) < v4HeaderLen (wire p.val) := by
    rw [hhlv, ← htlv]; scalar_tac
  split
  · rename_i hpast
    simp only [WP.spec_ok, Agrees]
    exact decode4_total_past_end n20 ver4 h5 hin' csum h6 (by rw [hB, ← htlv]; scalar_tac)
  rename_i hthere
  have h7 : ¬ (wire p.val).length < v4TotalLength (wire p.val) := by rw [hB, ← htlv]; scalar_tac
  obtain ⟨_, _, d4o⟩ := decode4_options n20 ver4 h5 hin' csum h6 h7
  step as ⟨i15, hi15, _⟩
  step as ⟨i18, hi18, _⟩
  step as ⟨i24, hi24, _⟩
  step as ⟨i26, hi26, _⟩
  simp only [WP.spec_ok, Agrees]
  have fe : (frame4 (wire p.val)).error = none := by
    simp [frame4, hhlv, slice, frameIpv4Options]
  have ho : interpretAll (frame4 (wire p.val)).items = .ok [] := by
    simp [frame4, hhlv, slice, frameIpv4Options, interpretAll]
  obtain ⟨d, hd⟩ := meaning_some (by omega) (by omega) (by omega) (by omega) fe ho
  have hw1_eq : w1.val = ((byteAt (wire p.val) 4 * 256 + byteAt (wire p.val) 5) * 256 +
      byteAt (wire p.val) 6) * 256 + byteAt (wire p.val) 7 := by
    simpa only [Nat.reduceAdd] using hw1.trans (be32_eq (wire p.val) 4)
  have hw2_eq : w2.val = ((byteAt (wire p.val) 8 * 256 + byteAt (wire p.val) 9) * 256 +
      byteAt (wire p.val) 10) * 256 + byteAt (wire p.val) 11 := by
    simpa only [Nat.reduceAdd] using hw2.trans (be32_eq (wire p.val) 8)
  have hflags : (UScalar.cast .U16 (w1 &&& 65535#u32)).val =
      byteAt (wire p.val) 6 * 256 + byteAt (wire p.val) 7 := by
    rw [UScalar.cast_val_eq, UScalar.val_and, show (65535#u32 : U32).val = 2 ^ 16 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, hw1_eq, hu16]
    have hb6 := b_lt 6; have hb7 := b_lt 7
    omega
  refine ⟨d, d4o [] d fe ho hd, by rw [header_min, hhlv]; rfl, htlv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- tos
    rw [UScalar.cast_val_eq, UScalar.val_and, show (255#u32 : U32).val = 2 ^ 8 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, hi15, Nat.shiftRight_eq_div_pow, hw0_eq, hu8, v4Tos]
    have hb0 := b_lt 0; have hb1 := b_lt 1; have hb2 := b_lt 2; have hb3 := b_lt 3
    omega
  · -- identification
    rw [UScalar.cast_val_eq, hi18, Nat.shiftRight_eq_div_pow, hw1_eq, hu16, v4Identification, be16_eq]
    have hb4 := b_lt 4; have hb5 := b_lt 5; have hb6 := b_lt 6; have hb7 := b_lt 7
    simp only [Nat.reduceAdd]
    omega
  · -- reserved
    rw [flag_bit _ 32768#u16 7 (by simp) (by omega) _ _ (b_lt 6) (b_lt 7) hflags]
    simp [v4ReservedFlag]
  · -- dont_fragment
    rw [flag_bit _ 16384#u16 6 (by simp) (by omega) _ _ (b_lt 6) (b_lt 7) hflags]
    simp [v4DF]
  · -- more_fragments
    rw [flag_bit _ 8192#u16 5 (by simp) (by omega) _ _ (b_lt 6) (b_lt 7) hflags]
    simp [v4MF]
  · -- fragment_offset
    rw [UScalar.val_and, show (8191#u16 : U16).val = 2 ^ 13 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, hflags, v4FragmentOffset, be16_eq]
  · -- ttl
    rw [UScalar.cast_val_eq, hi24, Nat.shiftRight_eq_div_pow, hw2_eq, hu8, v4Ttl]
    have hb8 := b_lt 8; have hb9 := b_lt 9; have hb10 := b_lt 10; have hb11 := b_lt 11
    omega
  · -- protocol
    rw [UScalar.cast_val_eq, UScalar.val_and, show (255#u32 : U32).val = 2 ^ 8 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, hi26, Nat.shiftRight_eq_div_pow, hw2_eq, hu8, v4Protocol]
    have hb8 := b_lt 8; have hb9 := b_lt 9; have hb10 := b_lt 10; have hb11 := b_lt 11
    omega
  · -- checksum
    rw [UScalar.cast_val_eq, UScalar.val_and, show (65535#u32 : U32).val = 2 ^ 16 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, hw2_eq, hu16, v4Checksum, be16_eq]
    have hb10 := b_lt 10; have hb11 := b_lt 11
    simp only [Nat.reduceAdd]
    omega
  · -- source
    rw [hsrc]; rfl
  · -- destination
    rw [hdst]; rfl

/-! ## The top theorem -/

/-- The data of the datagram `ipv4Meaning` gives: the octets from the header's
end to Total Length. -/
theorem meaning_payload {B : Bytes} {d : Ipv4Datagram} (h : ipv4Meaning B = some d) :
    d.payload = slice B (v4HeaderLen B) (v4TotalLength B - v4HeaderLen B) := by
  unfold ipv4Meaning at h
  dsimp only at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- RFC 791 3.1 and 3.2, RFC 1122 3.2.1.1 and 3.2.1.2, receiving a datagram:
`ipv4::decode` over the octets the link hands up refuses exactly the octets
that break a rule a receiver must reject for (`Ipv4MustReject`), naming the
rule (a datagram cut short, a version other than 4, an IHL below five, a
header checksum that fails, Total Length below the header, an option that
does not frame or breaks a rule of its definition); and accepts every other,
with its meaning (`ipv4Meaning`): the header trusted (`V4HeaderTrusted`),
Total Length within the octets, the data the octets from the header's end
to Total Length, and every field of the header read as the spec reads the
octets. A rule a receiver may reject for (the reserved flag, a misaligned
fragment, a repeated option, two source routes, padding not zero) it leaves
to its caller: RFC 791 3.2, a receiver "must accept any datagram that it
can interpret". -/
theorem ipv4_header_decode (p : Slice U8) :
    ipv4.decode p .Receive ⦃ r =>
      match r with
      | .Ok h =>
        (∀ e, Ipv4HasError (wire p.val) e → e.mandatory = false) ∧
        V4HeaderTrusted (wire p.val) ∧
        v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val) ∧
        v4TotalLength (wire p.val) ≤ (wire p.val).length ∧
        (∃ d, ipv4Meaning (wire p.val) = some d ∧
          d.payload = slice (wire p.val) h.header_len.val (h.total_len.val - h.header_len.val)) ∧
        h.header_len.val = v4HeaderLen (wire p.val) ∧ h.total_len.val = v4TotalLength (wire p.val) ∧
        h.tos.val = v4Tos (wire p.val) ∧ h.identification.val = v4Identification (wire p.val) ∧
        h.reserved = v4ReservedFlag (wire p.val) ∧ h.dont_fragment = v4DF (wire p.val) ∧
        h.more_fragments = v4MF (wire p.val) ∧
        h.fragment_offset.val = v4FragmentOffset (wire p.val) ∧ h.ttl.val = v4Ttl (wire p.val) ∧
        h.protocol.val = v4Protocol (wire p.val) ∧ h.checksum.val = v4Checksum (wire p.val) ∧
        h.source.val = v4Src (wire p.val) ∧ h.destination.val = v4Dst (wire p.val)
      | .Err e =>
        Ipv4MustReject (wire p.val) ∧
        match e with
        | .Truncated => Ipv4HasError (wire p.val) .truncated
        | .BadVersion => Ipv4HasError (wire p.val) .badVersion
        | .BadIhl => Ipv4HasError (wire p.val) .badIhl
        | .BadChecksum => Ipv4HasError (wire p.val) .badChecksum
        | .BadTotalLength => Ipv4HasError (wire p.val) .badTotalLength
        | .Option => ∃ q, Ipv4HasError (wire p.val) (.optionNoLength q) ∨
            Ipv4HasError (wire p.val) (.optionBadLength q) ∨
            Ipv4HasError (wire p.val) (.optionBadPointer q) ∨
            Ipv4HasError (wire p.val) (.optionBadFlag q) ∨
            Ipv4HasError (wire p.val) (.optionNoRoom q) ⦄ := by
  apply WP.spec_mono (decode_spec p)
  intro r hr
  have c := decode4_contract
  cases r with
  | Ok h =>
    obtain ⟨d, hd, hhl, htl, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hr
    obtain ⟨len, ver, ihl, hl, sum, hlt, tl, -, -, md⟩ := decode4_ok hd
    refine ⟨?_, ⟨len, ver, ihl, hl, sum⟩, hlt, tl, ⟨d, md, ?_⟩, hhl, htl,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩
    · intro e he
      cases m : e.mandatory with
      | false => rfl
      | true =>
        obtain ⟨e', h'⟩ := c.rejects_when_required _ ⟨e, he, m⟩
        rw [hd] at h'
        cases h'
    · rw [meaning_payload md, hhl, htl]
  | Err e =>
    cases e with
    | Truncated => have := c.rejects_for_real_errors _ _ hr; exact ⟨⟨_, this, rfl⟩, this⟩
    | BadVersion => have := c.rejects_for_real_errors _ _ hr; exact ⟨⟨_, this, rfl⟩, this⟩
    | BadIhl => have := c.rejects_for_real_errors _ _ hr; exact ⟨⟨_, this, rfl⟩, this⟩
    | BadChecksum => have := c.rejects_for_real_errors _ _ hr; exact ⟨⟨_, this, rfl⟩, this⟩
    | BadTotalLength => have := c.rejects_for_real_errors _ _ hr; exact ⟨⟨_, this, rfl⟩, this⟩
    | Option =>
      obtain ⟨e, he, k, m⟩ := hr
      have real := c.rejects_for_real_errors _ _ he
      refine ⟨⟨e, real, m⟩, ?_⟩
      cases e <;> simp [optionKind, Ipv4Error.mandatory] at k m
      · exact ⟨_, Or.inl real⟩
      · exact ⟨_, Or.inr (Or.inl real)⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inl real))⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl real)))⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr real)))⟩

#print axioms ipv4_header_decode

/-- RFC 791 3.1 ("Total Length is the length of the datagram") and 3.2, a
whole datagram: `ipv4::decode` refuses every datagram a receiver must reject
(`Ipv4MustReject`) and accepts every one that breaks no rule
(`Ipv4Valid`). -/
theorem ipv4_datagram_decode (p : Slice U8) :
    ipv4.decode p .Receive ⦃ r =>
      (Ipv4MustReject (wire p.val) → ∃ e, r = .Err e) ∧
      (Ipv4Valid (wire p.val) → ∃ h, r = .Ok h) ⦄ := by
  apply WP.spec_mono (ipv4_header_decode p)
  intro r hr
  cases r with
  | Ok h =>
    refine ⟨fun ⟨e, he, m⟩ => ?_, fun _ => ⟨h, rfl⟩⟩
    rw [hr.1 e he] at m
    cases m
  | Err e =>
    refine ⟨fun _ => ⟨e, rfl⟩, fun v => ?_⟩
    obtain ⟨⟨e', he', -⟩, -⟩ := hr
    exact absurd he' (v e')

#print axioms ipv4_datagram_decode

end Ipv4Decode
