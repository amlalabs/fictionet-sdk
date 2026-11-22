import FictionetProtoIp
import IpCodecWire
import IpProtoSpec
import IpReceive4
import Ipv4Options
import Ipv4HeaderRfc
import Ipv4Encode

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

theorem d4_short {B : Bytes} (h : B.length < 20) : decode4 B = .error .truncated := by
  unfold decode4; simp [h]

theorem d4_version {B : Bytes} (h1 : ¬ B.length < 20) (h2 : v4Version B ≠ 4) :
    decode4 B = .error .badVersion := by
  unfold decode4; simp [h1, h2]

theorem d4_ihl {B : Bytes} (h1 : ¬ B.length < 20) (h2 : v4Version B = 4) (h3 : v4Ihl B < 5) :
    decode4 B = .error .badIhl := by
  unfold decode4; simp [h1, h2, h3]

theorem d4_cut {B : Bytes} (h1 : ¬ B.length < 20) (h2 : v4Version B = 4) (h3 : ¬ v4Ihl B < 5)
    (h4 : B.length < v4HeaderLen B) : decode4 B = .error .truncated := by
  unfold decode4; simp [h1, h2, h3, h4]

theorem d4_sum {B : Bytes} (h1 : ¬ B.length < 20) (h2 : v4Version B = 4) (h3 : ¬ v4Ihl B < 5)
    (h4 : ¬ B.length < v4HeaderLen B) (h5 : ¬ ChecksumVerifies (B.take (v4HeaderLen B))) :
    decode4 B = .error .badChecksum := by
  have h5' : ¬ Wire.onesSum (toWire (B.take (v4HeaderLen B))) = 65535 := h5
  unfold decode4; simp [h1, h2, h3, h4, h5']

theorem d4_total {B : Bytes} (h1 : ¬ B.length < 20) (h2 : v4Version B = 4) (h3 : ¬ v4Ihl B < 5)
    (h4 : ¬ B.length < v4HeaderLen B) (h5 : ChecksumVerifies (B.take (v4HeaderLen B)))
    (h6 : v4TotalLength B < v4HeaderLen B) : decode4 B = .error .badTotalLength := by
  unfold decode4
  have h5' : Wire.onesSum (toWire (B.take (v4HeaderLen B))) = 65535 := h5
  simp [h1, h2, h3, h4, h5', h6]

theorem d4_past {B : Bytes} (h1 : ¬ B.length < 20) (h2 : v4Version B = 4) (h3 : ¬ v4Ihl B < 5)
    (h4 : ¬ B.length < v4HeaderLen B) (h5 : ChecksumVerifies (B.take (v4HeaderLen B)))
    (h6 : ¬ v4TotalLength B < v4HeaderLen B) (h7 : B.length < v4TotalLength B) :
    decode4 B = .error .truncated := by
  unfold decode4
  have h5' : Wire.onesSum (toWire (B.take (v4HeaderLen B))) = 65535 := h5
  simp [h1, h2, h3, h4, h5', h6, h7]

theorem d4_options {B : Bytes} (h1 : ¬ B.length < 20) (h2 : v4Version B = 4) (h3 : ¬ v4Ihl B < 5)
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

theorem decode_spec (p : Slice U8) :
    ipv4.decode p .Receive ⦃ r => Agrees (wire p.val) r ⦄ := by
  have hB : (wire p.val).length = p.length := by simp [Slice.length]
  unfold ipv4.decode
  dsimp only
  split
  · rename_i h
    simp only [WP.spec_ok, Agrees]
    rw [header_min] at h
    exact d4_short (by rw [hB]; scalar_tac)
  rename_i h20
  rw [header_min] at h20
  have n20 : ¬ (wire p.val).length < 20 := by rw [hB]; scalar_tac
  step as ⟨first, hfirst⟩
  have b0 : byteAt (wire p.val) 0 = first.val := by
    rw [byteAt_w _ _ (by scalar_tac), hfirst]
    try simp [getElem!_pos p.val 0 (by scalar_tac)]
  step as ⟨v, hv, _⟩
  have hver : v4Version (wire p.val) = v.val := by
    rw [v4Version, b0, hv, Nat.shiftRight_eq_div_pow]
  split
  · rename_i hne
    simp only [WP.spec_ok, Agrees]
    apply d4_version n20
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
    apply d4_ihl n20 ver4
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
    exact d4_cut n20 ver4 h5 (by rw [hB, ← hhlv]; scalar_tac)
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
    apply d4_sum n20 ver4 h5 hin'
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
    exact d4_total n20 ver4 h5 hin' csum (by rw [← htlv, ← hhlv]; scalar_tac)
  rename_i hbig
  have h6 : ¬ v4TotalLength (wire p.val) < v4HeaderLen (wire p.val) := by
    rw [← htlv, ← hhlv]; scalar_tac
  split
  · rename_i hpast
    simp only [WP.spec_ok, Agrees]
    exact d4_past n20 ver4 h5 hin' csum h6 (by rw [hB, ← htlv]; scalar_tac)
  rename_i hthere
  have h7 : ¬ (wire p.val).length < v4TotalLength (wire p.val) := by rw [hB, ← htlv]; scalar_tac
  obtain ⟨d4f, d4i, d4o⟩ := d4_options n20 ver4 h5 hin' csum h6 h7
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

end Ipv4Decode
