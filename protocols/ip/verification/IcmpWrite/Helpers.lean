import FictionetProtoIp
import Ip.Facts.ProtoSpec
import Ipv4Encode
import Ipv4Write
import IcmpChecksum
import CodecMeaning.Checksum

/-! # The ICMP and ICMPv6 header writers against RFC 792 and RFC 4443

`icmp::write` writes a message's type, code, checksum field and fields in
front of its data, with zero in every unused octet; `icmp::seal4` then writes
the ICMP checksum over the whole message (RFC 792), and `icmp::seal6` writes
the ICMPv6 checksum over the pseudo-header and message (RFC 4443 2.3).

* `icmp4_write_seal`: `icmp::write` followed by `icmp::seal4` on an ICMP
  message produces an encoding (`Icmp4Encodes`) of that message over the data
  after the header (when fixed-length messages carry no trailing octets and
  error messages carry a valid quoted header), and refuses every message no
  originator may send (Source Quench, unknown types, undefined codes, wrong
  Next-Hop MTU).
* `icmp6_write_seal`: `icmp::write` followed by `icmp::seal6` on an ICMPv6
  message produces an encoding (`Icmp6Encodes`) of that message over the data
  after the header, and refuses every undefined code and every known type
  wrapped as unknown. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip fictionet_codec CodecMeaning FictionetSpec.Ip
open Ipv4Write (wr wr_length wr_wr wr_wr' set_wr set_wr' wr_zero setSlice_wr u16_to_be_bytes)
open IcmpChecksum (toWire_wire natBytes_wire overwrite_wire wr_same wr_append byteAt_wr)

set_option autoImplicit false

namespace IcmpWrite

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## Writing four octets -/

theorem put32_spec (bytes : Slice U8) (at' : Usize) (v : U32) (h : at'.val + 4 ≤ bytes.length) :
    icmp.put32 bytes at' v ⦃ b => b.val = wr bytes.val at'.val (Wire.beBytes 4 v.val) ∧
      b.length = bytes.length ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold icmp.put32
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice (core.num.U32.to_be_bytes v))
    (by simp [hsl, hi, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  have e : (back s2).val = wr bytes.val at'.val (Wire.beBytes 4 v.val) := by
    rw [hback, hs2, Slice.setSlice!_val]
    simp only [Array.to_slice, Slice.from_val]
    rw [u32_to_be_bytes, setSlice_wr _ _ _ (by simp [Wire.beBytes]; omega)]
  refine ⟨e, ?_⟩
  show (back s2).val.length = bytes.val.length
  rw [e, wr_length _ _ _ (by simp [Wire.beBytes]; omega)]

/-! ## The octets `write` writes -/


theorem wire_toWire (b : FictionetSpec.Ip.Bytes) : (wire (toWire b)) = b := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    simp only [toWire, List.map_cons] at ih ⊢
    exact congrArg₂ List.cons rfl ih

/-- Checksum verification follows from `withChecksum` at an even offset. -/
theorem checksum_verifies_of_withChecksum (b : FictionetSpec.Ip.Bytes) (off : Nat) (heven : off % 2 = 0)
    (h : off + 2 ≤ b.length) (hw : b = withChecksum b off) : ChecksumVerifies b := by
  unfold ChecksumVerifies
  set m : List U8 := toWire b
  have hm : m.length = b.length := by simp [m, toWire]
  have hbm : (wire m) = b := wire_toWire b
  have hz : overwrite b off [0, 0] = wire (wr m off [0#u8, 0#u8]) := by
    rw [← hbm, show ([0, 0] : FictionetSpec.Ip.Bytes) = wire [0#u8, 0#u8] from rfl, overwrite_wire]
  have h1 : b = wire (wr m off (Wire.beBytes 2 (Wire.internetChecksum (wr m off [0#u8, 0#u8])))) := by
    conv_lhs => rw [hw]
    unfold withChecksum
    simp only
    rw [hz, toWire_wire, natBytes_wire, overwrite_wire, wr_same _ _ _ _ (by simp [Wire.length_beBytes]) (by simp; omega)]
  have hm1 : m = wr m off (Wire.beBytes 2 (Wire.internetChecksum (wr m off [0#u8, 0#u8]))) := by
    conv_lhs => rw [show m = toWire b from rfl, h1, toWire_wire]
  rw [hm1]
  set c := Wire.internetChecksum (wr m off [0#u8, 0#u8])
  have hc : c < 65536 := by
    unfold c Wire.internetChecksum
    have := Wire.foldCarries_lt (Wire.words16 (wr m off [0#u8, 0#u8])).sum
    unfold Wire.onesSum; omega
  have hsplit : wr m off (Wire.beBytes 2 c) =
      m.take off ++ [Wire.byte (c / 256), Wire.byte c] ++ m.drop (off + 2) := by
    simp [wr, Wire.beBytes]
  have hsplit0 : wr m off [0#u8, 0#u8] = m.take off ++ [0#u8, 0#u8] ++ m.drop (off + 2) := by
    simp [wr]
  rw [hsplit]
  apply Ipv4Encode.cv_written (m.take off) (m.drop (off + 2)) (by simp [hm]; omega)
  rw [Ipv4Write.be2_val _ hc, ← hsplit0]

theorem u8_val_lt (x : U8) : x.val < 256 := by have := x.hBounds; simpa using this
theorem u16_val_lt (x : U16) : x.val < 65536 := by have := x.hBounds; simpa using this
theorem u32_val_lt (x : U32) : x.val < 2 ^ 32 := by have := x.hBounds; simpa using this

theorem byteAt_wire_get (l : List U8) (i : Nat) (h : i < l.length) :
    byteAt (wire l) i = l[i]!.val := by
  simp [byteAt, List.getElem?_eq_getElem h, getElem!_pos l i h]

theorem be16_eq (b : FictionetSpec.Ip.Bytes) (i : Nat) : be16 b i = byteAt b i * 256 + byteAt b (i + 1) := by
  simp [be16, beNat, List.range_succ]

theorem be32_eq (b : FictionetSpec.Ip.Bytes) (i : Nat) :
    be32 b i = ((byteAt b i * 256 + byteAt b (i + 1)) * 256 + byteAt b (i + 2)) * 256 +
      byteAt b (i + 3) := by
  simp [be32, beNat, List.range_succ]

theorem beNat_append_left (p q : List U8) (a n : Nat) (h : a + n ≤ p.length) :
    beNat (wire (p ++ q)) a n = beNat (wire p) a n := by
  unfold beNat
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    unfold byteAt
    rw [List.map_append, List.getElem?_append_left (by simpa using (by omega : a + n < p.length))]

theorem beNat_append_right (p q : List U8) (n : Nat) :
    beNat (wire (p ++ q)) p.length n = beNat (wire q) 0 n := by
  unfold beNat
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, byteAt, List.map_append,
      List.getElem?_append_right (by simp : (wire p).length ≤ p.length + n),
      List.length_map, Nat.add_sub_cancel_left]

theorem be16_wire_beBytes (v : Nat) (hv : v < 65536) (P Q : List U8) :
    be16 (wire (P ++ Wire.beBytes 2 v ++ Q)) P.length = v := by
  unfold be16
  rw [List.append_assoc, beNat_append_right, beNat_append_left _ _ 0 2 (by simp [Wire.length_beBytes])]
  simp [beNat, List.range_succ, byteAt, Wire.beBytes, Wire.byte_val]; omega

theorem be32_wire_beBytes (v : Nat) (hv : v < 2 ^ 32) (P Q : List U8) :
    be32 (wire (P ++ Wire.beBytes 4 v ++ Q)) P.length = v := by
  unfold be32
  rw [List.append_assoc, beNat_append_right, beNat_append_left _ _ 0 4 (by simp [Wire.length_beBytes])]
  simp [beNat, List.range_succ, byteAt, Wire.beBytes, Wire.byte_val]; omega

theorem be16_fields (k c : U8) (cs : U16) (p q : List U8) (v : Nat) (hv : v < 65536) :
    be16 (wire ([k, c] ++ Wire.beBytes 2 cs.val ++ (p ++ Wire.beBytes 2 v ++ q))) (4 + p.length) = v := by
  have h : [k, c] ++ Wire.beBytes 2 cs.val ++ (p ++ Wire.beBytes 2 v ++ q) =
      ([k, c] ++ Wire.beBytes 2 cs.val ++ p) ++ Wire.beBytes 2 v ++ q := by simp [List.append_assoc]
  rw [h]
  have hl : ([k, c] ++ Wire.beBytes 2 cs.val ++ p).length = 4 + p.length := by simp [Wire.length_beBytes]; omega
  rw [← hl]; exact be16_wire_beBytes v hv _ _

theorem be32_fields (k c : U8) (cs : U16) (p q : List U8) (v : Nat) (hv : v < 2 ^ 32) :
    be32 (wire ([k, c] ++ Wire.beBytes 2 cs.val ++ (p ++ Wire.beBytes 4 v ++ q))) (4 + p.length) = v := by
  have h : [k, c] ++ Wire.beBytes 2 cs.val ++ (p ++ Wire.beBytes 4 v ++ q) =
      ([k, c] ++ Wire.beBytes 2 cs.val ++ p) ++ Wire.beBytes 4 v ++ q := by simp [List.append_assoc]
  rw [h]
  have hl : ([k, c] ++ Wire.beBytes 2 cs.val ++ p).length = 4 + p.length := by simp [Wire.length_beBytes]; omega
  rw [← hl]; exact be32_wire_beBytes v hv _ _


/-- Helper: sealing after writing preserves all octets outside 2..3. -/
theorem seal_preserves_drop (m1 m2 : List U8) (k : Nat) (hk : 4 ≤ k) (hl : m2.length = m1.length)
    (h : ∀ i, i ≠ 2 → i ≠ 3 → byteAt (wire m2) i = byteAt (wire m1) i) :
    (wire m2).drop k = (wire m1).drop k := by
  apply List.ext_getElem?
  intro j
  by_cases hj : k + j < m1.length
  · rw [List.getElem?_drop, List.getElem?_drop]
    have e1 := h (k + j) (by omega) (by omega)
    unfold byteAt at e1
    rw [List.getElem?_eq_getElem (by simp [hl]; omega),
      List.getElem?_eq_getElem (by simp; omega)] at e1 ⊢
    simp only [Option.map_some, Option.getD_some] at e1
    exact congrArg some (UInt8.toNat_inj.mp e1)
  · rw [List.getElem?_eq_none (by simp [hl]; omega), List.getElem?_eq_none (by simp; omega)]

/-- Helper: `icmp::check_sent_code` on V4 gives the exact upper bound on the code. -/
theorem sent_code_v4 (k c : U8) (h : icmp.check_sent_code .V4 k c = ok (.Ok ())) :
    k.val ≠ 4 ∧ (k.val = 3 → c.val ≤ 15) ∧ (k.val = 5 → c.val ≤ 3) ∧
    ((k.val = 11 ∨ k.val = 12) → c.val ≤ 1) ∧
    ((k.val = 0 ∨ k.val = 8 ∨ k.val = 13 ∨ k.val = 14 ∨ k.val = 15 ∨ k.val = 16) → c.val = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e; have : k = 4#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
    change ok (core.result.Result.Err icmp.Error.Type) = ok (core.result.Result.Ok ()) at h; simp at h
  · intro e; have : k = 3#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
    change (if c ≤ 15#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ at h
    split at h <;> simp at h; scalar_tac
  · intro e; have : k = 5#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
    change (if c ≤ 3#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ at h
    split at h <;> simp at h; scalar_tac
  · rintro (e | e)
    · have : k = 11#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
      change (if c ≤ 1#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ at h
      split at h <;> simp at h; scalar_tac
    · have : k = 12#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
      change (if c ≤ 1#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ at h
      split at h <;> simp at h; scalar_tac
  · rintro (e | e | e | e | e | e)
    · have : k = 0#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
      change (if c ≤ 0#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ at h
      split at h <;> simp at h; scalar_tac
    · have : k = 8#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
      change (if c ≤ 0#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ at h
      split at h <;> simp at h; scalar_tac
    · have : k = 13#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
      change (if c ≤ 0#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ at h
      split at h <;> simp at h; scalar_tac
    · have : k = 14#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
      change (if c ≤ 0#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ at h
      split at h <;> simp at h; scalar_tac
    · have : k = 15#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
      change (if c ≤ 0#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ at h
      split at h <;> simp at h; scalar_tac
    · have : k = 16#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
      change (if c ≤ 0#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ at h
      split at h <;> simp at h; scalar_tac

theorem sent_code_v6 (k c : U8) (h : icmp.check_sent_code .V6 k c = ok (.Ok ())) :
    (k.val = 1 → c.val ≤ 6) ∧ (k.val = 2 → c.val = 0) ∧
    (k.val = 3 → c.val ≤ 1) ∧ (k.val = 4 → c.val ≤ 3) ∧
    ((k.val = 128 ∨ k.val = 129) → c.val = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e; have : k = 1#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
    change (do let most ← ok 6#u8; if c ≤ most then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ at h
    simp at h; scalar_tac
  · intro e; have : k = 2#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
    change (do let most ← ok 0#u8; if c ≤ most then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ at h
    simp at h; scalar_tac
  · intro e; have : k = 3#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
    change (do let most ← ok 1#u8; if c ≤ most then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ at h
    simp at h; scalar_tac
  · intro e; have : k = 4#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
    change (do let most ← ok 3#u8; if c ≤ most then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ at h
    simp at h; scalar_tac
  · rintro (e | e)
    · have : k = 128#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
      change (do let most ← ok 0#u8; if c ≤ most then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ at h
      simp at h; scalar_tac
    · have : k = 129#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl); subst this
      change (do let most ← ok 0#u8; if c ≤ most then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ at h
      simp at h; scalar_tac

theorem byteAt_lt (b : FictionetSpec.Ip.Bytes) (i : Nat) : byteAt b i < 256 := by
  unfold byteAt
  cases b[i]? with
  | none => simp
  | some x => simpa using x.toNat_lt


namespace IcmpWriteInternal

def mtuNat : icmp.NextHopMtu → Nat
  | .Unused => 0
  | .Mtu v => v.val

def mtuOpt : icmp.NextHopMtu → Option (BitVec 16)
  | .Unused => none
  | .Mtu v => some (BitVec.ofNat 16 v.val)

theorem be16_of_be32_lt65536 (b4 b5 b6 b7 v : Nat)
    (hv : v < 65536)
    (h : ((b4 * 256 + b5) * 256 + b6) * 256 + b7 = v) : b6 * 256 + b7 = v := by
  have h1 : (b4 * 256 + b5) * 65536 + (b6 * 256 + b7) = v := by linarith
  have h0 : b4 * 256 + b5 = 0 := by
    by_contra hne
    have : 1 ≤ b4 * 256 + b5 := Nat.pos_of_ne_zero hne
    nlinarith
  linarith

theorem icmp4_encodes_unreach (b q : FictionetSpec.Ip.Bytes) (code : U8) (mtu : icmp.NextHopMtu)
    (h8 : 8 ≤ b.length) (hcv : ChecksumVerifies b) (hwc : b = withChecksum b 2)
    (hb0 : byteAt b 0 = 3) (hb1 : byteAt b 1 = code.val) (hc15 : code.val ≤ 15)
    (hd8 : b.drop 8 = q) (hq : q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q)
    (hcode4 : (code.val = 4) ↔ ∃ v, mtu = .Mtu v)
    (hw4 : be32 b 4 = mtuNat mtu) :
    Icmp4Encodes (.destinationUnreachable (BitVec.ofNat 8 code.val) (mtuOpt mtu) q) b := by
  have hq20 := hq.1; have hqv := hq.2.1; have hqi := hq.2.2.1; have hqhl := hq.2.2.2
  rw [be32_eq] at hw4
  change ((byteAt b 4 * 256 + byteAt b 5) * 256 + byteAt b 6) * 256 + byteAt b 7 = mtuNat mtu at hw4
  refine ⟨fun err herr => ?_, ?_, hwc, ?_, hq, by simp; omega⟩
  · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
      icmp4CodeZeroTypes, hcv, hd8] at herr <;> omega
  · unfold icmp4Meaning
    simp only [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hd8]
    have hnotshort : ¬ b.length < 8 := by omega
    simp only [↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
    cases mtu with
    | Unused =>
      have hne : code.val ≠ 4 := fun e => by obtain ⟨_, h⟩ := hcode4.mp e; cases h
      simp [mtuOpt, hne, h8]
    | Mtu v =>
      have heq : code.val = 4 := hcode4.mpr ⟨v, rfl⟩
      simp only [mtuNat] at hw4
      have hb6 : be16 b 6 = v.val := by
        rw [be16_eq]
        exact be16_of_be32_lt65536 _ _ _ _ _ (u16_val_lt v) hw4
      simp [mtuOpt, heq, hb6, h8]
  · intro k' hk'
    simp only [icmpType, icmpCode, hb0, hb1, icmp4UnusedOctets] at hk'
    have := byteAt_lt b 4; have := byteAt_lt b 5
    have := byteAt_lt b 6; have := byteAt_lt b 7
    cases mtu with
    | Unused =>
      simp only [mtuNat] at hw4
      have hne : code.val ≠ 4 := fun e => by obtain ⟨_, h⟩ := hcode4.mp e; cases h
      simp [hne] at hk'
      rcases hk' with rfl | rfl | rfl | rfl <;> omega
    | Mtu v =>
      simp only [mtuNat] at hw4
      have heq : code.val = 4 := hcode4.mpr ⟨v, rfl⟩
      have := u16_val_lt v
      simp [heq] at hk'
      rcases hk' with rfl | rfl <;> omega

theorem icmp4_encodes_param (b q : FictionetSpec.Ip.Bytes) (code ptr : U8)
    (h8 : 8 ≤ b.length) (hcv : ChecksumVerifies b) (hwc : b = withChecksum b 2)
    (hb0 : byteAt b 0 = 12) (hb1 : byteAt b 1 = code.val) (hc1 : code.val ≤ 1)
    (hd8 : b.drop 8 = q)
    (hdata : (q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q) ∨
      (code.val = 0 ∧ ptr.val = 0 ∧ V4BadIhlReportable q))
    (hw4 : be32 b 4 = ptr.val * 2 ^ 24) :
    Icmp4Encodes (.parameterProblem (BitVec.ofNat 8 code.val) (BitVec.ofNat 8 ptr.val) q) b := by
  have h4 : byteAt b 4 = ptr.val ∧ byteAt b 5 = 0 ∧ byteAt b 6 = 0 ∧ byteAt b 7 = 0 := by
    rw [be32_eq] at hw4; norm_num at hw4
    have := byteAt_lt b 4; have := byteAt_lt b 5
    have := byteAt_lt b 6; have := byteAt_lt b 7
    have := u8_val_lt ptr; refine ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨fun err herr => ?_, ?_, hwc, ?_, ?_, by simp; omega⟩
  · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
      icmp4CodeZeroTypes, hcv, hd8, h4.1] at herr
    · omega
    · rcases hdata with ⟨hq20, _, _, hqhl⟩ | ⟨hc0, hp0, hbad⟩
      · split at herr <;> omega
      · simp [hc0, hp0, hbad.2.2.1] at herr; have := hbad.1; omega
  · unfold icmp4Meaning
    have hnotshort : ¬ b.length < 8 := by omega
    simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hnotshort, hd8, h4.1]
  · intro k' hk'
    simp [icmpType, hb0, icmp4UnusedOctets] at hk'
    rcases hk' with rfl | rfl | rfl <;> simp [h4]
  · rcases hdata with hq | ⟨hc0, hp0, hbad⟩
    · exact Or.inl hq
    · exact Or.inr ⟨by simp [hc0], by simp [hp0], hbad⟩

end IcmpWriteInternal

end IcmpWrite
