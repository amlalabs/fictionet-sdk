import FictionetProtoIp
import IpProtoSpec
import IpCodecWire
import Ipv4Encode
import CodecMeaning.Checksum

/-! # The IPv4 header written in front of a datagram, against RFC 791 3.1

`ipv4::write` writes a twenty-octet header into the front of the octets of
a datagram. Whenever the octets hold a header and Total Length can say how
many they are, the octets it leaves are an encoding of a datagram
(`Ipv4Encodes`, the sender's rules of `rfc/ip`: every rule a sender keeps,
Total Length the octets, the header checksum as `withChecksum` writes it,
and the meaning) whose header carries the fields it was given, IHL 5, no
options, More Fragments clear and offset 0, and whose data is the octets
after the header, untouched (`ipv4_header_write`). Otherwise it writes
nothing.

The octets are written as `Ipv4Encode.encodes_of` takes them: the first ten,
the checksum, the addresses (`hdrList`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip fictionet_codec CodecMeaning FictionetSpec.Ip

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Ipv4Write

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-! ## Writing octets (from `TcpSegmentRfc`) -/

/-- `l` with the octets `w` written from `a` on. -/
def wr (l : List U8) (a : Nat) (w : List U8) : List U8 := l.take a ++ w ++ l.drop (a + w.length)

theorem wr_length (l : List U8) (a : Nat) (w : List U8) (h : a + w.length ≤ l.length) :
    (wr l a w).length = l.length := by
  simp [wr]; omega

theorem set_wr (l : List U8) (a : Nat) (x : U8) (h : a < l.length) : l.set a x = wr l a [x] := by
  unfold wr
  simp [List.set_eq_take_append_cons_drop, h]

theorem wr_wr (l : List U8) (a : Nat) (w1 w2 : List U8) (h : a + w1.length + w2.length ≤ l.length) :
    wr (wr l a w1) (a + w1.length) w2 = wr l a (w1 ++ w2) := by
  unfold wr
  have h1 : (l.take a).length = a := by simp; omega
  rw [List.take_append, List.take_append]
  simp [h1, List.drop_append, List.take_drop, List.drop_drop]
  have e1 : List.take (a + w1.length) (List.take a l) = List.take a l := by
    rw [List.take_take]; congr 1; omega
  have e2 : List.drop (a + w1.length + w2.length) (List.take a l) = [] :=
    List.drop_eq_nil_of_le (by simp; omega)
  have e3 : List.drop (a + w1.length + w2.length - a) w1 = [] := List.drop_eq_nil_of_le (by omega)
  have e4 : a + w1.length + (a + w1.length + w2.length - a - w1.length) = a + (w1.length + w2.length) := by
    omega
  rw [e1, e2, e3, e4]
  simp

theorem setSlice_wr (l w : List U8) (a : Nat) (h : a + w.length ≤ l.length) :
    l.setSlice! a w = wr l a w := by
  simp [List.setSlice!, wr, Nat.min_eq_left (by omega : w.length ≤ l.length - a)]

theorem u16_to_be_bytes (x : U16) :
    (core.num.U16.to_be_bytes x).val = Wire.beBytes 2 x.val := by
  have number : Wire.beNat (core.num.U16.to_be_bytes x).val = x.val := by
    have digits := core.num.U16.to_be_bytes.step_spec x
    simp only [lift, WP.spec_ok] at digits
    have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [digits, ← fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 16) (by decide)]
    rfl
  have bytes := Wire.beBytes_beNat (core.num.U16.to_be_bytes x).val
  have size : (core.num.U16.to_be_bytes x).val.length = 2 := by simp
  rw [size, number] at bytes
  exact bytes.symm

theorem put16_spec (bytes : Slice U8) (at' : Usize) (v : U16) (h : at'.val + 2 ≤ bytes.length) :
    ipv4.put16 bytes at' v ⦃ b => b.val = wr bytes.val at'.val (Wire.beBytes 2 v.val) ∧
      b.length = bytes.length ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold ipv4.put16
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice (core.num.U16.to_be_bytes v))
    (by simp [hsl, hi, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  have e : (back s2).val = wr bytes.val at'.val (Wire.beBytes 2 v.val) := by
    rw [hback, hs2, Slice.setSlice!_val]
    simp only [Array.to_slice, Slice.from_val]
    rw [u16_to_be_bytes, setSlice_wr _ _ _ (by simp [Wire.beBytes]; omega)]
  refine ⟨e, ?_⟩
  show (back s2).val.length = bytes.val.length
  rw [e, wr_length _ _ _ (by simp [Wire.beBytes]; omega)]

theorem put32_spec (bytes : Slice U8) (at' : Usize) (v : U32) (h : at'.val + 4 ≤ bytes.length) :
    ipv4.put32 bytes at' v ⦃ b => b.val = wr bytes.val at'.val (Wire.beBytes 4 v.val) ∧
      b.length = bytes.length ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold ipv4.put32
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

theorem wr_wr' (l : List U8) (a b : Nat) (w1 w2 : List U8) (hb : b = a + w1.length)
    (h : a + w1.length + w2.length ≤ l.length) : wr (wr l a w1) b w2 = wr l a (w1 ++ w2) := by
  subst hb; exact wr_wr l a w1 w2 h

theorem set_wr' (l : List U8) (a : Nat) (w : List U8) (x : U8) (b : Nat) (hb : b = a + w.length)
    (h : a + w.length + 1 ≤ l.length) : (wr l a w).set b x = wr l a (w ++ [x]) := by
  rw [set_wr _ _ _ (by rw [wr_length _ _ _ (by omega)]; omega), wr_wr' _ _ _ _ _ hb (by simp; omega)]

theorem wr_zero (l w : List U8) : wr l 0 w = w ++ l.drop w.length := by simp [wr]

/-- The checksum written over the two octets at ten of a header written from
the start. -/
theorem wr_over (l A Z C R : List U8) (hA : A.length = 10) (hZ : Z.length = 2)
    (hC : C.length = 2) :
    wr (wr l 0 (A ++ Z ++ R)) 10 C = wr l 0 (A ++ C ++ R) := by
  rw [wr_zero, wr_zero]
  have lw : (A ++ C ++ R).length = (A ++ Z ++ R).length := by simp [hA, hZ, hC]
  rw [lw]
  generalize l.drop (A ++ Z ++ R).length = rest
  unfold wr
  have e1 : (A ++ Z ++ R ++ rest).take 10 = A := by
    rw [List.append_assoc, List.append_assoc, List.take_left' hA]
  have e2 : (A ++ Z ++ R ++ rest).drop (10 + C.length) = R ++ rest := by
    rw [hC, show 10 + 2 = (A ++ Z).length by simp [hA, hZ], List.append_assoc (A ++ Z),
      List.drop_left]
  rw [e1, e2]
  simp

theorem byte_lt (n : Nat) : (Wire.byte n).val < 256 := by rw [Wire.byte_val]; omega

theorem be2_eq (x : Nat) : Wire.beBytes 2 x = [Wire.byte (x / 256), Wire.byte x] := by
  simp [Wire.beBytes]

theorem be2_len (x : Nat) : (Wire.beBytes 2 x).length = 2 := by simp [Wire.beBytes]

theorem be4_len (x : Nat) : (Wire.beBytes 4 x).length = 4 := by simp [Wire.beBytes]

theorem be2_val (x : Nat) (h : x < 65536) :
    (Wire.byte (x / 256)).val * 256 + (Wire.byte x).val = x := by
  rw [Wire.byte_val, Wire.byte_val]; omega

theorem byte_zero : Wire.byte 0 = 0#u8 := rfl

theorem u16_lt (x : U16) : x.val < 65536 := by
  have := x.hBounds; simpa using this

theorem u32_lt (x : U32) : x.val < 2 ^ 32 := by
  have := x.hBounds; simpa using this

theorem ip_beNat4 (S : List U8) (v : Nat) (hS : S = Wire.beBytes 4 v) (hv : v < 2 ^ 32) :
    FictionetSpec.Ip.beNat (wire S) 0 4 = v := by
  subst hS
  simp [FictionetSpec.Ip.beNat, List.range_succ, byteAt, Wire.beBytes, Wire.byte_val]
  omega

/-- What `write` leaves, for octets that hold a header and that Total
Length can count: the header, its fields, and the octets after it. -/
theorem write_spec (out : Slice U8) (o : ipv4.Outgoing) (h20 : 20 ≤ out.length)
    (hmax : out.length ≤ 65535) :
    ipv4.write out o ⦃ r => r.1 = true ∧ r.2.length = out.length ∧
      ∃ (t1 t0 i1 i0 f1 f0 c0 c1 : U8) (S D : List U8),
        r.2.val = Ipv4Encode.hdrList 69#u8 o.tos t1 t0 i1 i0 f1 f0 o.ttl o.protocol c0 c1 S D [] ++
          out.val.drop 20 ∧
        t1.val * 256 + t0.val = out.length ∧ i1.val * 256 + i0.val = o.identification.val ∧
        f1.val * 256 + f0.val = (if o.dont_fragment then 16384 else 0) ∧
        S.length = 4 ∧ D.length = 4 ∧
        FictionetSpec.Ip.beNat (wire S) 0 4 = o.source.val ∧
        FictionetSpec.Ip.beNat (wire D) 0 4 = o.destination.val ∧
        c0.val * 256 + c1.val = Wire.internetChecksum
          (Ipv4Encode.hdrList 69#u8 o.tos t1 t0 i1 i0 f1 f0 o.ttl o.protocol 0#u8 0#u8 S D []) ⦄ := by
  have hav : out.val.length = out.length := rfl
  unfold ipv4.write
  dsimp only
  have hmin : ipv4.HEADER_MIN = 20#usize := by unfold ipv4.HEADER_MIN; rfl
  have hmx : ipv4.TOTAL_MAX = 65535#usize := by unfold ipv4.TOTAL_MAX; rfl
  rw [hmin, hmx]
  have c1' : ¬ Slice.len out < 20#usize := by scalar_tac
  have c2' : ¬ Slice.len out > 65535#usize := by scalar_tac
  simp only [c1', c2', ↓reduceIte]
  step as ⟨total, htotal⟩
  have tv : total.val = out.length := by
    rw [htotal, UScalar.cast_val_eq, Slice.len_val]; simp; omega
  obtain ⟨flags, hfl, vfl⟩ : ∃ flags : U16,
      (if o.dont_fragment then ok 16384#u16 else ok 0#u16) = ok flags ∧
        flags.val = (if o.dont_fragment then 16384 else 0) := by
    cases o.dont_fragment <;> simp
  rw [hfl]
  simp only [bind_ok]
  step as ⟨o1, ho1⟩
  have v1 : o1.val = wr out.val 0 [69#u8] := by
    rw [ho1, Slice.set_val_eq]; exact set_wr _ _ _ (by simp; omega)
  have l1 : o1.length = out.length := by
    show o1.val.length = out.val.length; rw [v1, wr_length _ _ _ (by simp; omega)]
  step as ⟨o2, ho2⟩
  have v2 : o2.val = wr out.val 0 [69#u8, o.tos] := by
    rw [ho2, Slice.set_val_eq, v1]; exact set_wr' _ _ _ _ _ (by simp) (by simp; omega)
  have l2 : o2.length = out.length := by
    show o2.val.length = out.val.length; rw [v2, wr_length _ _ _ (by simp; omega)]
  step with put16_spec o2 2#usize total (by scalar_tac) as ⟨o3, v3, l3⟩
  rw [v2, wr_wr' _ _ _ _ _ (by simp) (by simp [be2_len]; omega)] at v3
  step with put16_spec o3 4#usize o.identification (by scalar_tac) as ⟨o4, v4, l4⟩
  rw [v3, wr_wr' _ _ _ _ _ (by simp [be2_len]) (by simp [be2_len]; omega)] at v4
  step with put16_spec o4 6#usize flags (by scalar_tac) as ⟨o5, v5, l5⟩
  rw [v4, wr_wr' _ _ _ _ _ (by simp [be2_len]) (by simp [be2_len]; omega)] at v5
  step as ⟨o6, ho6⟩
  have v6 : o6.val = wr out.val 0 ([69#u8, o.tos] ++ Wire.beBytes 2 total.val ++
      Wire.beBytes 2 o.identification.val ++ Wire.beBytes 2 flags.val ++ [o.ttl]) := by
    rw [ho6, Slice.set_val_eq, v5]
    exact set_wr' _ _ _ _ _ (by simp [be2_len]) (by simp [be2_len]; omega)
  have l6 : o6.length = out.length := by
    show o6.val.length = out.val.length; rw [v6, wr_length _ _ _ (by simp [be2_len]; omega)]
  step as ⟨o7, ho7⟩
  have v7 : o7.val = wr out.val 0 ([69#u8, o.tos] ++ Wire.beBytes 2 total.val ++
      Wire.beBytes 2 o.identification.val ++ Wire.beBytes 2 flags.val ++ [o.ttl] ++ [o.protocol]) := by
    rw [ho7, Slice.set_val_eq, v6]
    exact set_wr' _ _ _ _ _ (by simp [be2_len]) (by simp [be2_len]; omega)
  have l7 : o7.length = out.length := by
    show o7.val.length = out.val.length; rw [v7, wr_length _ _ _ (by simp [be2_len]; omega)]
  step with put16_spec o7 10#usize 0#u16 (by scalar_tac) as ⟨o8, v8, l8⟩
  rw [v7, wr_wr' _ _ _ _ _ (by simp [be2_len]) (by simp [be2_len]; omega)] at v8
  step with put32_spec o8 12#usize o.source (by scalar_tac) as ⟨o9, v9, l9⟩
  rw [v8, wr_wr' _ _ _ _ _ (by simp [be2_len]) (by simp [be2_len, be4_len]; omega)] at v9
  step with put32_spec o9 16#usize o.destination (by scalar_tac) as ⟨o10, v10, l10⟩
  rw [v9, wr_wr' _ _ _ _ _ (by simp [be2_len, be4_len]) (by simp [be2_len, be4_len]; omega)] at v10
  rw [be2_eq total.val, be2_eq o.identification.val, be2_eq flags.val, be2_eq 0, byte_zero] at v10
  have hW : ([69#u8, o.tos] ++ [Wire.byte (total.val / 256), Wire.byte total.val] ++
      [Wire.byte (o.identification.val / 256), Wire.byte o.identification.val] ++
      [Wire.byte (flags.val / 256), Wire.byte flags.val] ++ [o.ttl] ++ [o.protocol] ++
      [0#u8, 0#u8] ++ Wire.beBytes 4 o.source.val ++
      Wire.beBytes 4 o.destination.val) =
      Ipv4Encode.hdrList 69#u8 o.tos (Wire.byte (total.val / 256)) (Wire.byte total.val)
        (Wire.byte (o.identification.val / 256)) (Wire.byte o.identification.val)
        (Wire.byte (flags.val / 256)) (Wire.byte flags.val) o.ttl o.protocol 0#u8 0#u8
        (Wire.beBytes 4 o.source.val) (Wire.beBytes 4 o.destination.val) [] := by
    simp [Ipv4Encode.hdrList]
  rw [hW] at v10
  have hdrlen : (Ipv4Encode.hdrList 69#u8 o.tos (Wire.byte (total.val / 256)) (Wire.byte total.val)
        (Wire.byte (o.identification.val / 256)) (Wire.byte o.identification.val)
        (Wire.byte (flags.val / 256)) (Wire.byte flags.val) o.ttl o.protocol 0#u8 0#u8
        (Wire.beBytes 4 o.source.val) (Wire.beBytes 4 o.destination.val) []).length = 20 := by
    simp [Ipv4Encode.hdrList, be4_len]
  step as ⟨hdr, hhdr, hhdrlen⟩
  have hdrv : hdr.val = Ipv4Encode.hdrList 69#u8 o.tos (Wire.byte (total.val / 256)) (Wire.byte total.val)
        (Wire.byte (o.identification.val / 256)) (Wire.byte o.identification.val)
        (Wire.byte (flags.val / 256)) (Wire.byte flags.val) o.ttl o.protocol 0#u8 0#u8
        (Wire.beBytes 4 o.source.val) (Wire.beBytes 4 o.destination.val) [] := by
    rw [hhdr, v10, wr_zero, hdrlen]
    simp [List.slice, List.take_left' hdrlen]
  step with internet_spec as ⟨sum, hsum⟩
  have l10' : o10.length = out.length := by rw [l10, l9, l8, l7]
  have b10 : (10#usize : Usize).val + 2 ≤ o10.length := by
    rw [l10']; simp only [show (10#usize : Usize).val = 10 from rfl]; omega
  step with put16_spec o10 10#usize sum b10 as ⟨o11, v11, l11⟩
  refine ⟨by rw [l11, l10'], Wire.byte (total.val / 256), Wire.byte total.val,
    Wire.byte (o.identification.val / 256), Wire.byte o.identification.val,
    Wire.byte (flags.val / 256), Wire.byte flags.val, Wire.byte (sum.val / 256), Wire.byte sum.val,
    Wire.beBytes 4 o.source.val, Wire.beBytes 4 o.destination.val, ?_, ?_, ?_, ?_, be4_len _,
    be4_len _, ip_beNat4 _ _ rfl (u32_lt _), ip_beNat4 _ _ rfl (u32_lt _), ?_⟩
  · rw [v11, v10, be2_eq]
    have := wr_over out.val
      [69#u8, o.tos, Wire.byte (total.val / 256), Wire.byte total.val,
        Wire.byte (o.identification.val / 256), Wire.byte o.identification.val,
        Wire.byte (flags.val / 256), Wire.byte flags.val, o.ttl, o.protocol]
      [0#u8, 0#u8] [Wire.byte (sum.val / 256), Wire.byte sum.val]
      (Wire.beBytes 4 o.source.val ++ Wire.beBytes 4 o.destination.val) rfl rfl rfl
    simp only [Ipv4Encode.hdrList, List.append_nil] at this ⊢
    simp only [List.cons_append, List.nil_append, List.append_assoc] at this ⊢
    rw [this, wr_zero]
    simp [be4_len]
  · rw [be2_val _ (u16_lt _), tv]
  · rw [be2_val _ (u16_lt _)]
  · rw [be2_val _ (u16_lt _), vfl]
  · rw [be2_val _ (u16_lt _), hsum, hdrv]

/-- The header fields of the datagram `ipv4Meaning` gives that the sender's
encoding fixes by its octets alone. -/
theorem meaning_fields {b : Bytes} {d : Ipv4Datagram} (h : ipv4Meaning b true = some d) :
    d.header.ihl = BitVec.ofNat 4 (v4Ihl b) ∧
    d.header.totalLength = BitVec.ofNat 16 (v4TotalLength b) ∧
    (slice b 20 (v4HeaderLen b - 20) = [] → d.header.options = []) := by
  unfold ipv4Meaning at h
  dsimp only at h
  split at h
  · split at h
    · rename_i os hos
      cases h
      refine ⟨rfl, rfl, fun e => ?_⟩
      rw [e] at hos
      simp [frameIpv4Options, interpretAll] at hos
      subst hos
      rfl
    · cases h
  · cases h

theorem write_false (out : Slice U8) (o : ipv4.Outgoing)
    (h : ¬ (20 ≤ out.length ∧ out.length ≤ 65535)) : ipv4.write out o = ok (false, out) := by
  unfold ipv4.write
  dsimp only
  have hmin : ipv4.HEADER_MIN = 20#usize := by unfold ipv4.HEADER_MIN; rfl
  have hmx : ipv4.TOTAL_MAX = 65535#usize := by unfold ipv4.TOTAL_MAX; rfl
  rw [hmin, hmx]
  by_cases h1 : out.length < 20
  · have : Slice.len out < 20#usize := by scalar_tac
    simp [this]
  · have h2 : 65535 < out.length := by omega
    have n1 : ¬ Slice.len out < 20#usize := by scalar_tac
    have n2 : Slice.len out > 65535#usize := by scalar_tac
    simp [n1, n2]

/-- RFC 791 3.1, sending: `ipv4::write`, over the octets of a datagram that
hold a header and that Total Length can count, leaves an encoding of a
datagram (`Ipv4Encodes`: every rule a sender keeps, Total Length the octets,
the header checksum as `withChecksum` writes it, and its meaning) whose
header has IHL 5, Total Length the octets, the Type of Service, the
Identification, Don't Fragment, the Time to Live, the Protocol and the
addresses it was given, the reserved flag and More Fragments clear, offset
0 and no options, and whose data is the octets after the header, which it
leaves as they were. On any other octets it writes nothing. -/
theorem ipv4_header_write (out : Slice U8) (o : ipv4.Outgoing) :
    ipv4.write out o ⦃ r =>
      match r.1 with
      | true =>
        20 ≤ out.length ∧ out.length ≤ 65535 ∧ r.2.length = out.length ∧
        (wire r.2.val).drop 20 = (wire out.val).drop 20 ∧
        ∃ d, Ipv4Encodes d (wire r.2.val) ∧
          d.header.ihl.toNat = 5 ∧ d.header.totalLength.toNat = out.length ∧
          d.header.tos.toNat = o.tos.val ∧ d.header.identification.toNat = o.identification.val ∧
          d.header.reservedFlag = false ∧ d.header.df = o.dont_fragment ∧ d.header.mf = false ∧
          d.header.fragmentOffset.toNat = 0 ∧ d.header.ttl.toNat = o.ttl.val ∧
          d.header.protocol.toNat = o.protocol.val ∧ d.header.src.toNat = o.source.val ∧
          d.header.dst.toNat = o.destination.val ∧ d.header.options = [] ∧
          d.payload = (wire out.val).drop 20
      | false => r.2 = out ∧ ¬ (20 ≤ out.length ∧ out.length ≤ 65535) ⦄ := by
  by_cases hok : 20 ≤ out.length ∧ out.length ≤ 65535
  · apply WP.spec_mono (write_spec out o hok.1 hok.2)
    rintro ⟨flag, r⟩ ⟨hflag, hlen, t1, t0, i1, i0, f1, f0, c0, c1, S, D, hr, ht, hi, hf, hS, hD, hsrc,
      hdst, hc⟩
    dsimp only at hflag hr hlen
    subst hflag
    have hav : out.val.length = out.length := rfl
    have plen : ((wire out.val).drop 20).length = out.length - 20 := by
      simp only [List.length_drop, List.length_map]
    obtain ⟨d, enc, dtos, did, drsv, ddf, dmf, dfo, dttl, dproto, dsrc, ddst, dpay⟩ :=
      Ipv4Encode.encodes_of 69#u8 o.tos t1 t0 i1 i0 f1 f0 o.ttl o.protocol c0 c1 S D []
        ((wire out.val).drop 20) o.dont_fragment false 0 hS hD (by simp) (by simp) (by simp)
        (by rw [ht, plen]; simp; omega) (by rw [hf]; simp) (by omega) (by simp) hc
        (by simp [frameIpv4Options]) (by simp [frameIpv4Options])
        (by simp [frameIpv4Options, Ipv4Options.walkOk])
    have wr2 : (wire r.val) =
        (wire (Ipv4Encode.hdrList 69#u8 o.tos t1 t0 i1 i0 f1 f0 o.ttl o.protocol c0 c1 S D [])) ++
          (wire out.val).drop 20 := by
      rw [hr, List.map_append, List.map_drop]
    rw [← wr2] at enc
    have hdrlen : (Ipv4Encode.hdrList 69#u8 o.tos t1 t0 i1 i0 f1 f0 o.ttl o.protocol c0 c1 S D []).length
        = 20 := by simp [Ipv4Encode.hdrList, hS, hD]
    obtain ⟨valid, total, wc, sec, md⟩ := enc
    obtain ⟨dihl, dtl, dopt⟩ := meaning_fields md
    have b0 : byteAt (wire r.val) 0 = 69 := by
      rw [wr2]; simp [byteAt, Ipv4Encode.hdrList]; decide
    have ihl : v4Ihl (wire r.val) = 5 := by unfold v4Ihl; rw [b0]
    have blen : (wire r.val).length = out.length := by
      rw [wr2, List.length_append, List.length_map, hdrlen, plen]; omega
    refine ⟨hok.1, hok.2, hlen, by rw [wr2, List.drop_left' (by simp [hdrlen])], d,
      ⟨valid, total, wc, sec, md⟩, ?_, ?_, dtos, did.trans hi, drsv, ddf, dmf,
      dfo, dttl, dproto, ?_, ?_, ?_, dpay⟩
    · rw [dihl, ihl]; rfl
    · rw [dtl, BitVec.toNat_ofNat, ← total, blen]; omega
    · rw [dsrc, hsrc]
    · rw [ddst, hdst]
    · apply dopt
      unfold slice
      rw [v4HeaderLen, ihl]
      simp
  · rw [write_false out o hok, WP.spec_ok]
    exact ⟨rfl, hok⟩

#print axioms ipv4_header_write

end Ipv4Write
