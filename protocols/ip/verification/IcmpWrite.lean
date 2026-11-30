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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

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

/-- The octets of a message's fields, from octet four on. -/
def fieldsOf : icmp.Message → List U8
  | .V4EchoReply e | .V4EchoRequest e | .V4InformationRequest e | .V4InformationReply e
  | .V6EchoRequest e | .V6EchoReply e =>
    Wire.beBytes 2 e.identifier.val ++ Wire.beBytes 2 e.sequence.val
  | .V4DestinationUnreachable _ m =>
    Wire.beBytes 4 (match m with | .Unused => 0 | .Mtu v => v.val)
  | .V4Redirect _ g => g.val
  | .V4ParameterProblem _ p => Wire.beBytes 4 (p.val * 2 ^ 24)
  | .V4TimestampRequest t | .V4TimestampReply t =>
    Wire.beBytes 2 t.echo.identifier.val ++ Wire.beBytes 2 t.echo.sequence.val ++
      Wire.beBytes 4 t.originate.val ++ Wire.beBytes 4 t.receive.val ++ Wire.beBytes 4 t.transmit.val
  | .V6PacketTooBig w | .V6ParameterProblem _ w => Wire.beBytes 4 w.val
  | .V4SourceQuench | .V4TimeExceeded _ | .V6DestinationUnreachable _ | .V6TimeExceeded _ =>
    Wire.beBytes 4 0
  | .V4Unknown _ _ | .V6Unknown _ _ => []

theorem put_echo_spec (o : Slice U8) (e : icmp.Echo) (h : 8 ≤ o.length) :
    icmp.put_echo o e ⦃ o' => o'.val = wr o.val 4 (Wire.beBytes 2 e.identifier.val ++
      Wire.beBytes 2 e.sequence.val) ∧ o'.length = o.length ⦄ := by
  unfold icmp.put_echo
  step with IcmpChecksum.put16_spec o 4#usize e.identifier (by simp only [show (4#usize : Usize).val = 4 from rfl]; omega)
    as ⟨o1, v1, l1⟩
  step with IcmpChecksum.put16_spec o1 6#usize e.sequence (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega)
    as ⟨o2, v2, l2⟩
  refine ⟨?_, by rw [l2, l1]⟩
  rw [v2, v1]
  exact wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)

theorem put4_zero (o : Slice U8) (h : 8 ≤ o.length) :
    icmp.put32 o 4#usize 0#u32 ⦃ o' => o'.val = wr o.val 4 (Wire.beBytes 4 0) ∧ o'.length = o.length ⦄ :=
  put32_spec o 4#usize 0#u32 (by simp only [show (4#usize : Usize).val = 4 from rfl]; omega)

theorem put_fields_spec (m : icmp.Message) (o : Slice U8) (h : 4 + (fieldsOf m).length ≤ o.length) :
    icmp.put_fields m o ⦃ o' => o'.val = wr o.val 4 (fieldsOf m) ∧ o'.length = o.length ⦄ := by
  have hav : o.val.length = o.length := rfl
  have k4 : (4#usize : Usize).val = 4 := rfl
  unfold icmp.put_fields
  cases m with
  | V4EchoReply e => exact put_echo_spec o e (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V4EchoRequest e => exact put_echo_spec o e (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V4InformationRequest e => exact put_echo_spec o e (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V4InformationReply e => exact put_echo_spec o e (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V6EchoRequest e => exact put_echo_spec o e (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V6EchoReply e => exact put_echo_spec o e (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V4SourceQuench => exact put4_zero o (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V4TimeExceeded _ => exact put4_zero o (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V6DestinationUnreachable _ => exact put4_zero o (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V6TimeExceeded _ => exact put4_zero o (by simp [fieldsOf, Wire.beBytes] at h; omega)
  | V6PacketTooBig w =>
    exact put32_spec o 4#usize w (by simp [fieldsOf, Wire.beBytes] at h; rw [k4]; omega)
  | V6ParameterProblem _ w =>
    exact put32_spec o 4#usize w (by simp [fieldsOf, Wire.beBytes] at h; rw [k4]; omega)
  | V4Unknown _ _ => simp [fieldsOf, wr]
  | V6Unknown _ _ => simp [fieldsOf, wr]
  | V4DestinationUnreachable c mtu =>
    have h8 : 8 ≤ o.length := by simp [fieldsOf, Wire.beBytes] at h; omega
    cases mtu with
    | Unused => simp only [bind_ok]; exact put4_zero o h8
    | Mtu v =>
      simp only [lift, bind_ok]
      apply WP.spec_mono (put32_spec o 4#usize (UScalar.cast .U32 v) (by rw [k4]; omega))
      intro o' ho'
      simpa [fieldsOf, U16.cast_U32_val_eq] using ho'
  | V4ParameterProblem c p =>
    have h8 : 8 ≤ o.length := by simp [fieldsOf, Wire.beBytes] at h; omega
    simp only [lift, bind_ok]
    step as ⟨q, hq, _⟩
    apply WP.spec_mono (put32_spec o 4#usize q (by rw [k4]; omega))
    intro o' ho'
    have pl : p.val < 256 := by have := p.hBounds; simpa using this
    have qv : q.val = p.val * 2 ^ 24 := by
      rw [hq, U8.cast_U32_val_eq, Nat.shiftLeft_eq]
      have : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
      rw [this]; omega
    simpa [fieldsOf, qv] using ho'
  | V4TimestampRequest t =>
    have h20 : 20 ≤ o.length := by simp [fieldsOf, Wire.beBytes] at h; omega
    step with put_echo_spec o t.echo (by omega) as ⟨o1, v1, l1⟩
    step with put32_spec o1 8#usize t.originate (by simp only [show (8#usize : Usize).val = 8 from rfl]; omega)
      as ⟨o2, v2, l2⟩
    step with put32_spec o2 12#usize t.receive (by simp only [show (12#usize : Usize).val = 12 from rfl]; omega)
      as ⟨o3, v3, l3⟩
    step with put32_spec o3 16#usize t.transmit (by simp only [show (16#usize : Usize).val = 16 from rfl]; omega)
      as ⟨o4, v4, l4⟩
    refine ⟨?_, by rw [l4, l3, l2, l1]⟩
    rw [v4, v3, v2, v1, wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes, wr]; omega),
      wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes, wr]; omega),
      wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes, wr]; omega)]
    simp [fieldsOf]
  | V4TimestampReply t =>
    have h20 : 20 ≤ o.length := by simp [fieldsOf, Wire.beBytes] at h; omega
    step with put_echo_spec o t.echo (by omega) as ⟨o1, v1, l1⟩
    step with put32_spec o1 8#usize t.originate (by simp only [show (8#usize : Usize).val = 8 from rfl]; omega)
      as ⟨o2, v2, l2⟩
    step with put32_spec o2 12#usize t.receive (by simp only [show (12#usize : Usize).val = 12 from rfl]; omega)
      as ⟨o3, v3, l3⟩
    step with put32_spec o3 16#usize t.transmit (by simp only [show (16#usize : Usize).val = 16 from rfl]; omega)
      as ⟨o4, v4, l4⟩
    refine ⟨?_, by rw [l4, l3, l2, l1]⟩
    rw [v4, v3, v2, v1, wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes, wr]; omega),
      wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes, wr]; omega),
      wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes, wr]; omega)]
    simp [fieldsOf]
  | V4Redirect c g =>
    have h8 : 8 ≤ o.length := by simp [fieldsOf] at h; omega
    simp only [lift, bind_ok]
    step as ⟨s, back, hs, hsl, hback⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice g)
      (by simp [hsl, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
    have e : (back s2).val = wr o.val 4 g.val := by
      rw [hback, hs2, Slice.setSlice!_val]
      simp only [Array.to_slice, Slice.from_val]
      rw [setSlice_wr _ _ _ (by simp; omega)]
    refine ⟨by simpa [fieldsOf] using e, ?_⟩
    show (back s2).val.length = o.val.length
    rw [e, wr_length _ _ _ (by simp; omega)]

theorem sent_fields (x : icmp.Message) (n : Usize) (h : icmp.sent_length x = ok (.Ok n)) :
    n.val = 4 + (fieldsOf x).length := by
  cases x with
  | V4Unknown _ _ => simp [icmp.sent_length] at h
  | V6Unknown k _ =>
    simp only [icmp.sent_length, icmp.header_length] at h
    split at h <;> simp at h
    subst h; simp [fieldsOf]
  | V4TimestampRequest _ | V4TimestampReply _ =>
    simp [icmp.sent_length] at h; subst h; simp [fieldsOf, Wire.beBytes]
  | V4Redirect _ g =>
    simp [icmp.sent_length] at h; subst h; simp [fieldsOf]
  | _ =>
    simp [icmp.sent_length] at h; subst h; simp [fieldsOf, Wire.beBytes]

theorem write_tail (out : Slice U8) (kind code : U8) (cs : U16) (m : icmp.Message) (n : Usize)
    (hn : n.val = 4 + (fieldsOf m).length) :
    (if Slice.len out < n then ok (core.result.Result.Err icmp.Error.Length, out) else do
        let out1 ← Slice.update out 0#usize kind
        let out2 ← Slice.update out1 1#usize code
        let out3 ← icmp.put16 out2 2#usize cs
        let out4 ← icmp.put_fields m out3
        ok (core.result.Result.Ok n, out4)) ⦃ r => match r.1 with
      | .Err e => e = .Length ∧ out.length < n.val ∧ r.2 = out
      | .Ok k => k = n ∧ n.val ≤ out.length ∧ r.2.length = out.length ∧
          r.2.val = [kind, code] ++ Wire.beBytes 2 cs.val ++ fieldsOf m ++ out.val.drop n.val ⦄ := by
  have hav : out.val.length = out.length := rfl
  split
  · rename_i hlt; simp only [WP.spec_ok]; exact ⟨trivial, by scalar_tac, trivial⟩
  rename_i hlen
  have hl : n.val ≤ out.length := by scalar_tac
  step as ⟨o1, ho1⟩
  have v1 : o1.val = wr out.val 0 [kind] := by
    rw [ho1, Slice.set_val_eq]; exact set_wr _ _ _ (by simp; omega)
  step as ⟨o2, ho2⟩
  have v2 : o2.val = wr out.val 0 [kind, code] := by
    rw [ho2, Slice.set_val_eq, v1]; exact set_wr' _ _ _ _ _ (by simp) (by simp; omega)
  have l2 : o2.length = out.length := by
    show o2.val.length = out.val.length; rw [v2, wr_length _ _ _ (by simp; omega)]
  step with IcmpChecksum.put16_spec o2 2#usize cs (by simp only [show (2#usize : Usize).val = 2 from rfl]; omega)
    as ⟨o3, v3, l3⟩
  step with put_fields_spec m o3 (by omega) as ⟨o4, v4, l4⟩
  refine ⟨hl, by rw [l4, l3, l2], ?_⟩
  have hwl2 : (wr out.val 0 [kind, code]).length = out.val.length := wr_length _ _ _ (by simp; omega)
  rw [v4, v3, v2, wr_wr' _ _ _ _ _ (by simp) (by simp [Wire.length_beBytes]; omega),
    wr_wr' _ _ _ _ _ (by simp [Wire.length_beBytes]) (by simp [Wire.length_beBytes, hwl2]; omega), wr_zero]
  have hln : ([kind, code] ++ (Wire.beBytes 2 cs.val ++ fieldsOf m)).length = n.val := by
    simp [Wire.length_beBytes]; omega
  rw [hln]; simp [List.append_assoc]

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

theorem write_ok_cases (hd : icmp.Header) (out : Slice U8) :
    icmp.write hd out ⦃ r =>
      match r.1 with
      | .Err _ => r.2 = out
      | .Ok n =>
        ∃ fam k c, icmp.kind_and_code hd.message = ok (fam, k, c) ∧
          icmp.check_sent_code fam k c = ok (.Ok ()) ∧
          icmp.check_next_hop_mtu hd.message = ok (.Ok ()) ∧
          icmp.sent_length hd.message = ok (.Ok n) ∧
          n.val = 4 + (fieldsOf hd.message).length ∧
          n.val ≤ out.length ∧ r.2.length = out.length ∧
          r.2.val = [k, c] ++ Wire.beBytes 2 hd.checksum.val ++ fieldsOf hd.message ++ out.val.drop n.val ⦄ := by
  unfold icmp.write
  obtain ⟨⟨fam, k, c⟩, hk⟩ : ∃ t, icmp.kind_and_code hd.message = ok t := by
    cases hd.message <;> simp [icmp.kind_and_code]
  obtain ⟨r, hr⟩ : ∃ r, icmp.check_sent_code fam k c = ok r := by
    unfold icmp.check_sent_code
    cases fam <;> dsimp only <;> split <;> (try simp only [bind_ok]) <;> (try split) <;> simp
  obtain ⟨r1, hr1⟩ : ∃ r, icmp.check_next_hop_mtu hd.message = ok r := by
    unfold icmp.check_next_hop_mtu
    split <;> (try split) <;> (try split) <;> simp
  obtain ⟨r2, hr2⟩ : ∃ r, icmp.sent_length hd.message = ok r := by
    cases hd.message <;> simp only [icmp.sent_length, icmp.header_length] <;> (try split) <;> (try split) <;> simp
  apply WP.spec_bind (show icmp.kind_and_code hd.message ⦃ t => (fam, k, c) = t ⦄ by rw [hk]; simp)
  rintro ⟨fam', k', c'⟩ h1; simp only [Prod.mk.injEq] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1
  apply WP.spec_bind (show icmp.check_sent_code fam k c ⦃ x => r = x ⦄ by rw [hr]; simp)
  intro x hx; subst hx
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (show icmp.check_next_hop_mtu hd.message ⦃ x => r1 = x ⦄ by rw [hr1]; simp)
  intro x1 hx1; subst hx1
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u1 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (show icmp.sent_length hd.message ⦃ x => r2 = x ⦄ by rw [hr2]; simp)
  intro x2 hx2; subst hx2
  cases r2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok n2 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hn := sent_fields hd.message n2 hr2
  apply WP.spec_mono (write_tail out k c hd.checksum hd.message n2 hn)
  rintro ⟨res, o⟩ hres
  dsimp only at hres ⊢
  cases res with
  | Err e => exact hres.2.2
  | Ok n =>
    obtain ⟨rfl, hle, hl, hv⟩ := hres
    exact ⟨fam, k, c, hk, hr, hr1, hr2, hn, hle, hl, hv⟩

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

private def mtuNat : icmp.NextHopMtu → Nat
  | .Unused => 0
  | .Mtu v => v.val

private def mtuOpt : icmp.NextHopMtu → Option (BitVec 16)
  | .Unused => none
  | .Mtu v => some (BitVec.ofNat 16 v.val)

private theorem be16_of_be32_lt65536 (b4 b5 b6 b7 v : Nat)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) (hv : v < 65536)
    (h : ((b4 * 256 + b5) * 256 + b6) * 256 + b7 = v) : b6 * 256 + b7 = v := by
  have h1 : (b4 * 256 + b5) * 65536 + (b6 * 256 + b7) = v := by linarith
  have h0 : b4 * 256 + b5 = 0 := by
    by_contra hne
    have : 1 ≤ b4 * 256 + b5 := Nat.pos_of_ne_zero hne
    nlinarith
  linarith

private theorem icmp4_encodes_unreach (b q : FictionetSpec.Ip.Bytes) (code : U8) (mtu : icmp.NextHopMtu)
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
    simp only [hnotshort, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
    cases mtu with
    | Unused =>
      have hne : code.val ≠ 4 := fun e => by obtain ⟨_, h⟩ := hcode4.mp e; cases h
      simp [mtuOpt, hne, h8]
    | Mtu v =>
      have heq : code.val = 4 := hcode4.mpr ⟨v, rfl⟩
      simp only [mtuNat] at hw4
      have hb6 : be16 b 6 = v.val := by
        rw [be16_eq]
        exact be16_of_be32_lt65536 _ _ _ _ _ (byteAt_lt b 4) (byteAt_lt b 5)
          (byteAt_lt b 6) (byteAt_lt b 7) (u16_val_lt v) hw4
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

private theorem icmp4_encodes_param (b q : FictionetSpec.Ip.Bytes) (code ptr : U8)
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
    simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hnotshort, hd8, h4.1, h8]
  · intro k' hk'
    simp [icmpType, icmpCode, hb0, hb1, icmp4UnusedOctets] at hk'
    rcases hk' with rfl | rfl | rfl <;> simp [h4]
  · rcases hdata with hq | ⟨hc0, hp0, hbad⟩
    · exact Or.inl hq
    · exact Or.inr ⟨by simp [hc0], by simp [hp0], hbad⟩

/-! ## The top theorems: `write` followed by `seal4` and `seal6` -/

/-- RFC 792, RFC 1122 3.2.2, RFC 1191 4, RFC 1812 5.2.7.1 and RFC 6633 3,
sending an ICMP message: `icmp::write` followed by `icmp::seal4` produces an
encoding (`Icmp4Encodes`) of the ICMP message over the caller's data after the
header (for fixed-length messages when no trailing octets follow; for error
messages when the caller's data holds a quoted IPv4 header). Source Quench and
unknown ICMP types are never accepted, and any refusal leaves `out` untouched. -/
theorem icmp4_write_seal (hd : icmp.Header) (out : Slice U8)
    (hdata : match hd.message with
      | .V4DestinationUnreachable _ _ | .V4Redirect _ _ | .V4TimeExceeded _ =>
        let q := (wire out.val).drop 8
        q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q
      | .V4ParameterProblem c p =>
        let q := (wire out.val).drop 8
        (q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q) ∨
        (c.val = 0 ∧ p.val = 0 ∧ V4BadIhlReportable q)
      | .V4TimestampRequest _ | .V4TimestampReply _ => out.length = 20
      | .V4InformationRequest _ | .V4InformationReply _ => out.length = 8
      | _ => True) :
    (do
      let (r, o) ← icmp.write hd out
      match r with
      | .Ok n =>
        let (ok', o') ← icmp.seal4 o
        ok (core.result.Result.Ok (n, ok'), o')
      | .Err e => ok (core.result.Result.Err e, o)) ⦃ res =>
      match res.1 with
      | .Err _ => res.2 = out
      | .Ok (n, ok') =>
        ok' = true ∧ res.2.length = out.length ∧
        (wire res.2.val).drop n.val = (wire out.val).drop n.val ∧
        match hd.message with
        | .V4EchoReply e =>
          Icmp4Encodes (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val)
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V4DestinationUnreachable c m =>
          Icmp4Encodes (.destinationUnreachable (BitVec.ofNat 8 c.val)
            (match m with | .Unused => none | .Mtu v => some (BitVec.ofNat 16 v.val))
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V4Redirect c g =>
          Icmp4Encodes (.redirect (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 (beNat (wire g.val) 0 4))
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V4EchoRequest e =>
          Icmp4Encodes (.echo 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val)
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V4TimeExceeded c =>
          Icmp4Encodes (.timeExceeded (BitVec.ofNat 8 c.val) ((wire out.val).drop 8)) (wire res.2.val)
        | .V4ParameterProblem c p =>
          Icmp4Encodes (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 8 p.val)
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V4TimestampRequest t =>
          Icmp4Encodes (.timestamp 0 (BitVec.ofNat 16 t.echo.identifier.val)
            (BitVec.ofNat 16 t.echo.sequence.val) (BitVec.ofNat 32 t.originate.val)
            (BitVec.ofNat 32 t.receive.val) (BitVec.ofNat 32 t.transmit.val)) (wire res.2.val)
        | .V4TimestampReply t =>
          Icmp4Encodes (.timestampReply 0 (BitVec.ofNat 16 t.echo.identifier.val)
            (BitVec.ofNat 16 t.echo.sequence.val) (BitVec.ofNat 32 t.originate.val)
            (BitVec.ofNat 32 t.receive.val) (BitVec.ofNat 32 t.transmit.val)) (wire res.2.val)
        | .V4InformationRequest e =>
          Icmp4Encodes (.informationRequest 0 (BitVec.ofNat 16 e.identifier.val)
            (BitVec.ofNat 16 e.sequence.val)) (wire res.2.val)
        | .V4InformationReply e =>
          Icmp4Encodes (.informationReply 0 (BitVec.ofNat 16 e.identifier.val)
            (BitVec.ofNat 16 e.sequence.val)) (wire res.2.val)
        | .V4SourceQuench | .V4Unknown _ _ => False
        | _ => True ⦄ := by
  apply WP.spec_bind (write_ok_cases hd out)
  rintro ⟨r, o⟩ hr
  dsimp only at hr ⊢
  cases r with
  | Err e => change ok (core.result.Result.Err e, o) ⦃ _ ⦄; rw [WP.spec_ok]; exact hr
  | Ok n =>
  obtain ⟨fam, k, c, hkc, hsc, hmtu, hsl, hnf, hle, hol, hov⟩ := hr
  have h4 : 4 ≤ o.length := by omega
  apply WP.spec_bind (IcmpChecksum.icmp4_seal o)
  rintro ⟨ok', o'⟩ ⟨hl', _, hok⟩
  dsimp only at hl' hok ⊢
  obtain ⟨rfl, hwc, hpres⟩ := hok h4
  change ok (core.result.Result.Ok (n, true), o') ⦃ _ ⦄; rw [WP.spec_ok]
  have hlen' : (wire o'.val).length = out.length := by simp [Slice.length] at hl' hol ⊢; omega
  have hlen_o' : o'.val.length = out.length := by
    rw [← List.length_map (f := fun (x : U8) => UInt8.ofBitVec x.bv)]; exact hlen'
  have hlen_ge : n.val ≤ (wire o'.val).length := by omega
  have hcv : ChecksumVerifies (wire o'.val) :=
    checksum_verifies_of_withChecksum _ 2 rfl (by omega) hwc
  have hdrop_n : (wire o'.val).drop n.val = (wire out.val).drop n.val := by
    have h1 := seal_preserves_drop o.val o'.val n.val (by omega) hl' hpres
    rw [h1, hov, List.map_append, List.map_drop, List.drop_left' (by simp [Wire.beBytes]; omega)]
  refine ⟨rfl, hl'.trans hol, hdrop_n, ?_⟩
  have hb0 : byteAt (wire o'.val) 0 = k.val := by
    rw [hpres 0 (by omega) (by omega), hov]; simp [byteAt]
  have hb1 : byteAt (wire o'.val) 1 = c.val := by
    rw [hpres 1 (by omega) (by omega), hov]; simp [byteAt]
  have hbe : ∀ j, 4 ≤ j → byteAt (wire o'.val) j = byteAt (wire o.val) j :=
    fun j hj => hpres j (by omega) (by omega)
  have hbe16 : ∀ j, 4 ≤ j → be16 (wire o'.val) j = be16 (wire o.val) j := fun j hj => by
    rw [be16_eq, be16_eq, hbe j hj, hbe (j + 1) (by omega)]
  have hbe32 : ∀ j, 4 ≤ j → be32 (wire o'.val) j = be32 (wire o.val) j := fun j hj => by
    rw [be32_eq, be32_eq, hbe j hj, hbe (j + 1) (by omega), hbe (j + 2) (by omega), hbe (j + 3) (by omega)]
  cases hmsg : hd.message with
  | V6DestinationUnreachable _ | V6PacketTooBig _ | V6TimeExceeded _ | V6ParameterProblem _ _
  | V6EchoRequest _ | V6EchoReply _ | V6Unknown _ _ => trivial
  | V4SourceQuench =>
    rw [hmsg] at hkc; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    exact (sent_code_v4 4#u8 0#u8 hsc).1 rfl
  | V4Unknown _ _ =>
    rw [hmsg] at hsl; simp [icmp.sent_length] at hsl
  | V4EchoReply e =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 0 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hid : be16 (wire o'.val) 4 = e.identifier.val := by
      rw [hbe16 4 (by omega), hov]
      have h := be16_fields 0#u8 0#u8 hd.checksum [] (Wire.beBytes 2 e.sequence.val ++ out.val.drop n.val)
        e.identifier.val (u16_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    have hseq : be16 (wire o'.val) 6 = e.sequence.val := by
      rw [hbe16 6 (by omega), hov]
      have h := be16_fields 0#u8 0#u8 hd.checksum (Wire.beBytes 2 e.identifier.val) (out.val.drop n.val)
        e.sequence.val (u16_val_lt _)
      simpa only [fieldsOf, Wire.length_beBytes, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, icmpCode, hb0, hb1, icmp4UnusedOctets], trivial, trivial⟩
    · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
        icmp4CodeZeroTypes, hcv] at herr; omega
    · unfold icmp4Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hnot8, h8, hid, hseq, hd8]
  | V4EchoRequest e =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 8 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hid : be16 (wire o'.val) 4 = e.identifier.val := by
      rw [hbe16 4 (by omega), hov]
      have h := be16_fields 8#u8 0#u8 hd.checksum [] (Wire.beBytes 2 e.sequence.val ++ out.val.drop n.val)
        e.identifier.val (u16_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    have hseq : be16 (wire o'.val) 6 = e.sequence.val := by
      rw [hbe16 6 (by omega), hov]
      have h := be16_fields 8#u8 0#u8 hd.checksum (Wire.beBytes 2 e.identifier.val) (out.val.drop n.val)
        e.sequence.val (u16_val_lt _)
      simpa only [fieldsOf, Wire.length_beBytes, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, icmpCode, hb0, hb1, icmp4UnusedOctets], trivial, trivial⟩
    · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
        icmp4CodeZeroTypes, hcv] at herr; omega
    · unfold icmp4Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hnot8, h8, hid, hseq, hd8]
  | V4InformationRequest e =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 15 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have hlen8 : (wire o'.val).length = 8 := by omega
    have hid : be16 (wire o'.val) 4 = e.identifier.val := by
      rw [hbe16 4 (by omega), hov]
      have h := be16_fields 15#u8 0#u8 hd.checksum [] (Wire.beBytes 2 e.sequence.val ++ out.val.drop n.val)
        e.identifier.val (u16_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    have hseq : be16 (wire o'.val) 6 = e.sequence.val := by
      rw [hbe16 6 (by omega), hov]
      have h := be16_fields 15#u8 0#u8 hd.checksum (Wire.beBytes 2 e.identifier.val) (out.val.drop n.val)
        e.sequence.val (u16_val_lt _)
      simpa only [fieldsOf, Wire.length_beBytes, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, icmpCode, hb0, hb1, icmp4UnusedOctets], trivial, trivial⟩
    · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
        icmp4CodeZeroTypes, hlen8, hcv] at herr
    · unfold icmp4Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hlen8, hid, hseq]
  | V4InformationReply e =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 16 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have hlen8 : (wire o'.val).length = 8 := by omega
    have hid : be16 (wire o'.val) 4 = e.identifier.val := by
      rw [hbe16 4 (by omega), hov]
      have h := be16_fields 16#u8 0#u8 hd.checksum [] (Wire.beBytes 2 e.sequence.val ++ out.val.drop n.val)
        e.identifier.val (u16_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    have hseq : be16 (wire o'.val) 6 = e.sequence.val := by
      rw [hbe16 6 (by omega), hov]
      have h := be16_fields 16#u8 0#u8 hd.checksum (Wire.beBytes 2 e.identifier.val) (out.val.drop n.val)
        e.sequence.val (u16_val_lt _)
      simpa only [fieldsOf, Wire.length_beBytes, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, icmpCode, hb0, hb1, icmp4UnusedOctets], trivial, trivial⟩
    · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
        icmp4CodeZeroTypes, hlen8, hcv] at herr
    · unfold icmp4Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hlen8, hid, hseq]
  | V4TimestampRequest t =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 13 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have hlen20 : (wire o'.val).length = 20 := by omega
    have hid : be16 (wire o'.val) 4 = t.echo.identifier.val := by
      rw [hbe16 4 (by omega), hov]
      have h := be16_fields 13#u8 0#u8 hd.checksum []
        (Wire.beBytes 2 t.echo.sequence.val ++ Wire.beBytes 4 t.originate.val ++
          Wire.beBytes 4 t.receive.val ++ Wire.beBytes 4 t.transmit.val ++ out.val.drop n.val)
        t.echo.identifier.val (u16_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    have hseq : be16 (wire o'.val) 6 = t.echo.sequence.val := by
      rw [hbe16 6 (by omega), hov]
      have h := be16_fields 13#u8 0#u8 hd.checksum (Wire.beBytes 2 t.echo.identifier.val)
        (Wire.beBytes 4 t.originate.val ++ Wire.beBytes 4 t.receive.val ++
          Wire.beBytes 4 t.transmit.val ++ out.val.drop n.val)
        t.echo.sequence.val (u16_val_lt _)
      simpa only [fieldsOf, Wire.length_beBytes, List.append_assoc] using h
    have horig : be32 (wire o'.val) 8 = t.originate.val := by
      rw [hbe32 8 (by omega), hov]
      have h := be32_fields 13#u8 0#u8 hd.checksum
        (Wire.beBytes 2 t.echo.identifier.val ++ Wire.beBytes 2 t.echo.sequence.val)
        (Wire.beBytes 4 t.receive.val ++ Wire.beBytes 4 t.transmit.val ++ out.val.drop n.val)
        t.originate.val (u32_val_lt _)
      simpa only [fieldsOf, List.length_append, Wire.length_beBytes, List.append_assoc] using h
    have hrecv : be32 (wire o'.val) 12 = t.receive.val := by
      rw [hbe32 12 (by omega), hov]
      have h := be32_fields 13#u8 0#u8 hd.checksum
        (Wire.beBytes 2 t.echo.identifier.val ++ Wire.beBytes 2 t.echo.sequence.val ++ Wire.beBytes 4 t.originate.val)
        (Wire.beBytes 4 t.transmit.val ++ out.val.drop n.val)
        t.receive.val (u32_val_lt _)
      simpa only [fieldsOf, List.length_append, Wire.length_beBytes, List.append_assoc] using h
    have hxmit : be32 (wire o'.val) 16 = t.transmit.val := by
      rw [hbe32 16 (by omega), hov]
      have h := be32_fields 13#u8 0#u8 hd.checksum
        (Wire.beBytes 2 t.echo.identifier.val ++ Wire.beBytes 2 t.echo.sequence.val ++
          Wire.beBytes 4 t.originate.val ++ Wire.beBytes 4 t.receive.val)
        (out.val.drop n.val)
        t.transmit.val (u32_val_lt _)
      simpa only [fieldsOf, List.length_append, Wire.length_beBytes, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, icmpCode, hb0, hb1, icmp4UnusedOctets], trivial, trivial⟩
    · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
        icmp4CodeZeroTypes, hlen20, hcv] at herr
    · unfold icmp4Meaning
      simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hlen20, hid, hseq, horig, hrecv, hxmit]
  | V4TimestampReply t =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 14 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have hlen20 : (wire o'.val).length = 20 := by omega
    have hid : be16 (wire o'.val) 4 = t.echo.identifier.val := by
      rw [hbe16 4 (by omega), hov]
      have h := be16_fields 14#u8 0#u8 hd.checksum []
        (Wire.beBytes 2 t.echo.sequence.val ++ Wire.beBytes 4 t.originate.val ++
          Wire.beBytes 4 t.receive.val ++ Wire.beBytes 4 t.transmit.val ++ out.val.drop n.val)
        t.echo.identifier.val (u16_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    have hseq : be16 (wire o'.val) 6 = t.echo.sequence.val := by
      rw [hbe16 6 (by omega), hov]
      have h := be16_fields 14#u8 0#u8 hd.checksum (Wire.beBytes 2 t.echo.identifier.val)
        (Wire.beBytes 4 t.originate.val ++ Wire.beBytes 4 t.receive.val ++
          Wire.beBytes 4 t.transmit.val ++ out.val.drop n.val)
        t.echo.sequence.val (u16_val_lt _)
      simpa only [fieldsOf, Wire.length_beBytes, List.append_assoc] using h
    have horig : be32 (wire o'.val) 8 = t.originate.val := by
      rw [hbe32 8 (by omega), hov]
      have h := be32_fields 14#u8 0#u8 hd.checksum
        (Wire.beBytes 2 t.echo.identifier.val ++ Wire.beBytes 2 t.echo.sequence.val)
        (Wire.beBytes 4 t.receive.val ++ Wire.beBytes 4 t.transmit.val ++ out.val.drop n.val)
        t.originate.val (u32_val_lt _)
      simpa only [fieldsOf, List.length_append, Wire.length_beBytes, List.append_assoc] using h
    have hrecv : be32 (wire o'.val) 12 = t.receive.val := by
      rw [hbe32 12 (by omega), hov]
      have h := be32_fields 14#u8 0#u8 hd.checksum
        (Wire.beBytes 2 t.echo.identifier.val ++ Wire.beBytes 2 t.echo.sequence.val ++ Wire.beBytes 4 t.originate.val)
        (Wire.beBytes 4 t.transmit.val ++ out.val.drop n.val)
        t.receive.val (u32_val_lt _)
      simpa only [fieldsOf, List.length_append, Wire.length_beBytes, List.append_assoc] using h
    have hxmit : be32 (wire o'.val) 16 = t.transmit.val := by
      rw [hbe32 16 (by omega), hov]
      have h := be32_fields 14#u8 0#u8 hd.checksum
        (Wire.beBytes 2 t.echo.identifier.val ++ Wire.beBytes 2 t.echo.sequence.val ++
          Wire.beBytes 4 t.originate.val ++ Wire.beBytes 4 t.receive.val)
        (out.val.drop n.val)
        t.transmit.val (u32_val_lt _)
      simpa only [fieldsOf, List.length_append, Wire.length_beBytes, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, icmpCode, hb0, hb1, icmp4UnusedOctets], trivial, trivial⟩
    · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
        icmp4CodeZeroTypes, hlen20, hcv] at herr
    · unfold icmp4Meaning
      simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hlen20, hid, hseq, horig, hrecv, hxmit]
  | V4DestinationUnreachable code mtu =>
    rw [hmsg] at hkc hmtu hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 3 at hb0
    have hc15 : code.val ≤ 15 := (sent_code_v4 3#u8 code hsc).2.1 rfl
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ (wire o'.val).length := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hcode4 : (code.val = 4) ↔ ∃ v, mtu = .Mtu v := by
      cases mtu with
      | Unused =>
        constructor
        · intro e; have hc4 : code = 4#u8 := UScalar.eq_of_val_eq (by rw [e]; rfl)
          subst hc4; simp [icmp.check_next_hop_mtu] at hmtu
        · rintro ⟨_, h⟩; cases h
      | Mtu v =>
        constructor
        · intro _; exact ⟨v, rfl⟩
        · intro _
          by_cases hc4 : code = 4#u8
          · rw [hc4]; rfl
          · simp [icmp.check_next_hop_mtu, hc4] at hmtu
    have hw4 : be32 (wire o'.val) 4 = mtuNat mtu := by
      rw [hbe32 4 (by omega), hov]
      have hl : mtuNat mtu < 2 ^ 32 := by
        cases mtu with | Unused => norm_num [mtuNat] | Mtu v => simp only [mtuNat]; have := u16_val_lt v; omega
      have h := be32_fields 3#u8 code hd.checksum [] (out.val.drop n.val) (mtuNat mtu) hl
      simpa only [fieldsOf, mtuNat, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    dsimp only
    exact icmp4_encodes_unreach (wire o'.val) ((wire out.val).drop 8) code mtu
      h8 hcv hwc hb0 hb1 hc15 hd8 hdata hcode4 hw4
  | V4Redirect code g =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 5 at hb0
    have hc3 : code.val ≤ 3 := (sent_code_v4 5#u8 code hsc).2.2.1 rfl
    simp [fieldsOf] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hout_len : out.val.length = out.length := rfl
    have hout28 : 28 ≤ out.val.length := by have := hdata.1; simp at this; omega
    have hlen28 : 28 ≤ o'.val.length := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hg : be32 (wire o'.val) 4 = beNat (wire g.val) 0 4 := by
      rw [hbe32 4 (by omega), hov]
      unfold be32
      have hsp : [5#u8, code] ++ Wire.beBytes 2 hd.checksum.val ++ fieldsOf (.V4Redirect code g) ++ out.val.drop n.val =
          ([5#u8, code] ++ Wire.beBytes 2 hd.checksum.val) ++ (g.val ++ out.val.drop n.val) := by
        simp [fieldsOf, List.append_assoc]
      rw [hsp]
      change beNat (wire (([5#u8, code] ++ Wire.beBytes 2 hd.checksum.val) ++ (g.val ++ out.val.drop n.val)))
        ([5#u8, code] ++ Wire.beBytes 2 hd.checksum.val).length 4 = _
      rw [beNat_append_right, beNat_append_left _ _ 0 4 (by simp)]
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, icmpCode, hb0, hb1, icmp4UnusedOctets],
      hdata, by simp; omega⟩
    · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
        icmp4CodeZeroTypes, hcv, hd8] at herr
      · omega
      · have h1 := hdata.1; have h2 := hdata.2.2.2; simp at h1 h2; omega
    · unfold icmp4Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hnot8, h8, hd8, hg]
  | V4TimeExceeded code =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 11 at hb0
    have hc1 : code.val ≤ 1 := (sent_code_v4 11#u8 code hsc).2.2.2.1 (Or.inl rfl)
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hout_len : out.val.length = out.length := rfl
    have hout28 : 28 ≤ out.val.length := by have := hdata.1; simp at this; omega
    have hlen28 : 28 ≤ o'.val.length := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hw4 : be32 (wire o'.val) 4 = 0 := by
      rw [hbe32 4 (by omega), hov]
      have h := be32_fields 11#u8 code hd.checksum [] (out.val.drop n.val) 0 (by norm_num)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, ?_, hdata, by simp; omega⟩
    · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0, hb1, icmp4MinLength, icmp4FixedLength,
        icmp4CodeZeroTypes, hcv, hd8] at herr
      · omega
      · have h1 := hdata.1; have h2 := hdata.2.2.2; simp at h1 h2; omega
    · unfold icmp4Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp4MinLength, hnot8, h8, hd8]
    · intro k' hk'
      dsimp only at hk' ⊢
      simp [icmpType, icmpCode, hb0, hb1, icmp4UnusedOctets] at hk'
      rw [be32_eq] at hw4
      change ((byteAt (wire o'.val) 4 * 256 + byteAt (wire o'.val) 5) * 256 +
        byteAt (wire o'.val) 6) * 256 + byteAt (wire o'.val) 7 = 0 at hw4
      have := byteAt_lt (wire o'.val) 4; have := byteAt_lt (wire o'.val) 5
      have := byteAt_lt (wire o'.val) 6; have := byteAt_lt (wire o'.val) 7
      rcases hk' with rfl | rfl | rfl | rfl <;> omega
  | V4ParameterProblem code ptr =>
    rw [hmsg] at hkc hsl hnf hov hdata; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 12 at hb0
    have hc1 : code.val ≤ 1 := (sent_code_v4 12#u8 code hsc).2.2.2.1 (Or.inr rfl)
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ (wire o'.val).length := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hw4 : be32 (wire o'.val) 4 = ptr.val * 2 ^ 24 := by
      rw [hbe32 4 (by omega), hov]
      have := u8_val_lt ptr
      have h := be32_fields 12#u8 code hd.checksum [] (out.val.drop n.val) (ptr.val * 2 ^ 24) (by norm_num; omega)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    exact icmp4_encodes_param (wire o'.val) ((wire out.val).drop 8) code ptr
      h8 hcv hwc hb0 hb1 hc1 hd8 hdata hw4

/-- RFC 4443 sections 2.3, 3 and 4, sending an ICMPv6 message: `icmp::write`
followed by `icmp::seal6` produces an encoding (`Icmp6Encodes`) of the ICMPv6
message over the caller's data after the header, for every ICMPv6 message the
writer accepts. Any refusal leaves `out` untouched. -/
theorem icmp6_write_seal (src dst : U128) (hd : icmp.Header) (out : Slice U8) :
    (do
      let (r, o) ← icmp.write hd out
      match r with
      | .Ok n =>
        let (ok', o') ← icmp.seal6 src dst o
        ok (core.result.Result.Ok (n, ok'), o')
      | .Err e => ok (core.result.Result.Err e, o)) ⦃ res =>
      match res.1 with
      | .Err _ => res.2 = out
      | .Ok (n, ok') =>
        ok' = true ∧ res.2.length = out.length ∧
        (wire res.2.val).drop n.val = (wire out.val).drop n.val ∧
        match hd.message with
        | .V6DestinationUnreachable c =>
          Icmp6Encodes src.bv dst.bv (.destinationUnreachable (BitVec.ofNat 8 c.val)
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V6PacketTooBig mtu =>
          Icmp6Encodes src.bv dst.bv (.packetTooBig (BitVec.ofNat 32 mtu.val)
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V6TimeExceeded c =>
          Icmp6Encodes src.bv dst.bv (.timeExceeded (BitVec.ofNat 8 c.val)
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V6ParameterProblem c p =>
          Icmp6Encodes src.bv dst.bv (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 p.val)
            ((wire out.val).drop 8)) (wire res.2.val)
        | .V6EchoRequest e =>
          Icmp6Encodes src.bv dst.bv (.echoRequest 0 (BitVec.ofNat 16 e.identifier.val)
            (BitVec.ofNat 16 e.sequence.val) ((wire out.val).drop 8)) (wire res.2.val)
        | .V6EchoReply e =>
          Icmp6Encodes src.bv dst.bv (.echoReply 0 (BitVec.ofNat 16 e.identifier.val)
            (BitVec.ofNat 16 e.sequence.val) ((wire out.val).drop 8)) (wire res.2.val)
        | .V6Unknown k c =>
          Icmp6Encodes src.bv dst.bv
            (if k.val < 128 then .otherError (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) ((wire out.val).drop 4)
             else .otherInformational (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) ((wire out.val).drop 4))
            (wire res.2.val)
        | _ => True ⦄ := by
  apply WP.spec_bind (write_ok_cases hd out)
  rintro ⟨r, o⟩ hr
  dsimp only at hr ⊢
  cases r with
  | Err e => change ok (core.result.Result.Err e, o) ⦃ _ ⦄; rw [WP.spec_ok]; exact hr
  | Ok n =>
  obtain ⟨fam, k, c, hkc, hsc, hmtu, hsl, hnf, hle, hol, hov⟩ := hr
  have h4 : 4 ≤ o.length := by omega
  apply WP.spec_bind (IcmpChecksum.icmp6_seal src dst o)
  rintro ⟨ok', o'⟩ ⟨hl', _, hok⟩
  dsimp only at hl' hok ⊢
  obtain ⟨rfl, hwc, hpres⟩ := hok h4
  change ok (core.result.Result.Ok (n, true), o') ⦃ _ ⦄; rw [WP.spec_ok]
  have hlen' : (wire o'.val).length = out.length := by simp [Slice.length] at hl' hol ⊢; omega
  have hlen_o' : o'.val.length = out.length := by
    rw [← List.length_map (f := fun (x : U8) => UInt8.ofBitVec x.bv)]; exact hlen'
  have hlen_ge : n.val ≤ (wire o'.val).length := by omega
  have hcv : Icmp6ChecksumVerifies src.bv dst.bv (wire o'.val) := by
    unfold Icmp6ChecksumVerifies
    have hplen : (pseudoHeader6 src.bv dst.bv (wire o'.val).length nhIcmpv6).length = 40 := by
      rw [IcmpChecksum.pseudo_wire, List.length_map, IcmpChecksum.pseudo_length]
    exact checksum_verifies_of_withChecksum _ 42 rfl (by rw [List.length_append, hplen]; omega) hwc
  have hdrop_n : (wire o'.val).drop n.val = (wire out.val).drop n.val := by
    have h1 := seal_preserves_drop o.val o'.val n.val (by omega) hl' hpres
    rw [h1, hov, List.map_append, List.map_drop, List.drop_left' (by simp [Wire.beBytes]; omega)]
  refine ⟨rfl, hl'.trans hol, hdrop_n, ?_⟩
  have hb0 : byteAt (wire o'.val) 0 = k.val := by
    rw [hpres 0 (by omega) (by omega), hov]; simp [byteAt]
  have hb1 : byteAt (wire o'.val) 1 = c.val := by
    rw [hpres 1 (by omega) (by omega), hov]; simp [byteAt]
  have hbe : ∀ j, 4 ≤ j → byteAt (wire o'.val) j = byteAt (wire o.val) j :=
    fun j hj => hpres j (by omega) (by omega)
  have hbe16 : ∀ j, 4 ≤ j → be16 (wire o'.val) j = be16 (wire o.val) j := fun j hj => by
    rw [be16_eq, be16_eq, hbe j hj, hbe (j + 1) (by omega)]
  have hbe32 : ∀ j, 4 ≤ j → be32 (wire o'.val) j = be32 (wire o.val) j := fun j hj => by
    rw [be32_eq, be32_eq, hbe j hj, hbe (j + 1) (by omega), hbe (j + 2) (by omega), hbe (j + 3) (by omega)]
  cases hmsg : hd.message with
  | V4EchoReply _ | V4DestinationUnreachable _ _ | V4SourceQuench | V4Redirect _ _
  | V4EchoRequest _ | V4TimeExceeded _ | V4ParameterProblem _ _ | V4TimestampRequest _
  | V4TimestampReply _ | V4InformationRequest _ | V4InformationReply _ | V4Unknown _ _ => trivial
  | V6DestinationUnreachable code =>
    rw [hmsg] at hkc hsl hnf hov; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 1 at hb0
    have hc6 : code.val ≤ 6 := (sent_code_v6 1#u8 code hsc).1 rfl
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hw4 : be32 (wire o'.val) 4 = 0 := by
      rw [hbe32 4 (by omega), hov]
      have h := be32_fields 1#u8 code hd.checksum [] (out.val.drop n.val) 0 (by norm_num)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0, hw4], by simp [icmpType, hb0],
      by simp [icmpType, icmpCode, hb0, hb1, hc6], by simp [icmpType, hb0], by simp [icmpType, hb0]⟩
    · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hcv] at herr; omega
    · unfold icmp6Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hnot8, h8, hd8]
  | V6PacketTooBig mtu =>
    rw [hmsg] at hkc hsl hnf hov; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 2 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hw4 : be32 (wire o'.val) 4 = mtu.val := by
      rw [hbe32 4 (by omega), hov]
      have h := be32_fields 2#u8 0#u8 hd.checksum [] (out.val.drop n.val) mtu.val (u32_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0], by simp [icmpType, icmpCode, hb0, hb1],
      by simp [icmpType, hb0], by simp [icmpType, hb0], by simp [icmpType, hb0]⟩
    · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hcv] at herr; omega
    · unfold icmp6Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hnot8, h8, hd8, hw4]
  | V6TimeExceeded code =>
    rw [hmsg] at hkc hsl hnf hov; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 3 at hb0
    have hc1 : code.val ≤ 1 := (sent_code_v6 3#u8 code hsc).2.2.1 rfl
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hw4 : be32 (wire o'.val) 4 = 0 := by
      rw [hbe32 4 (by omega), hov]
      have h := be32_fields 3#u8 code hd.checksum [] (out.val.drop n.val) 0 (by norm_num)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0, hw4], by simp [icmpType, hb0],
      by simp [icmpType, hb0], by simp [icmpType, icmpCode, hb0, hb1, hc1], by simp [icmpType, hb0]⟩
    · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hcv] at herr; omega
    · unfold icmp6Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hnot8, h8, hd8]
  | V6ParameterProblem code ptr =>
    rw [hmsg] at hkc hsl hnf hov; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 4 at hb0
    have hc3 : code.val ≤ 3 := (sent_code_v6 4#u8 code hsc).2.2.2.1 rfl
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hw4 : be32 (wire o'.val) 4 = ptr.val := by
      rw [hbe32 4 (by omega), hov]
      have h := be32_fields 4#u8 code hd.checksum [] (out.val.drop n.val) ptr.val (u32_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0], by simp [icmpType, hb0],
      by simp [icmpType, hb0], by simp [icmpType, hb0], by simp [icmpType, icmpCode, hb0, hb1, hc3]⟩
    · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hcv] at herr; omega
    · unfold icmp6Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hnot8, h8, hd8, hw4]
  | V6EchoRequest e =>
    rw [hmsg] at hkc hsl hnf hov; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 128 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hid : be16 (wire o'.val) 4 = e.identifier.val := by
      rw [hbe16 4 (by omega), hov]
      have h := be16_fields 128#u8 0#u8 hd.checksum [] (Wire.beBytes 2 e.sequence.val ++ out.val.drop n.val)
        e.identifier.val (u16_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    have hseq : be16 (wire o'.val) 6 = e.sequence.val := by
      rw [hbe16 6 (by omega), hov]
      have h := be16_fields 128#u8 0#u8 hd.checksum (Wire.beBytes 2 e.identifier.val) (out.val.drop n.val)
        e.sequence.val (u16_val_lt _)
      simpa only [fieldsOf, Wire.length_beBytes, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0], by simp [icmpType, hb0],
      by simp [icmpType, hb0], by simp [icmpType, hb0], by simp [icmpType, hb0]⟩
    · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hcv] at herr; omega
    · unfold icmp6Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hnot8, h8, hd8, hid, hseq]
  | V6EchoReply e =>
    rw [hmsg] at hkc hsl hnf hov; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    change byteAt (wire o'.val) 0 = 129 at hb0; change byteAt (wire o'.val) 1 = 0 at hb1
    simp [fieldsOf, Wire.beBytes] at hnf
    have h8 : 8 ≤ o'.val.length := by omega
    have hnot8 : ¬ o'.val.length < 8 := by omega
    have hd8 : (wire o'.val).drop 8 = (wire out.val).drop 8 := by rw [← hnf]; exact hdrop_n
    have hid : be16 (wire o'.val) 4 = e.identifier.val := by
      rw [hbe16 4 (by omega), hov]
      have h := be16_fields 129#u8 0#u8 hd.checksum [] (Wire.beBytes 2 e.sequence.val ++ out.val.drop n.val)
        e.identifier.val (u16_val_lt _)
      simpa only [fieldsOf, List.nil_append, List.length_nil, Nat.add_zero, List.append_assoc] using h
    have hseq : be16 (wire o'.val) 6 = e.sequence.val := by
      rw [hbe16 6 (by omega), hov]
      have h := be16_fields 129#u8 0#u8 hd.checksum (Wire.beBytes 2 e.identifier.val) (out.val.drop n.val)
        e.sequence.val (u16_val_lt _)
      simpa only [fieldsOf, Wire.length_beBytes, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0], by simp [icmpType, hb0],
      by simp [icmpType, hb0], by simp [icmpType, hb0], by simp [icmpType, hb0]⟩
    · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hcv] at herr; omega
    · unfold icmp6Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hnot8, h8, hd8, hid, hseq]
  | V6Unknown kind code =>
    rw [hmsg] at hkc hsl hnf hov; simp [icmp.kind_and_code] at hkc
    obtain ⟨rfl, rfl, rfl⟩ := hkc
    have hne_val : ∀ v : U8, v = 1#u8 ∨ v = 2#u8 ∨ v = 3#u8 ∨ v = 4#u8 ∨ v = 128#u8 ∨ v = 129#u8 →
        kind ≠ v := by
      rintro v hv rfl
      have h1 : icmp.header_length .V6 kind = ok 8#usize := by
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      change (do
        let i ← icmp.header_length .V6 kind
        if i = 4#usize then ok (core.result.Result.Ok 4#usize)
        else ok (core.result.Result.Err icmp.Error.Type)) = ok (core.result.Result.Ok n) at hsl
      rw [h1] at hsl
      simp at hsl
    have hne : kind.val ≠ 1 ∧ kind.val ≠ 2 ∧ kind.val ≠ 3 ∧ kind.val ≠ 4 ∧
        kind.val ≠ 128 ∧ kind.val ≠ 129 :=
      ⟨fun h => hne_val 1#u8 (Or.inl rfl) (UScalar.eq_of_val_eq (by rw [h]; rfl)),
       fun h => hne_val 2#u8 (Or.inr (Or.inl rfl)) (UScalar.eq_of_val_eq (by rw [h]; rfl)),
       fun h => hne_val 3#u8 (Or.inr (Or.inr (Or.inl rfl))) (UScalar.eq_of_val_eq (by rw [h]; rfl)),
       fun h => hne_val 4#u8 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (UScalar.eq_of_val_eq (by rw [h]; rfl)),
       fun h => hne_val 128#u8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (UScalar.eq_of_val_eq (by rw [h]; rfl)),
       fun h => hne_val 129#u8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (UScalar.eq_of_val_eq (by rw [h]; rfl))⟩
    simp [fieldsOf] at hnf
    have hlen4 : 4 ≤ o'.val.length := by omega
    have hnot4 : ¬ o'.val.length < 4 := by omega
    have hd4 : (wire o'.val).drop 4 = (wire out.val).drop 4 := by rw [← hnf]; exact hdrop_n
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0, hne], by simp [icmpType, hb0, hne],
      by simp [icmpType, hb0, hne], by simp [icmpType, hb0, hne], by simp [icmpType, hb0, hne]⟩
    · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hne, hcv] at herr; omega
    · unfold icmp6Meaning; simp [icmpType, icmpCode, hb0, hb1, icmp6IsKnown, hne, hnot4, hlen4, hd4]
      split_ifs <;> rfl

#print axioms icmp4_write_seal
#print axioms icmp6_write_seal

end IcmpWrite
