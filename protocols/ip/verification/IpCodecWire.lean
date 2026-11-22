import FictionetProtoIp
import IpProtoSpec
import CodecMeaning.Checksum
import CodecMeaning.Emit

open Aeneas Aeneas.Std Result
open fictionet_proto_ip fictionet_codec CodecMeaning Library

namespace IpCodecWire

def octets (bytes : List U8) : List UInt8 :=
  bytes.map fun b => UInt8.ofBitVec b.bv

theorem toWire_octets (bytes : List U8) : FictionetSpec.Ip.toWire (octets bytes) = bytes := by
  induction bytes with
  | nil => rfl
  | cons b rest ih =>
    change ⟨(UInt8.ofBitVec b.bv).toBitVec⟩ :: FictionetSpec.Ip.toWire (octets rest) = b :: rest
    cases b
    simp [ih]

/-- The complete-buffer checksum used by both translated IPv4 operations is
zero exactly for the header octets that pass the wire specification. -/
theorem checksum_verifies (bytes : Slice U8) :
    checksum.internet bytes ⦃ value =>
      value.val = 0 ↔ FictionetSpec.Ip.ChecksumVerifies (octets bytes.val) ⦄ := by
  apply WP.spec_mono (internet_spec bytes)
  intro value equals
  rw [equals, FictionetSpec.Ip.ChecksumVerifies, toWire_octets]
  unfold Wire.internetChecksum
  have range : Wire.onesSum bytes.val < 65536 := Wire.foldCarries_lt _
  omega

private theorem next_at_header (s : ip.ReadIpv4) (last : s.at.val + 1 = s.length.val) :
    Usize.checked_add s.at 1#usize = some s.length := by
  have checked := Usize.checked_add_bv_spec s.at 1#usize
  cases h : Usize.checked_add s.at 1#usize with
  | none =>
    rw [h] at checked
    have bound := s.length.hBounds
    simp at checked
    scalar_tac
  | some next =>
    rw [h] at checked
    congr 1
    apply UScalar.eq_of_val_eq
    simpa [last] using checked.2.1

private theorem shl8 (x : U16) : x <<< 8#i32 = ok ⟨x.bv.shiftLeft 8⟩ := by
  show UScalar.shiftLeft_IScalar x 8#i32 = _
  rfl

/-- The Total Length field of the header the parser keeps: octets 2 and 3,
high first. -/
def totalLength (s : ip.ReadIpv4) : Nat :=
  s.header.val[2]!.val * 256 + s.header.val[3]!.val

/-- A 16-bit field from its two octets, high first, as `finish_byte` builds
it: the high octet shifted up eight, the low octet or-ed in. -/
theorem be16_val (a b : U8) :
    ((⟨(core.convert.num.FromU16U8.from a).bv.shiftLeft 8⟩ : U16) |||
      core.convert.num.FromU16U8.from b).val = a.val * 256 + b.val := by
  have ha' : a.bv.toNat < 256 := Nat.lt_of_lt_of_le a.bv.isLt (by norm_num)
  have hb' : b.bv.toNat < 256 := Nat.lt_of_lt_of_le b.bv.isLt (by norm_num)
  show ((a.bv.setWidth 16 <<< 8) ||| b.bv.setWidth 16).toNat = a.bv.toNat * 256 + b.bv.toNat
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : a.bv.toNat < 2 ^ 16),
    Nat.mod_eq_of_lt (by omega : b.bv.toNat < 2 ^ 16),
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : a.bv.toNat <<< 8 < 2 ^ 16),
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b.bv.toNat < 2 ^ 8), Nat.shiftLeft_eq]

/-- An octet of the header the parser keeps, at a place inside it. -/
theorem header_at (s : ip.ReadIpv4) (i : Usize) (h : i.val < 60) :
    Array.index_usize s.header i = ok s.header.val[i.val]! := by
  have hl : i.val < s.header.val.length := by simp; omega
  simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl,
    getElem!_pos s.header.val i.val hl]

/-- With a complete, framed header whose options pass the contents check
(`check_v4_option_contents`; `Ipv4HeaderRfc.finish_last` covers the header
whose options do not), the translated finish operation accepts exactly when
the IPv4 wire checksum verifies over those header bytes. -/
theorem ipv4_finish_checksum (s : ip.ReadIpv4) (last : s.at.val + 1 = s.length.val)
    (fits : s.length.val ≤ 60) (total : s.length.val ≤ totalLength s)
    (optionsDone : s.option_length = false) (optionBytes : s.option_left = 0#usize)
    (contents : ip.check_v4_option_contents s.header s.length .Receive ⦃ r => r = .Ok () ⦄) :
    ip.ReadIpv4.finish_byte s ⦃ result =>
      (result.1 = .Ok () ↔ FictionetSpec.Ip.ChecksumVerifies
        (octets (s.header.val.take s.length.val))) ∧
      (result.1 = .Ok () → result.2.at = s.length ∧ result.2.done = true ∧
        result.2.payload_length.val = totalLength s - s.length.val) ⦄ := by
  have add := next_at_header s last
  have i2 : Array.index_usize s.header 2#usize = ok s.header.val[2]! :=
    header_at s 2#usize (by simp)
  have i3 : Array.index_usize s.header 3#usize = ok s.header.val[3]! :=
    header_at s 3#usize (by simp)
  let field : U16 := (⟨(core.convert.num.FromU16U8.from s.header.val[2]!).bv.shiftLeft 8⟩ : U16) |||
    core.convert.num.FromU16U8.from s.header.val[3]!
  have fieldVal : field.val = totalLength s := be16_val _ _
  let wide := core.convert.num.FromUsizeU16.from field
  have wideVal : wide.val = totalLength s := by
    rw [core.convert.num.FromUsizeU16.from_val_eq]; exact fieldVal
  have checked := Usize.checked_sub_bv_spec wide s.length
  cases subtract : Usize.checked_sub wide s.length with
  | none =>
    rw [subtract] at checked
    omega
  | some payload =>
    rw [subtract] at checked
    unfold ip.ReadIpv4.finish_byte
    simp only [lift, add, bind_ok, core.option.Option.ok_or_some,
      core.result.Result.Insts.CoreOpsTry.branch, bne_self_eq_false, Bool.false_eq_true,
      ite_false, optionsDone, optionBytes]
    apply WP.spec_bind contents
    intro r hr
    subst hr
    simp only [bind_ok, i2, i3, shl8]
    dsimp only [wide, field] at subtract
    simp only [subtract, core.option.Option.ok_or_some, bind_ok]
    have headerFits : s.length ≤ (Array.to_slice s.header).length := by
      have h := s.header.property
      scalar_tac
    simp only [bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
      ite_eq_left headerFits, core.option.Option.ok_or_some]
    apply WP.spec_bind (checksum_verifies _)
    intro sum verified
    simp only [List.slice, Nat.sub_zero, List.drop_zero, Slice.from_val, Array.to_slice] at verified
    have lengthEq : (UScalar.cast .U16 payload).val = totalLength s - s.length.val := by
      rw [UScalar.cast_val_eq, checked.2.1, wideVal]
      apply Nat.mod_eq_of_lt
      have bound : totalLength s < 65536 := by rw [← fieldVal]; exact field.hBounds
      scalar_tac
    split
    · rename_i bad
      have nz : sum.val ≠ 0 := by scalar_tac
      simp [WP.spec_ok, ← verified, nz]
    · rename_i good
      have same : sum = 0#u16 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr good)
      have zero : sum.val = 0 := by rw [same]; rfl
      simp [WP.spec_ok, ← verified, zero, lengthEq]

/-- The IPv4 emitter writes precisely the unsent prefix of its header,
independently of how the output capacity is split across calls. -/
theorem ipv4_put_writes (s : ip.PutIpv4) (position : s.at.val ≤ s.length.val)
    (bound : s.length.val ≤ 60) :
    Writes ip.PutIpv4.Insts.Fictionet_codecEmitEmit s
      ((s.bytes.val.take s.length.val).drop s.at.val) := by
  refine writes_of_step (fun e bytes => e.at.val ≤ e.length.val ∧ e.length.val ≤ 60 ∧
    bytes = (e.bytes.val.take e.length.val).drop e.at.val) ?_ ⟨position, bound, rfl⟩
  intro e W invariant
  obtain ⟨ha, hl, same⟩ := invariant
  subst W
  intro out
  have arraySize : e.bytes.val.length = 60 := e.bytes.property
  have remaining : (core.num.Usize.saturating_sub e.length e.at).val = e.length.val - e.at.val :=
    usize_sat_sub_val _ _
  generalize hsub : core.num.Usize.saturating_sub e.length e.at = left at remaining
  generalize hmin : core.cmp.impls.OrdUsize.min left (Slice.len out) = count
  have countVal : count.val = min (e.length.val - e.at.val) out.val.length := by
    rw [← hmin]
    simp [remaining]
  have endVal : (core.num.Usize.saturating_add e.at count).val = e.at.val + count.val := by
    have := usize_sat_add_val e.at count
    scalar_tac
  generalize hadd : core.num.Usize.saturating_add e.at count = finish at endVal
  have inputRange : e.at ≤ finish ∧ finish.val ≤ (Array.to_slice e.bytes).length := by
    simp [Array.to_slice, arraySize]
    scalar_tac
  have outputRange : count.val ≤ out.length := by scalar_tac
  simp only [ip.PutIpv4.Insts.Fictionet_codecEmitEmit.emit, lift, bind_ok, hsub, hmin, hadd,
    core.slice.Slice.get, core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, inputRange, outputRange, and_self, ↓reduceIte,
    core.slice.Slice.copy_from_slice, uncurry_apply_pair]
  have hlen : (Slice.from (List.slice e.at.val finish.val (Array.to_slice e.bytes).val)
      (by scalar_tac) : Slice U8).length = count.val := by
    simp [List.slice, Array.to_slice, arraySize]
    omega
  have eqLength : (Slice.from (List.slice 0 count.val out.val)
      (by scalar_tac) : Slice U8).len =
      (Slice.from (List.slice e.at.val finish.val (Array.to_slice e.bytes).val)
      (by scalar_tac) : Slice U8).len := by
    apply UScalar.eq_of_val_eq
    simp [List.slice, Array.to_slice, arraySize]
    omega
  simp only [eqLength, ↓reduceIte, bind_ok, hlen, ↓reduceDIte]
  have wireLen : ((e.bytes.val.take e.length.val).drop e.at.val).length =
      e.length.val - e.at.val := by simp [arraySize, Nat.min_eq_left hl]
  refine ⟨count, _, _, _, rfl, by rw [countVal, wireLen, Nat.min_comm], ?_, ?_, ?_⟩
  · simp only [Slice.from_val, List.setSlice!, List.slice, List.take_zero, List.nil_append,
      Nat.sub_zero, List.length_take, Nat.zero_add, Array.to_slice]
    rw [show finish.val - e.at.val = count.val by omega,
      show min (min count.val (e.bytes.val.drop e.at.val).length) out.val.length = count.val by
        simp [arraySize]; omega]
    have fits : count.val ≤ e.length.val - e.at.val := by omega
    simp only [List.drop_take, List.take_take, Nat.min_self, Nat.min_eq_left fits]
  · rw [wireLen]
    simp only [decide_eq_true_eq]
    scalar_tac
  · exact ⟨by simpa using (show finish.val ≤ e.length.val by omega), hl,
      by simp [List.drop_drop, endVal]⟩

def extensionProtocol : ip.ExtensionKind → Nat
  | .HopByHop => 0
  | .DestinationOptions => 60
  | .Routing => 43
  | .Fragment => 44
  | .Authentication => 51

/-- The length byte of an IPv6 extension header uses the wire-spec size.
Authentication additionally requires a nonzero length code and eight-octet
alignment on IPv6. -/
theorem extension_read_length (s : ip.ReadExtension) (byte : U8) (atLength : s.at = 1#usize)
    (auth : s.kind = .Authentication → byte ≠ 0#u8 ∧
      (s.family = .V6 → byte &&& 1#u8 = 0#u8)) :
    ip.ReadExtension.header_byte s byte ⦃ result =>
      result.1 = .Ok () ∧
      result.2.length.val = FictionetSpec.Ip.extSize (extensionProtocol s.kind) byte.val ⦄ := by
  have fromByte := core.convert.num.FromUsizeU8.from_val_eq byte
  have bound := U8.le_max byte
  unfold ip.ReadExtension.header_byte
  simp only [atLength, show (1#usize : Usize) ≠ 0#usize by decide]
  cases kind : s.kind
  all_goals simp only [extensionProtocol, FictionetSpec.Ip.extSize, FictionetSpec.Ip.nhFragment,
    FictionetSpec.Ip.nhAuth, ite_true, ite_false]
  case Authentication =>
    have ok := auth kind
    cases fam : s.family
    · simp [ok.1, lift, bind_ok]
      step*
    · simp [ok.1, ok.2 fam, lift, bind_ok]
      step*
  all_goals
    first
    | exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
    | (simp only [lift, bind_ok]; step*)

/-- Echo Request types used by the wire readers in IPv4 and IPv6. -/
def echoRequestType : icmp.Family → U8
  | .V4 => 8#u8
  | .V6 => 128#u8

/-- The translated code check accepts a request exactly when its code is
zero, as used by the wire specification for conforming echo requests. -/
theorem echo_request_code (family : icmp.Family) (code : U8) :
    icmp.check_received_code family (echoRequestType family) code =
      .ok (if code.val = 0 then .Ok () else .Err .Code) := by
  have zero : code = (0#u8 : U8) ↔ code.val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
  cases family <;>
    change (if code = (0#u8 : U8) then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _ <;>
    simp only [zero] <;> split <;> rfl

#print axioms checksum_verifies
#print axioms ipv4_finish_checksum
#print axioms echo_request_code
#print axioms ipv4_put_writes
#print axioms extension_read_length

end IpCodecWire
