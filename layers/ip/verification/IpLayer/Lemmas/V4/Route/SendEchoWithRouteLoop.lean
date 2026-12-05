import IcmpWrite
import IpLayer.Lemmas.V4.Route.ReverseSourceRoute
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.SpecFields.Ipv4Codec
import IpLayer.Lemmas.SpecFields.WireSpec

/-! # IP layer proofs: V4 Route

This file: `send_echo_with_route_loop_spec`, `echo_reply_payload_exists`, `direct_echo_reply_witness`, `route_echo_reply_witness`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4
open scoped Classical

theorem send_echo_with_route_loop_spec (a : Std.Array U32 9#usize) (cnt : Usize)
    (hcnt : cnt.val ≤ 9) :
    ∀ (n : Nat) (k : Usize) (out : Slice U8), cnt.val - k.val ≤ n →
      23 + cnt.val * 4 ≤ out.length →
      v4.send_echo_with_route_loop a cnt out k ⦃ out' =>
        out'.length = out.length ∧
        out'.val.take (23 + k.val * 4) = out.val.take (23 + k.val * 4) ∧
        out'.val.drop (23 + cnt.val * 4) = out.val.drop (23 + cnt.val * 4) ∧
        out'.val.slice (23 + k.val * 4) (23 + cnt.val * 4) = routeHopsBytes ((a.val.take cnt.val).drop k.val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k out hk hlen
    rw [v4.send_echo_with_route_loop]
    have hge : ¬ (k < cnt) := by scalar_tac
    simp only [hge, ↓reduceIte]
    rw [WP.spec_ok]
    have hkeq : k.val ≥ cnt.val := by scalar_tac
    have hdrop : (a.val.take cnt.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp; omega
    refine ⟨rfl, rfl, rfl, ?_⟩
    rw [hdrop]; unfold List.slice routeHopsBytes; simp [show 23 + cnt.val * 4 - (23 + k.val * 4) = 0 by omega]
  | succ n ih =>
    intro k out hk hlen
    rw [v4.send_echo_with_route_loop]
    by_cases hlt : k < cnt
    · simp only [hlt, ↓reduceIte]
      have hkv : k.val < cnt.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨off, hoff⟩
      step as ⟨i2, hi2⟩
      obtain ⟨s, back, hmut, hwin⟩ :=
        range_index_mut_ok out { start := off, «end» := i2 } (by scalar_tac) (by scalar_tac)
      have hsv := hwin.val_eq; have hsl := hwin.length_eq; have hback := hwin.back_eq
      rw [hmut, bind_ok]
      step with Array.index_usize_spec a k (by scalar_tac) as ⟨ak, hak⟩
      simp only [lift, bind_ok]
      obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec (show
          core.slice.Slice.copy_from_slice core.marker.CopyU8 s (Array.to_slice (core.num.U32.to_be_bytes ak)) ⦃ s2 =>
            s2.val = (core.num.U32.to_be_bytes ak).val ⦄ by
        step as ⟨s2, hs2⟩; rw [hs2]; simp [Array.to_slice])
      rw [hs2, bind_ok]
      step as ⟨k1, hk1⟩
      let out1 := back s2
      have hout1_v : out1.val = out.val.setSlice! off.val (core.num.U32.to_be_bytes ak).val := by
        rw [hback, hs2v]
      have hout1_len : out1.length = out.length := by
        show out1.val.length = out.val.length; rw [hout1_v, List.length_setSlice!]
      have h4ak : (core.num.U32.to_be_bytes ak).val.length = 4 := by simp
      have htake1 : out1.val.take (23 + k.val * 4) = out.val.take (23 + k.val * 4) := by
        rw [hout1_v]; apply List.ext_getElem
        · simp [List.length_setSlice!]
        · intro j hj1 hj2
          rw [List.getElem_take, List.getElem_take]
          have hj_lt : j < off.val := by simp at hj1; omega
          have := List.setSlice!_getElem?_prefix out.val (core.num.U32.to_be_bytes ak).val off.val j hj_lt
          rw [List.getElem?_eq_getElem (by rw [List.length_setSlice!]; simp at hj1; omega),
              List.getElem?_eq_getElem (by simp at hj2; omega)] at this
          exact Option.some.inj this
      have hslice_ak : out1.val.slice (23 + k.val * 4) (23 + k1.val * 4) = (core.num.U32.to_be_bytes ak).val := by
        rw [hout1_v]; apply List.ext_getElem
        · simp [List.slice_length, List.length_setSlice!, h4ak]; simp only [Slice.length] at hlen; omega
        · intro j hj1 hj2
          have hj4 : j < 4 := by simpa [h4ak] using hj2
          have hget : (out.val.setSlice! off.val (core.num.U32.to_be_bytes ak).val)[off.val + j]? =
              (core.num.U32.to_be_bytes ak).val[j]? := by
            rw [List.setSlice!_getElem?_middle out.val (core.num.U32.to_be_bytes ak).val off.val (off.val + j)
              ⟨by omega, by omega, by simp only [Slice.length] at hlen; omega⟩]
            simp
          have h1 : (out.val.setSlice! off.val (core.num.U32.to_be_bytes ak).val).slice (23 + k.val * 4) (23 + k1.val * 4)
              = (out.val.setSlice! off.val (core.num.U32.to_be_bytes ak).val).slice off.val (off.val + 4) := by
            congr 1 <;> omega
          have hgs := List.getElem?_slice off.val (off.val + 4) j
            (out.val.setSlice! off.val (core.num.U32.to_be_bytes ak).val)
            ⟨by rw [List.length_setSlice!]; simp only [Slice.length] at hlen; omega, by omega⟩
          rw [← h1, List.getElem?_eq_getElem hj1] at hgs
          exact Option.some.inj (hgs.trans (hget.trans (List.getElem?_eq_getElem hj2)))
      have hdrop1 : out1.val.drop (23 + cnt.val * 4) = out.val.drop (23 + cnt.val * 4) := by
        rw [hout1_v]; apply List.ext_getElem
        · simp [List.length_setSlice!]
        · intro j hj1 hj2
          rw [List.getElem_drop, List.getElem_drop]
          have := List.setSlice!_getElem?_suffix out.val (core.num.U32.to_be_bytes ak).val off.val
            (23 + cnt.val * 4 + j) (by omega)
          rw [List.getElem?_eq_getElem (by rw [List.length_setSlice!]; simp at hj1; omega),
              List.getElem?_eq_getElem (by simp at hj2; omega)] at this
          exact Option.some.inj this
      apply WP.spec_mono (ih k1 out1 (by omega) (by rw [hout1_len]; exact hlen))
      intro out' ⟨hlen', htk', hdr', hsl'⟩
      refine ⟨hlen'.trans hout1_len, ?_, hdr'.trans hdrop1, ?_⟩
      · have : out'.val.take (23 + k.val * 4) = (out'.val.take (23 + k1.val * 4)).take (23 + k.val * 4) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [this, htk', List.take_take, Nat.min_eq_left (by omega), htake1]
      · have hsplit : out'.val.slice (23 + k.val * 4) (23 + cnt.val * 4) =
            out'.val.slice (23 + k.val * 4) (23 + k1.val * 4) ++ out'.val.slice (23 + k1.val * 4) (23 + cnt.val * 4) := by
          unfold List.slice
          have hk1_v : k1.val = k.val + 1 := by omega
          have h1 : out'.val.drop (23 + k.val * 4) =
              (out'.val.drop (23 + k.val * 4)).take (23 + k1.val * 4 - (23 + k.val * 4)) ++
              (out'.val.drop (23 + k.val * 4)).drop (23 + k1.val * 4 - (23 + k.val * 4)) :=
            (List.take_append_drop _ _).symm
          conv_lhs => rw [h1]
          rw [List.take_append, List.take_take, Nat.min_eq_right (by omega), List.drop_drop]
          have hl : ((out'.val.drop (23 + k.val * 4)).take (23 + k1.val * 4 - (23 + k.val * 4))).length =
              23 + k1.val * 4 - (23 + k.val * 4) := by
            rw [List.length_take, List.length_drop]; simp only [Slice.length] at hlen hlen' hout1_len; omega
          rw [hl]
          have hsub_eq : 23 + cnt.val * 4 - (23 + k.val * 4) - (23 + k1.val * 4 - (23 + k.val * 4)) =
              23 + cnt.val * 4 - (23 + k1.val * 4) := by omega
          have hadd_eq : 23 + k.val * 4 + (23 + k1.val * 4 - (23 + k.val * 4)) = 23 + k1.val * 4 := by omega
          rw [hsub_eq, hadd_eq]
        have hsl_head : out'.val.slice (23 + k.val * 4) (23 + k1.val * 4) = (core.num.U32.to_be_bytes ak).val := by
          rw [← hslice_ak]; unfold List.slice
          rw [show 23 + k1.val * 4 - (23 + k.val * 4) = 23 + k1.val * 4 - (23 + k.val * 4) from rfl,
              ← List.drop_take, ← List.drop_take, htk']
        have hdrop_a : (a.val.take cnt.val).drop k.val = ak :: (a.val.take cnt.val).drop k1.val := by
          have hklt_t : k.val < (a.val.take cnt.val).length := by simp; omega
          rw [List.drop_eq_getElem_cons hklt_t, List.getElem_take, ← hak, hk1]
        rw [hsplit, hsl_head, hsl', hdrop_a]
        simp [routeHopsBytes]
    · simp only [hlt, ↓reduceIte]
      rw [WP.spec_ok]
      have hge : cnt.val ≤ k.val := by scalar_tac
      have hdrop : (a.val.take cnt.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp; omega
      refine ⟨rfl, rfl, rfl, ?_⟩
      rw [hdrop]; unfold List.slice routeHopsBytes; simp [show 23 + cnt.val * 4 - (23 + k.val * 4) = 0 by omega]

/-- Pure ICMPv4 Echo Reply payload bytes (`Icmp4Encodes`). -/
theorem echo_reply_payload_exists (id sq : BitVec 16) (pay : Bytes) :
    ∃ m : List U8, m.length = 8 + pay.length ∧ Icmp4Encodes (.echoReply 0 id sq pay) (wire m) := by
  let raw : List U8 :=
    [0#u8, 0#u8, 0#u8, 0#u8,
     Wire.byte (id.toNat / 256), Wire.byte id.toNat,
     Wire.byte (sq.toNat / 256), Wire.byte sq.toNat] ++
    pay.map (fun b => (⟨b.toBitVec⟩ : U8))
  let csum : Nat := Wire.internetChecksum raw
  let m : List U8 :=
    [0#u8, 0#u8, Wire.byte (csum / 256), Wire.byte csum,
     Wire.byte (id.toNat / 256), Wire.byte id.toNat,
     Wire.byte (sq.toNat / 256), Wire.byte sq.toNat] ++
    pay.map (fun b => (⟨b.toBitVec⟩ : U8))
  refine ⟨m, by dsimp only [m]; simp; omega, ?_⟩
  have hdrop8 : (wire m).drop 8 = pay := by
    let hd8 : List U8 := [0#u8, 0#u8, Wire.byte (csum / 256), Wire.byte csum,
      Wire.byte (id.toNat / 256), Wire.byte id.toNat, Wire.byte (sq.toNat / 256), Wire.byte sq.toNat]
    have hhd_len : (wire hd8).length = 8 := by simp [hd8, wire]
    have h1 : wire m = wire hd8 ++ pay.map (fun b => UInt8.ofBitVec b.toBitVec) := by
      dsimp only [m, hd8]; simp only [wire, List.map_append, List.map_cons, List.map_nil, List.map_map,
        List.cons_append, List.nil_append]; rfl
    rw [h1, ← hhd_len, List.drop_left]
    exact List.map_id pay
  have hlen : (wire m).length = 8 + pay.length := by dsimp only [m]; simp [wire]; omega
  have hb0 : byteAt (wire m) 0 = 0 := rfl
  have hb1 : byteAt (wire m) 1 = 0 := rfl
  have hbe4 : be16 (wire m) 4 = id.toNat := by
    unfold be16 beNat; rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
      show byteAt (wire m) 4 = (Wire.byte (id.toNat / 256)).val from rfl,
      show byteAt (wire m) 5 = (Wire.byte id.toNat).val from rfl, Wire.byte_val]
    have := id.isLt; omega
  have hbe6 : be16 (wire m) 6 = sq.toNat := by
    unfold be16 beNat; rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
      show byteAt (wire m) 6 = (Wire.byte (sq.toNat / 256)).val from rfl,
      show byteAt (wire m) 7 = (Wire.byte sq.toNat).val from rfl, Wire.byte_val]
    have := sq.isLt; omega
  have hraw_eq : overwrite (wire m) 2 [0, 0] = wire raw := by
    simp [overwrite, m, raw, wire]
  have htoW : toWire (wire raw) = raw := by
    change toWire (IpCodecWire.octets raw) = raw
    exact IpCodecWire.toWire_octets raw
  have hwith : withChecksum (wire m) 2 = wire m := by
    unfold withChecksum
    rw [hraw_eq]; dsimp only; rw [htoW]
    have hnat2 : natBytes 2 csum = [UInt8.ofBitVec (Wire.byte (csum / 256)).bv, UInt8.ofBitVec (Wire.byte csum).bv] := by
      have hlt : csum < 65536 := by unfold csum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum raw); omega
      unfold natBytes; rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.map_cons, List.map_nil]
      congr 1
      · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt8.ofNat _).toNat = (UInt8.ofBitVec _).toNat
        simp only [Nat.reduceSub, Nat.pow_one, UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, UScalar.bv_toNat, Wire.byte_val]
        omega
      · congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt8.ofNat _).toNat = (UInt8.ofBitVec _).toNat
        simp only [Nat.reduceSub, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, UScalar.bv_toNat, Wire.byte_val]
        omega
    rw [show Wire.internetChecksum raw = csum from rfl, hnat2]
    simp [overwrite, m, raw, wire]
  have hcv : ChecksumVerifies (wire m) :=
    IcmpWrite.checksum_verifies_of_withChecksum (wire m) 2 rfl (by omega) hwith.symm
  have hmean_er : icmp4Meaning (wire m) = some (.echoReply 0 id sq pay) := by
    unfold icmp4Meaning icmpType icmpCode; dsimp only; rw [hb0, hb1]
    rw [show icmp4MinLength 0 = 8 by decide]
    simp only [show ¬ (wire m).length < 8 by omega, ↓reduceIte, hbe4, hbe6, hdrop8, Option.some.injEq]
    have hid_bv : BitVec.ofNat 16 id.toNat = id := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt id.isLt])
    have hsq_bv : BitVec.ofNat 16 sq.toNat = sq := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sq.isLt])
    rw [hid_bv, hsq_bv]; rfl
  have hunused : ∀ k ∈ icmp4UnusedOctets (icmpType (wire m)) (icmpCode (wire m)), byteAt (wire m) k = 0 := by
    intro k hk
    have : icmp4UnusedOctets (icmpType (wire m)) (icmpCode (wire m)) = [] := by
      unfold icmp4UnusedOctets icmpType icmpCode; rw [hb0, hb1]; rfl
    rw [this] at hk; cases hk
  refine Icmp4EncodesFields.spec { no_error := ?_, meaning := hmean_er, checksummed := hwith.symm,
                                   unused_zero := hunused, quote_ok := trivial, code_known := trivial }
  · intro e he
    cases e with
    | truncated =>
      unfold Icmp4HasError icmpType at he; rw [hb0, hlen] at he
      rw [show icmp4MinLength 0 = 8 by decide] at he
      omega
    | badChecksum => exact he.2 hcv
    | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [hb0] at he; simp at he
    | undefinedCode => unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes at he; rw [hb0, hb1] at he; simp at he
    | shortQuote => unfold Icmp4HasError icmpType at he; rw [hb0] at he; simp at he

/-- The ICMPv4 Echo Reply datagram `out`, encoded as `b`, from `from_` to `to_` with hop limit
`ttl`, answering identifier `id` and sequence `sq` with the data `pay`. -/
structure EchoReply4Out (from_ to_ : U32) (ttl : U8) (id sq : BitVec 16) (pay : Bytes)
    (out : Ipv4Datagram) (b : Bytes) : Prop where
  encodes : Ipv4Encodes out b
  whole : Ipv4Whole out
  header_ihl : out.header.ihl.toNat = 5
  header_total_length : out.header.totalLength.toNat = 28 + pay.length
  header_tos : out.header.tos.toNat = 0
  header_ttl : out.header.ttl.toNat = ttl.val
  header_protocol : out.header.protocol.toNat = 1
  header_src : out.header.src = from_.bv
  header_dst : out.header.dst = to_.bv
  icmp : Icmp4Encodes (.echoReply 0 id sq pay) out.payload

/-- Pure witness `Ipv4Datagram` for a direct ICMPv4 Echo Reply (used when
`hop4For = none`, so `Answer4` takes its `owe = [] ∧ ¬ ∃ hop, FirstHop` branch). -/
theorem direct_echo_reply_witness (from_ to_ : U32) (ttl : U8)
    (id sq : BitVec 16) (pay : Bytes) (htot : 28 + pay.length ≤ 65535) :
    ∃ out b, EchoReply4Out from_ to_ ttl id sq pay out b := by
  obtain ⟨m, hmlen, hmenc⟩ := echo_reply_payload_exists id sq pay
  let tot : Nat := 28 + pay.length
  let s : List U8 := (core.num.U32.to_be_bytes from_).val
  let dd : List U8 := (core.num.U32.to_be_bytes to_).val
  let H := Ipv4Encode.hdrList 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 0#u8 0#u8 s dd []
  let csum : Nat := Wire.internetChecksum H
  have hcsum_lt : csum < 65536 := by unfold csum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum H); omega
  obtain ⟨d, hdf⟩ :=
    Ipv4Encode.encodes_of_fields 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 (Wire.byte (csum / 256)) (Wire.byte csum) s dd []
      (wire m) true false 0 (by simp [s]) (by simp [dd]) (by simp) (by simp) (by decide)
      (by simp only [Wire.byte_val, wire_length, hmlen, List.length_nil, Nat.add_zero]; dsimp only [tot]; omega)
      (by decide) (by omega) (fun h => by cases h)
      (by simp only [Wire.byte_val]; change (csum / 256) % 256 * 256 + csum % 256 = csum; omega)
      (by simp [frameIpv4Options]) (by intro k hk; simp [frameIpv4Options] at hk)
      (by simp [frameIpv4Options, Ipv4Options.walkOk])
  have henc := hdf.encodes; have htos := hdf.tos_eq; have hmf := hdf.mf_eq
  have hfo := hdf.offset_eq; have httl := hdf.ttl_eq; have hpr := hdf.protocol_eq
  have hsrc := hdf.src_eq; have hdst := hdf.dst_eq; have hpay := hdf.payload_eq
  have hbe_s : beNat (wire s) 0 4 = from_.val := by
    simp only [s, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt from_)
  have hbe_d : beNat (wire dd) 0 4 = to_.val := by
    simp only [dd, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt to_)
  have hmf_f := Ipv4Write.meaning_fields (Ipv4Encodes.fields henc).meaning
  let bout := wire (Ipv4Encode.hdrList 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 (Wire.byte (csum / 256)) (Wire.byte csum) s dd []) ++ wire m
  have hihl5 : d.header.ihl.toNat = 5 := by
    rw [hmf_f.1, BitVec.toNat_ofNat]
    have : v4Ihl bout = 5 := by unfold v4Ihl bout; simp [Ipv4Encode.hdrList, byteAt, wire]; decide
    change v4Ihl bout % 2 ^ 4 = 5
    rw [this]
  have htl_eq : d.header.totalLength.toNat = 28 + pay.length := by
    rw [hmf_f.2.1, BitVec.toNat_ofNat]
    change v4TotalLength bout % 2 ^ 16 = 28 + pay.length
    have h1 : v4TotalLength bout = bout.length := henc.2.1.symm
    have hblen : bout.length = 28 + pay.length := by
      simp only [bout, List.length_append, wire_length, Ipv4Encode.hdrList, List.length_cons, List.length_nil,
        show s.length = 4 by simp [s], show dd.length = 4 by simp [dd], hmlen]
      omega
    rw [h1, hblen]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨d, bout, {
    encodes := henc,
    whole := ⟨hfo, hmf⟩,
    header_ihl := hihl5,
    header_total_length := htl_eq,
    header_tos := htos,
    header_ttl := httl,
    header_protocol := hpr,
    header_src := BitVec.eq_of_toNat_eq (by rw [hsrc]; change beNat (wire s) 0 4 = from_.val; exact hbe_s),
    header_dst := BitVec.eq_of_toNat_eq (by rw [hdst]; change beNat (wire dd) 0 4 = to_.val; exact hbe_d),
    icmp := by rw [hpay]; exact hmenc }⟩

/-- The ICMPv4 Echo Reply datagram `out`, encoded as `b`, from `from_` to `dst` through the
source route `hops` (option `opt_kind`), with hop limit `ttl`, answering `id` and `sq` with `pay`. -/
structure RouteEchoReply4Out (from_ : U32) (opt_kind : U8) (dst : U32) (hops : List U32)
    (ttl : U8) (id sq : BitVec 16) (pay : Bytes) (out : Ipv4Datagram) (b : Bytes) : Prop where
  encodes : Ipv4Encodes out b
  whole : Ipv4Whole out
  header_ihl : out.header.ihl.toNat = (20 + (4 + hops.length * 4)) / 4
  header_total_length : out.header.totalLength.toNat = 20 + (4 + hops.length * 4) + 8 + pay.length
  header_tos : out.header.tos.toNat = 0
  header_ttl : out.header.ttl.toNat = ttl.val
  header_protocol : out.header.protocol.toNat = 1
  header_src : out.header.src = from_.bv
  header_dst : out.header.dst = dst.bv
  icmp : Icmp4Encodes (.echoReply 0 id sq pay) out.payload
  route_option : (if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 (hops.map UScalar.bv)
       else Ipv4Option.strictSourceRoute 4 (hops.map UScalar.bv)) ∈ out.header.options

/-- Pure witness `Ipv4Datagram` for a source-routed ICMPv4 Echo Reply (used when
`hop4For = none`). -/
theorem route_echo_reply_witness (from_ : U32) (opt_kind : U8)
    (hk_sr : opt_kind = 131#u8 ∨ opt_kind = 137#u8) (dst : U32) (hops : List U32)
    (hpos : 1 ≤ hops.length) (hle9 : hops.length ≤ 9) (ttl : U8)
    (id sq : BitVec 16) (pay : Bytes) (htot : 20 + (4 + hops.length * 4) + 8 + pay.length ≤ 65535) :
    ∃ out b, RouteEchoReply4Out from_ opt_kind dst hops ttl id sq pay out b := by
  obtain ⟨m, hmlen, hmenc⟩ := echo_reply_payload_exists id sq pay
  let O : List U8 := [opt_kind, UScalar.ofNat (3 + hops.length * 4) (by scalar_tac), 4#u8] ++ routeHopsBytes hops ++ [0#u8]
  have hOlen : O.length = 4 + hops.length * 4 := by simp [O, routeHopsBytes_len]; omega
  let tot : Nat := 20 + O.length + (8 + pay.length)
  let s : List U8 := (core.num.U32.to_be_bytes from_).val
  let dd : List U8 := (core.num.U32.to_be_bytes dst).val
  let z0 : U8 := UScalar.ofNat (64 + (20 + O.length) / 4) (by scalar_tac)
  let H := Ipv4Encode.hdrList z0 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 0#u8 0#u8 s dd O
  let csum : Nat := Wire.internetChecksum H
  have hcsum_lt : csum < 65536 := by unfold csum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum H); omega
  obtain ⟨d, hroute_enc⟩ :=
    routeOpts_frame_and_encodes opt_kind hk_sr hops hpos hle9 z0 (Wire.byte (tot / 256)) (Wire.byte tot)
      ttl (Wire.byte (csum / 256)) (Wire.byte csum) s dd m (by simp [s]) (by simp [dd]) O rfl
      (by simp [z0]) (by simp only [Wire.byte_val, hmlen]; dsimp only [tot]; omega)
      (by simp only [Wire.byte_val]; change (csum / 256) % 256 * 256 + csum % 256 = csum; omega)
  have henc := hroute_enc.encodes
  have hihl := hroute_enc.header_ihl
  have htl := hroute_enc.header_total_length
  have htos := hroute_enc.header_tos
  have hmf := hroute_enc.header_mf
  have hfo := hroute_enc.header_fragment_offset
  have httl := hroute_enc.header_ttl
  have hpr := hroute_enc.header_protocol
  have hsrc := hroute_enc.header_src
  have hdst := hroute_enc.header_dst
  have hpay := hroute_enc.payload
  have hopt_mem := hroute_enc.route_option
  have hbe_s : beNat (wire s) 0 4 = from_.val := by
    simp only [s, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt from_)
  have hbe_d : beNat (wire dd) 0 4 = dst.val := by
    simp only [dd, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt dst)
  exact ⟨d, _, {
    encodes := henc,
    whole := ⟨hfo, hmf⟩,
    header_ihl := by rw [hihl, hOlen],
    header_total_length := by rw [htl, hOlen, hmlen]; omega,
    header_tos := htos,
    header_ttl := httl,
    header_protocol := hpr,
    header_src := BitVec.eq_of_toNat_eq (by rw [hsrc, hbe_s]; rfl),
    header_dst := BitVec.eq_of_toNat_eq (by rw [hdst, hbe_d]; rfl),
    icmp := by rw [hpay]; exact hmenc,
    route_option := hopt_mem }⟩

end IpLayerV4
