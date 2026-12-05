import IcmpWrite
import IpLayer.Lemmas.V6.Base.ForUs6Loop
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.SpecFields.Ipv6Codec

/-! # Building an ICMPv6 message into an IPv6 frame

This file: `v6_icmp_write_ok_clean`, `trafficClass6_of_v6TrafficClass_zero`, `setSlice3_drop48`,
`Icmp6Built`, `v6_build_icmp6_witness`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

private theorem le_usize_max_1280 : (1280 : Nat) ≤ Usize.max := by
  have h : (1280#usize : Usize).val ≤ Usize.max := by scalar_tac
  exact h

theorem v6_icmp_write_ok_clean (msg : fictionet_proto_ip.icmp.Message) (s9 : Slice U8) (h8 : 8 ≤ s9.length)
    (hmsg : (∃ e, msg = .V6EchoReply e) ∨ (∃ code : U8, code.val ≤ 6 ∧ msg = .V6DestinationUnreachable code) ∨
      (∃ code : U8, code.val ≤ 1 ∧ msg = .V6TimeExceeded code) ∨
      (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ msg = .V6ParameterProblem code ptr)) :
    ∃ s10, fictionet_proto_ip.icmp.write { checksum := 0#u16, message := msg } s9 = ok (.Ok 8#usize, s10) ∧
      s10.length = s9.length := by
  have hwt : ∀ (k c : U8), (8#usize : Usize).val = 4 + (IcmpWrite.fieldsOf msg).length →
      fictionet_proto_ip.icmp.kind_and_code msg = ok (.V6, k, c) →
      fictionet_proto_ip.icmp.check_sent_code .V6 k c = ok (.Ok ()) →
      fictionet_proto_ip.icmp.check_next_hop_mtu msg = ok (.Ok ()) →
      fictionet_proto_ip.icmp.sent_length msg = ok (.Ok 8#usize) →
      ∃ s10, fictionet_proto_ip.icmp.write { checksum := 0#u16, message := msg } s9 = ok (.Ok 8#usize, s10) ∧
        s10.length = s9.length := by
    intro k c hn hkc hsc hmtu hsl
    obtain ⟨⟨r, s10⟩, hw_tail, hpost⟩ := ok_of_spec (IcmpWrite.write_tail s9 k c 0#u16 msg 8#usize hn)
    have h8v : (8#usize : Usize).val = 8 := rfl
    have hok_r : r = .Ok 8#usize ∧ s10.length = s9.length := by
      cases r with
      | Err _ => exfalso; exact absurd hpost.2.1 (by omega)
      | Ok n => exact ⟨congrArg _ hpost.1, hpost.2.2.1⟩
    refine ⟨s10, ?_, hok_r.2⟩
    unfold fictionet_proto_ip.icmp.write
    rw [hkc, bind_ok]
    change (do
      let r ← fictionet_proto_ip.icmp.check_sent_code .V6 k c
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ =>
        let r1 ← fictionet_proto_ip.icmp.check_next_hop_mtu msg
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue _ =>
          let r2 ← fictionet_proto_ip.icmp.sent_length msg
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | .Continue val =>
            if s9.len < val then ok (core.result.Result.Err fictionet_proto_ip.icmp.Error.Length, s9)
            else do
              let out1 ← s9.update 0#usize k
              let out2 ← out1.update 1#usize c
              let out3 ← fictionet_proto_ip.icmp.put16 out2 2#usize 0#u16
              let out4 ← fictionet_proto_ip.icmp.put_fields msg out3
              ok (core.result.Result.Ok val, out4)
          | .Break residual => do
            let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
              (core.convert.FromSame fictionet_proto_ip.icmp.Error) residual
            ok (r3, s9)
        | .Break residual => do
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
            (core.convert.FromSame fictionet_proto_ip.icmp.Error) residual
          ok (r2, s9)
      | .Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
          (core.convert.FromSame fictionet_proto_ip.icmp.Error) residual
        ok (r1, s9)) = ok (.Ok 8#usize, s10)
    rw [hsc, bind_ok]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hmtu, bind_ok]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hsl, bind_ok]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hw_tail, hok_r.1]
  rcases hmsg with ⟨e, rfl⟩ | ⟨code, hc, rfl⟩ | ⟨code, hc, rfl⟩ | ⟨code, ptr, hc, rfl⟩
  · refine hwt 129#u8 0#u8 (by simp [IcmpWrite.fieldsOf, Wire.beBytes]) rfl ?_ rfl rfl
    unfold fictionet_proto_ip.icmp.check_sent_code
    exact v6_step_bind (show ok 0#u8 = ok 0#u8 from rfl) (v6_if_t (by scalar_tac))
  · refine hwt 1#u8 code (by simp [IcmpWrite.fieldsOf, Wire.beBytes]) rfl ?_ rfl rfl
    unfold fictionet_proto_ip.icmp.check_sent_code
    exact v6_step_bind (show ok 6#u8 = ok 6#u8 from rfl) (v6_if_t (by scalar_tac))
  · refine hwt 3#u8 code (by simp [IcmpWrite.fieldsOf, Wire.beBytes]) rfl ?_ rfl rfl
    unfold fictionet_proto_ip.icmp.check_sent_code
    exact v6_step_bind (show ok 1#u8 = ok 1#u8 from rfl) (v6_if_t (by scalar_tac))
  · refine hwt 4#u8 code (by simp [IcmpWrite.fieldsOf, Wire.beBytes]) rfl ?_ rfl rfl
    unfold fictionet_proto_ip.icmp.check_sent_code
    exact v6_step_bind (show ok 3#u8 = ok 3#u8 from rfl) (v6_if_t (by scalar_tac))

theorem trafficClass6_of_v6TrafficClass_zero (b : Bytes) (htc : v6TrafficClass b = 0) :
    trafficClass6 b = 0 := by
  unfold trafficClass6
  unfold v6TrafficClass be16 at htc
  have hbe : beNat b 0 2 = byteAt b 0 * 256 + byteAt b 1 := by simp [beNat, List.range_succ]
  rw [hbe] at htc
  have h0 : byteAt b 0 < 256 := by unfold byteAt; cases b[0]? with | none => simp | some x => simpa using x.toNat_lt
  have h1 : byteAt b 1 < 256 := by unfold byteAt; cases b[1]? with | none => simp | some x => simpa using x.toNat_lt
  omega

theorem setSlice3_drop48 (base d0 d1 d2 : List U8)
    (hlen : base.length = 48 + d0.length + d1.length + d2.length) :
    (((base.setSlice! 48 d0).setSlice! (48 + d0.length) d1).setSlice! (48 + d0.length + d1.length) d2).drop 48 =
      d0 ++ d1 ++ d2 := by
  let l1 := base.setSlice! 48 d0
  let l2 := l1.setSlice! (48 + d0.length) d1
  let l3 := l2.setSlice! (48 + d0.length + d1.length) d2
  have hl1 : l1.length = base.length := List.length_setSlice! base 48 d0
  have hl2 : l2.length = base.length := by simp [l2, hl1]
  have hl3 : l3.length = base.length := by simp [l3, hl2]
  apply List.ext_getElem
  · simp [l3, hl3, hlen]; omega
  · intro j hj1 hj2
    have hj_lt : j < d0.length + d1.length + d2.length := by simp [l3, hl3, hlen] at hj1; omega
    rw [List.getElem_drop]
    have hopt : l3[48 + j]? = (d0 ++ d1 ++ d2)[j]? := by
      by_cases c0 : j < d0.length
      · have h3 := List.setSlice!_getElem?_prefix l2 d2 (48 + d0.length + d1.length) (48 + j) (by omega)
        have h2 := List.setSlice!_getElem?_prefix l1 d1 (48 + d0.length) (48 + j) (by omega)
        have h1 := List.setSlice!_getElem?_middle base d0 48 (48 + j) ⟨by omega, by omega, by omega⟩
        change l3[48 + j]? = _
        rw [show l3[48 + j]? = l2[48 + j]? from h3, show l2[48 + j]? = l1[48 + j]? from h2,
          show l1[48 + j]? = d0[48 + j - 48]? from h1, Nat.add_sub_cancel_left,
          List.append_assoc, List.getElem?_append_left c0]
      · by_cases c1 : j < d0.length + d1.length
        · have h3 := List.setSlice!_getElem?_prefix l2 d2 (48 + d0.length + d1.length) (48 + j) (by omega)
          have h2 := List.setSlice!_getElem?_middle l1 d1 (48 + d0.length) (48 + j) ⟨by omega, by omega, by omega⟩
          change l3[48 + j]? = _
          rw [show l3[48 + j]? = l2[48 + j]? from h3, show l2[48 + j]? = d1[48 + j - (48 + d0.length)]? from h2,
            show 48 + j - (48 + d0.length) = j - d0.length by omega,
            List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
        · have h3 := List.setSlice!_getElem?_middle l2 d2 (48 + d0.length + d1.length) (48 + j) ⟨by omega, by omega, by omega⟩
          change l3[48 + j]? = _
          rw [show l3[48 + j]? = d2[48 + j - (48 + d0.length + d1.length)]? from h3,
            show 48 + j - (48 + d0.length + d1.length) = j - (d0.length + d1.length) by omega,
            List.getElem?_append_right (by simp; omega), List.length_append]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj2] at hopt
    exact Option.some.inj hopt

/-- An IPv6 packet `out` from `from_` to `to_` carrying the ICMPv6 message `x`
after a 40-octet header, whose packet is `pk`. -/
structure Icmp6Built (hop_limit : U8) (to_ from_ : U128) (x : Icmp6Message) (pay : List U8)
    (out : Bytes) (pk : Ipv6Packet) : Prop where
  length_eq : out.length = 48 + pay.length
  length_le : out.length ≤ 1280
  version : v6Version out = 6
  source : v6Src out = from_.val
  destination : v6Dst out = to_.val
  traffic_class : trafficClass6 out = 0
  encodes : (∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk out)
  pk_traffic_class : pk.header.trafficClass = 0
  pk_flow_label : pk.header.flowLabel = 0
  pk_hop_limit : pk.header.hopLimit.toNat = hop_limit.val
  pk_source : pk.header.src = from_.bv
  pk_destination : pk.header.dst = to_.bv
  pk_exts : pk.exts = []
  pk_tail : pk.tail = .upper nhIcmpv6 40
  icmp_encodes : Icmp6Encodes from_.bv to_.bv x pk.body

/-- Pure wire-packet witness builder: given `hop_limit`, `from_`, `to_`, valid `msg`, and payload `pay`
of length `≤ 1232`, constructs concrete bytes `out` encoding the ICMPv6 packet over IPv6. -/
theorem v6_build_icmp6_witness (hop_limit : U8) (to_ from_ : U128)
    (msg : fictionet_proto_ip.icmp.Message) (x : Icmp6Message) (pay : List U8)
    (hpay_le : pay.length ≤ 1232)
    (hmsg_ok : match msg with
      | .V6EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire pay)
      | .V6DestinationUnreachable code => code.val ≤ 6 ∧ x = .destinationUnreachable code.bv (wire pay)
      | .V6TimeExceeded code => code.val ≤ 1 ∧ x = .timeExceeded code.bv (wire pay)
      | .V6ParameterProblem code ptr => code.val ≤ 3 ∧ x = .parameterProblem code.bv ptr.bv (wire pay)
      | _ => False) :
    ∃ (out : Bytes) (pk : Ipv6Packet), Icmp6Built hop_limit to_ from_ x pay out pk := by
  have h8_le : 8 + pay.length ≤ Usize.max := Nat.le_trans (by omega) le_usize_max_1280
  have h48_le : 48 + pay.length ≤ Usize.max := Nat.le_trans (by omega) le_usize_max_1280
  let s9 : Slice U8 := Slice.from (List.replicate 8 0#u8 ++ pay) (by simp only [List.length_append, List.length_replicate]; exact h8_le)
  have hs9_len : s9.length = 8 + pay.length := by simp [s9, Slice.length]; omega
  have hs9_drop8 : s9.val.drop 8 = pay := by simp [s9, Slice.from_val]
  have hmsg_valid : (∃ e, msg = .V6EchoReply e) ∨ (∃ code : U8, code.val ≤ 6 ∧ msg = .V6DestinationUnreachable code) ∨
      (∃ code : U8, code.val ≤ 1 ∧ msg = .V6TimeExceeded code) ∨
      (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ msg = .V6ParameterProblem code ptr) := by
    cases msg with
    | V6EchoReply e => exact Or.inl ⟨e, rfl⟩
    | V6DestinationUnreachable code => exact Or.inr (Or.inl ⟨code, hmsg_ok.1, rfl⟩)
    | V6TimeExceeded code => exact Or.inr (Or.inr (Or.inl ⟨code, hmsg_ok.1, rfl⟩))
    | V6ParameterProblem code ptr => exact Or.inr (Or.inr (Or.inr ⟨code, ptr, hmsg_ok.1, rfl⟩))
    | _ => simp at hmsg_ok
  obtain ⟨s10, hs10_ok, hs10_len⟩ := v6_icmp_write_ok_clean msg s9 (by omega) hmsg_valid
  have hws := IcmpWrite.icmp6_write_seal from_ to_ { checksum := 0#u16, message := msg } s9
  rw [hs10_ok, bind_ok] at hws
  obtain ⟨⟨ok_s, s12⟩, hseal_ok, _⟩ := ok_of_spec (IcmpChecksum.icmp6_seal from_ to_ s10)
  change (do let (ok_s, o) ← fictionet_proto_ip.icmp.seal6 from_ to_ s10; ok (core.result.Result.Ok (8#usize, ok_s), o)) ⦃ _ ⦄ at hws
  rw [hseal_ok, bind_ok] at hws
  change ok (core.result.Result.Ok (8#usize, ok_s), s12) ⦃ _ ⦄ at hws
  rw [WP.spec_ok] at hws
  obtain ⟨_, hs12_len, _, henc_i⟩ := hws
  have hs12_l : s12.val.length = 8 + pay.length := by simpa [Slice.length, hs9_len] using hs12_len
  let out5 : Slice U8 := Slice.from (List.replicate 40 0#u8 ++ s12.val)
    (by simp only [List.length_append, List.length_replicate, hs12_l]; omega)
  have hout5_len : out5.length = 48 + pay.length := by simp [out5, Slice.length, hs12_l]; omega
  have hout5_drop40 : out5.val.drop 40 = s12.val := by simp [out5, Slice.from_val]
  let outg : fictionet_proto_ip.ipv6.Outgoing :=
    { traffic_class := 0#u8, flow_label := 0#u32, next_header := v6.ICMP6,
      hop_limit := hop_limit, source := from_, destination := to_ }
  obtain ⟨⟨b6, out6⟩, hw6_ok, hb6_t, hout6_len, _⟩ :=
    ok_of_spec (Ipv6Write.ipv6_write_ok out5 outg (by omega) (by omega) (by change (0#u32 : U32).val < 2 ^ 20; decide))
  dsimp only at hb6_t hout6_len; subst hb6_t
  have hhdr_gen : ∀ cfg6 : Ipv6Config,
      v6Version (wire out6.val) = 6 ∧ v6TrafficClass (wire out6.val) = 0 ∧
      v6Src (wire out6.val) = from_.val ∧ v6Dst (wire out6.val) = to_.val ∧
      (∃ pk, Ipv6Encodes cfg6 pk (wire out6.val) ∧
        pk.header.trafficClass = 0 ∧ pk.header.flowLabel = 0 ∧
        pk.header.hopLimit.toNat = hop_limit.val ∧
        pk.header.src = from_.bv ∧ pk.header.dst = to_.bv ∧
        pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
        pk.body = wire s12.val) := by
    intro cfg6
    have hspec6 := Ipv6Write.ipv6_header_write cfg6 out5 outg
    rw [hw6_ok, WP.spec_ok] at hspec6
    dsimp only at hspec6
    have hw6 := IpLayerWire.Ipv6HeaderWritten.of hspec6
    have hv := hw6.version_6; have htc := hw6.traffic_class_eq
    have hsrc_w := hw6.src_eq; have hdst_w := hw6.dst_eq; have henc_fn := hw6.encoded
    have hicmp58 : outg.next_header.val = nhIcmpv6 := by unfold outg v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6 nhIcmpv6; rfl
    obtain ⟨pk, hpk⟩ :=
      henc_fn (Or.inl hicmp58) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
        (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
        (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
    have henc_pk := hpk.encodes; have hptc := hpk.traffic_class_eq; have hpfl := hpk.flow_label_eq
    have hphl := hpk.hop_limit_eq; have hpsrc := hpk.src_eq; have hpdst := hpk.dst_eq
    have hpexts := hpk.exts_eq; have hptail := hpk.tail_eq; have hpbody := hpk.body_eq
    refine ⟨hv, htc, hsrc_w, hdst_w, pk, henc_pk,
      BitVec.eq_of_toNat_eq hptc, BitVec.eq_of_toNat_eq hpfl, hphl,
      BitVec.eq_of_toNat_eq (by rw [hpsrc]; rfl), BitVec.eq_of_toNat_eq (by rw [hpdst]; rfl),
      hpexts, by rw [hicmp58] at hptail; exact hptail,
      by rw [hpbody]; change (wire out5.val).drop 40 = wire s12.val; rw [← wire_drop, hout5_drop40]⟩
  obtain ⟨hv6_f, htc_f, hsrc_f, hdst_f, pk, henc_c, h1, h2, h3, h4, h5, h6, h7, hbody⟩ := hhdr_gen Ipv6Walk.C
  have hnh58_f : v6NextHeader (wire out6.val) = nhIcmpv6 := by
    have hspec6 := Ipv6Write.ipv6_header_write Ipv6Walk.C out5 outg
    rw [hw6_ok, WP.spec_ok] at hspec6
    dsimp only at hspec6
    simpa [wire, outg, v6.ICMP6, fictionet_proto_ip.ipv6.ICMPV6, nhIcmpv6] using (IpLayerWire.Ipv6HeaderWritten.of hspec6).next_header_eq
  have henc_all_cfg : ∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk (wire out6.val) := by
    intro cfg6
    obtain ⟨_, _, _, _, pk', henc', _⟩ := hhdr_gen cfg6
    have hwalk_eq : ipv6Walk cfg6 (wire out6.val) = ipv6Walk Ipv6Walk.C (wire out6.val) := by
      unfold ipv6Walk
      have hnot0 : v6NextHeader (wire out6.val) ≠ nhHopByHop := by rw [hnh58_f]; decide
      simp only [hnot0, false_and, and_false, ↓reduceIte]
      conv_lhs => rw [walkChain.eq_def]
      conv_rhs => rw [walkChain.eq_def]
      simp [hnh58_f, nhIcmpv6, nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth]
    have hm1 := henc_c.2.2.1
    have hm2 := henc'.2.2.1
    unfold ipv6Meaning at hm1 hm2
    rw [hwalk_eq] at hm2
    have hmeq : ipv6Meaning cfg6 (wire out6.val) = ipv6Meaning Ipv6Walk.C (wire out6.val) := by
      unfold ipv6Meaning; rw [hwalk_eq]
    have hpk_eq : pk' = pk := Option.some.inj (henc'.2.2.1.symm.trans (hmeq.trans henc_c.2.2.1))
    subst hpk_eq; exact henc'
  have hx_enc : Icmp6Encodes from_.bv to_.bv x (wire s12.val) := by
    have hd8 : (List.map (fun y : U8 => UInt8.ofBitVec y.bv) s9.val).drop 8 = wire pay := by
      rw [← List.map_drop, hs9_drop8]; rfl
    have hbv8 : ∀ u : U8, BitVec.ofNat 8 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u8_lt u)])
    have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u16_lt u)])
    have hbv32 : ∀ u : U32, BitVec.ofNat 32 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u32_lt u)])
    cases msg with
    | V6EchoReply e => simp only at hmsg_ok; subst hmsg_ok; simpa [wire, hd8, hbv16] using henc_i
    | V6DestinationUnreachable code => obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe; simpa [wire, hd8, hbv8] using henc_i
    | V6TimeExceeded code => obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe; simpa [wire, hd8, hbv8] using henc_i
    | V6ParameterProblem code ptr => obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe; simpa [wire, hd8, hbv8, hbv32] using henc_i
    | _ => simp at hmsg_ok
  refine ⟨wire out6.val, pk,
    { length_eq := by rw [wire_length]; exact hout6_len.trans hout5_len
      length_le := by rw [wire_length]; show out6.length ≤ 1280; omega
      version := hv6_f
      source := hsrc_f
      destination := hdst_f
      traffic_class := trafficClass6_of_v6TrafficClass_zero _ htc_f
      encodes := henc_all_cfg
      pk_traffic_class := h1
      pk_flow_label := h2
      pk_hop_limit := h3
      pk_source := h4
      pk_destination := h5
      pk_exts := h6
      pk_tail := h7
      icmp_encodes := by rw [hbody]; exact hx_enc }⟩

end IpLayerV6
