import RouterAcceptance.Flows
import RouterProofs.Contained.Flows.Write

/-! # Completeness of `flows.may_say` against `RouterAccept.CanRewrite`

Proves that every error returned by `flows.may_say` is `Refusal.Drop`, and that
on any `Whole` packet satisfying `CanRewrite p (some flow)`, `flows.may_say`
returns `ok (.Ok ())`. Together these discharge rule flow-change failures
through `Step.cantReceive` and `Step.cantRoute`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Flows

/-! ## Protocol number round-trip helpers -/

private theorem u8_from_ipProtocol_val (pr : fictionet_net.address.IpProtocol) :
    ∃ v : U8, fictionet_net.U8.Insts.CoreConvertFromIpProtocol.from pr = ok v ∧
      v.val = protocolNumber pr := by
  unfold fictionet_net.U8.Insts.CoreConvertFromIpProtocol.from protocolNumber
  cases pr <;> exact ⟨_, rfl, rfl⟩

private theorem ipProtocol_from_u8_roundtrip (x : U8) :
    ∃ ip : fictionet_net.address.IpProtocol,
      core.convert.IntoFrom.into fictionet_net.address.IpProtocol.Insts.CoreConvertFromU8 x = ok ip ∧
      fictionet_net.U8.Insts.CoreConvertFromIpProtocol.from ip = ok x := by
  unfold core.convert.IntoFrom.into fictionet_net.address.IpProtocol.Insts.CoreConvertFromU8
    fictionet_net.address.IpProtocol.Insts.CoreConvertFromU8.from
    fictionet_net.U8.Insts.CoreConvertFromIpProtocol.from
  dsimp only
  split <;> exact ⟨_, rfl, rfl⟩

/-! ## Every `Err` from `flows.may_say` is `Refusal.Drop` -/

private theorem protocol_err_is_drop {p : Slice U8} {e : rules.Refusal}
    (h : flows.protocol p = ok (.Err e)) : e = .Drop := by
  unfold flows.protocol at h
  obtain ⟨u, hu, _⟩ := RouterProofs.Flows.upper_ok headerLenSpec p
  rw [hu, bind_ok] at h
  cases u with
  | Here pr _ | Elsewhere pr =>
    obtain ⟨ip, hip, _⟩ := ipProtocol_from_u8_roundtrip pr
    dsimp only at h; rw [hip, bind_ok] at h; cases Library.ok_inj h
  | Hidden => exact core.result.Result.Err.inj (Library.ok_inj h) |>.symm

private theorem ports_of_err_is_drop {p : Slice U8} {u : flows.Upper} {e : rules.Refusal}
    (hup : RouterProofs.Flows.UpperValid p u) (h : flows.ports_of p u = ok (.Err e)) :
    e = .Drop := by
  unfold flows.ports_of at h
  cases u with
  | Hidden => exact (core.result.Result.Err.inj (Library.ok_inj h)).symm
  | Elsewhere pr =>
    have h0 : 0 < p.length := by rcases hup with ⟨h20, _⟩ | ⟨h40, _⟩ <;> omega
    simp only [lift, bind_ok] at h
    split at h
    · split at h
      · exact (core.result.Result.Err.inj (Library.ok_inj h)).symm
      · cases Library.ok_inj h
    · obtain ⟨bi, hbi, _⟩ := Library.ok_of_spec (RouterProofs.Flows.is_icmp_spec p pr h0)
      rw [hbi, bind_ok] at h
      cases bi with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases Library.ok_inj h
      | true =>
        simp only [↓reduceIte] at h
        split at h
        · exact (core.result.Result.Err.inj (Library.ok_inj h)).symm
        · obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
          split at h1
          · split at h1
            · obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; cases Library.ok_inj h2
            · obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; cases Library.ok_inj h2
            · cases Library.ok_inj h1
          · split at h1
            · obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; cases Library.ok_inj h2
            · obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; cases Library.ok_inj h2
            · cases Library.ok_inj h1
          · cases Library.ok_inj h1
  | Here pr at_ =>
    have h0 : 0 < p.length := by rcases hup with ⟨h20, _⟩ | ⟨h40, _⟩ <;> omega
    simp only [lift, bind_ok] at h
    split at h
    · split at h
      · exact (core.result.Result.Err.inj (Library.ok_inj h)).symm
      · cases Library.ok_inj h
    · obtain ⟨bi, hbi, _⟩ := Library.ok_of_spec (RouterProofs.Flows.is_icmp_spec p pr h0)
      rw [hbi, bind_ok] at h
      cases bi with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases Library.ok_inj h
      | true =>
        simp only [↓reduceIte] at h
        split at h
        · exact (core.result.Result.Err.inj (Library.ok_inj h)).symm
        · obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
          split at h1
          · split at h1
            · obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; cases Library.ok_inj h2
            · obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; cases Library.ok_inj h2
            · cases Library.ok_inj h1
          · split at h1
            · obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; cases Library.ok_inj h2
            · obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; cases Library.ok_inj h2
            · cases Library.ok_inj h1
          · cases Library.ok_inj h1

private theorem direct_err_is_drop {p : Slice U8} {u : flows.Upper} {e : rules.Refusal}
    (hup : RouterProofs.Flows.UpperValid p u) (h : flows.direct p u = ok (.Err e)) :
    e = .Drop := by
  unfold flows.direct at h
  obtain ⟨rp, hrp, _⟩ := Library.ok_of_spec (RouterProofs.Flows.ports_of_spec p u hup)
  rw [hrp, bind_ok] at h
  cases rp with
  | Err e1 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok] at h
    obtain ⟨v, hv, h2⟩ := Library.bind_ok_inv h
    obtain rfl := Library.ok_inj hv
    have he : e1 = e := core.result.Result.Err.inj (Library.ok_inj h2)
    exact he ▸ ports_of_err_is_drop hup hrp
  | Ok opt =>
    dsimp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    rw [bind_ok] at h
    cases opt with
    | none => dsimp only at h; cases Library.ok_inj h
    | some ports =>
      dsimp only at h
      obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv h
      simp only [uncurry_apply_pair] at h1
      obtain ⟨⟨_, _⟩, _, h2⟩ := Library.bind_ok_inv h1
      simp only [uncurry_apply_pair] at h2
      obtain ⟨rpr, hrpr, h3⟩ := Library.bind_ok_inv h2
      cases rpr with
      | Err e1 =>
        dsimp only [core.result.Result.Insts.CoreOpsTry.branch] at h3
        rw [bind_ok] at h3; dsimp only at h3
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at h3
        obtain ⟨v, hv, h4⟩ := Library.bind_ok_inv h3
        obtain rfl := Library.ok_inj hv
        have he : e1 = e := core.result.Result.Err.inj (Library.ok_inj h4)
        exact he ▸ protocol_err_is_drop hrpr
      | Ok _ =>
        dsimp only [core.result.Result.Insts.CoreOpsTry.branch] at h3
        rw [bind_ok] at h3; dsimp only at h3
        obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
        obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
        cases Library.ok_inj h5

theorem may_say_err_is_drop (p : Slice U8) (flow : flows.Flow) (e : rules.Refusal)
    (h : flows.may_say p flow = ok (.Err e)) : e = .Drop := by
  unfold flows.may_say at h
  obtain ⟨⟨at0, u0⟩, hspk, hsp⟩ := RouterProofs.Flows.speaker_ok headerLenSpec p
  simp only [hspk, bind_ok, uncurry_apply_pair] at h
  obtain ⟨said, hsaid_ok, h1⟩ := Library.bind_ok_inv h
  have hsaid : said.val = p.val.drop at0.val := by
    have hsp' : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) p { start := at0 } ⦃ s => s.val = p.val.drop at0.val ⦄ := by
      have hle := hsp.at_le; step as ⟨s, hs, _⟩; exact hs
    obtain ⟨s', hs', hv'⟩ := Library.ok_of_spec hsp'
    rw [Library.ok_inj (hsaid_ok.symm.trans hs')]; exact hv'
  have hup := hsp.said_valid said hsaid
  obtain ⟨rp, hrp, _⟩ := Library.ok_of_spec (RouterProofs.Flows.ports_of_spec said u0 hup)
  rw [hrp, bind_ok] at h1
  cases rp with
  | Err e1 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok] at h1
    obtain ⟨v, hv, h2⟩ := Library.bind_ok_inv h1
    obtain rfl := Library.ok_inj hv
    have he : e1 = e := core.result.Result.Err.inj (Library.ok_inj h2)
    exact he ▸ ports_of_err_is_drop hup hrp
  | Ok opt_p =>
    dsimp only [core.result.Result.Insts.CoreOpsTry.branch] at h1
    rw [bind_ok] at h1; dsimp only at h1
    obtain ⟨rd, hrd, _⟩ := Library.ok_of_spec (RouterProofs.Flows.direct_spec headerLenSpec said u0 hup)
    rw [hrd, bind_ok] at h1
    cases rd with
    | Err e1 =>
      dsimp only [core.result.Result.Insts.CoreOpsTry.branch] at h1
      rw [bind_ok] at h1; dsimp only at h1
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at h1
      obtain ⟨v, hv, h2⟩ := Library.bind_ok_inv h1
      obtain rfl := Library.ok_inj hv
      have he : e1 = e := core.result.Result.Err.inj (Library.ok_inj h2)
      exact he ▸ direct_err_is_drop hup hrd
    | Ok opt_d =>
      dsimp only [core.result.Result.Insts.CoreOpsTry.branch] at h1
      rw [bind_ok] at h1; dsimp only at h1
      cases opt_p with
      | none => dsimp only at h1; exact (core.result.Result.Err.inj (Library.ok_inj h1)).symm
      | some ports =>
        cases opt_d with
        | none => dsimp only at h1; exact (core.result.Result.Err.inj (Library.ok_inj h1)).symm
        | some old =>
          dsimp only at h1
          obtain ⟨new, hnew, _⟩ := RouterProofs.Flows.as_said_ok at0 flow
          rw [hnew, bind_ok] at h1
          obtain ⟨_, hi, _⟩ := u8_from_ipProtocol_val old.protocol
          obtain ⟨_, hi1, _⟩ := u8_from_ipProtocol_val new.protocol
          cases ports <;>
          · dsimp only at h1
            simp only [bind_ok, uncurry_apply_pair, hi, hi1, kinds_same_family_octets] at h1
            split at h1
            · exact (core.result.Result.Err.inj (Library.ok_inj h1)).symm
            · cases Library.ok_inj h1

/-! ## Forward completeness: `CanRewrite` implies `flows.may_say = ok (.Ok ())` -/

private theorem wire_eq_map_ofNat' (l : Wire.Bytes) :
    l.map (fun (x : U8) => UInt8.ofBitVec x.bv) = l.map (fun b => UInt8.ofNat b.val) := by
  apply List.map_congr_left
  intro x _
  conv_lhs => rw [← Wire.byte_val_self x]
  rfl

private theorem framed_of_whole {p : Octets} (hw : Whole p) :
    if IsV4 p then 20 ≤ headerLength p ∧ headerLength p ≤ p.length
    else byte p 0 / 16 = 6 ∧ 40 ≤ p.length := by
  by_cases hv4 : IsV4 p
  · rw [ite_eq_left hv4]; simp only [Whole, hv4, ↓reduceIte] at hw; exact ⟨hw.1, hw.2.1⟩
  · rw [ite_eq_right hv4]; simp only [Whole, hv4, ↓reduceIte] at hw; exact ⟨hw.1, hw.2.1⟩

private theorem upper_here_of_spec (p : Slice U8) {pr start : Nat}
    (hfr : if IsV4 p.val then 20 ≤ headerLength p.val ∧ headerLength p.val ≤ p.length
           else byte p.val 0 / 16 = 6 ∧ 40 ≤ p.length)
    (hup : RouterAccept.upper p.val = some (pr, start)) :
    ∃ (prU : U8) (startU : Usize),
      prU.val = pr ∧ startU.val = start ∧ flows.upper p = ok (.Here prU startU) := by
  have hp_vl : p.val.length = p.length := rfl
  unfold flows.upper
  obtain ⟨b, hb_ok, hb⟩ := Library.ok_of_spec (IcmpEncoder.valid_v4_quote_spec p)
  rw [hb_ok, bind_ok]
  by_cases hv4 : IsV4 p.val
  · rw [ite_eq_left hv4] at hfr
    obtain ⟨h20hl, hhl_le⟩ := hfr
    have h20 : 20 ≤ p.length := by omega
    have hb0 := IcmpHeaderRfc.idx_val p 0 (by omega)
    have hver4 : p.val[0]!.val / 16 = 4 := by
      rw [← byte_eq_getElem! p.val 0 (by omega)]; exact hv4
    have hihl : (p.val[0]!.val % 16) * 4 = headerLength p.val := by
      unfold headerLength; rw [ite_eq_left hv4, byte_eq_getElem! p.val 0 (by omega)]
    have hbt : b = true := hb.mpr ⟨by simp only [List.length_map]; exact h20,
      by unfold FictionetSpec.Ip.v4Version; rw [← hb0]; exact hver4,
      by unfold FictionetSpec.Ip.v4Ihl; rw [← hb0]; omega,
      by simp only [List.length_map]; unfold FictionetSpec.Ip.v4HeaderLen FictionetSpec.Ip.v4Ihl; rw [← hb0]; omega⟩
    rw [hbt]; simp only [↓reduceIte]
    unfold RouterAccept.upper at hup; rw [ite_eq_left hv4] at hup
    by_cases hfrag : pair p.val 6 % 0x2000 = 0
    · rw [ite_eq_left hfrag] at hup
      have heq := Prod.mk.inj (Option.some.inj hup)
      obtain ⟨pr0, hpr0, hpr0e⟩ := Library.ok_of_spec (Slice.index_usize_spec p 9#usize (by scalar_tac))
      obtain ⟨b6, hb6, hb6e⟩ := Library.ok_of_spec (Slice.index_usize_spec p 6#usize (by scalar_tac))
      obtain ⟨b7, hb7, hb7e⟩ := Library.ok_of_spec (Slice.index_usize_spec p 7#usize (by scalar_tac))
      rw [hpr0, bind_ok, hb6, bind_ok, hb7, bind_ok]; simp only [lift, bind_ok]
      set i2 := core.num.U16.from_be_bytes (Array.make 2#usize [b6, b7])
      set i3 := i2 &&& 8191#u16
      have hi3v : i3.val = pair p.val 6 % 0x2000 := by
        rw [show i3 = i2 &&& 8191#u16 from rfl, UScalar.val_and,
          show i2 = core.num.U16.from_be_bytes (Array.make 2#usize [b6, b7]) from rfl,
          CodecMeaning.u16_from_be_bytes]
        simp only [Array.make, Array.from_val, Wire.beNat, List.foldl_cons, List.foldl_nil,
          Nat.zero_mul, Nat.zero_add]
        rw [hb6e, hb7e, pair_eq_getElem p.val 6 (by omega)]
        have hmask : (8191#u16 : U16).val = 2 ^ 13 - 1 := by decide
        rw [hmask, Nat.and_two_pow_sub_one_eq_mod]; rfl
      have hi3z : i3 = 0#u16 := UScalar.eq_of_val_eq (by rw [hi3v, hfrag]; rfl)
      have hne_f : (i3 != 0#u16) = false := by rw [hi3z]; rfl
      rw [hne_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hl, hhl, hhlv⟩ := headerLenSpec p (by omega)
      rw [hhl, bind_ok]
      refine ⟨pr0, hl, ?_, ?_, rfl⟩
      · rw [hpr0e, ← heq.1, byte_eq_getElem p.val 9 (by omega)]; rfl
      · rw [hhlv, hihl, heq.2]
    · rw [ite_eq_right hfrag] at hup; cases hup
  · rw [ite_eq_right hv4] at hfr
    obtain ⟨hv6, h40⟩ := hfr
    have hbf : b = false := by
      cases hb0' : b with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨_, hverw, _, _⟩ := hb.mp hb0'
        have hb0 := IcmpHeaderRfc.idx_val p 0 (by omega)
        unfold FictionetSpec.Ip.v4Version at hverw; rw [← hb0] at hverw
        rw [byte_eq_getElem! p.val 0 (by omega)] at hv6; omega
    rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨o, ho_ok, ho⟩ := Library.ok_of_spec (Ipv6Write.ipv6_fixed_read Effect.Common.defaultV6Cfg p)
    rw [ho_ok, bind_ok]
    cases o with
    | none =>
      exfalso
      rcases ho with ⟨hlt, _⟩ | ⟨_, herr⟩
      · simp only [List.length_map] at hlt; omega
      · have hb0 := IcmpHeaderRfc.idx_val p 0 (by omega)
        rw [byte_eq_getElem! p.val 0 (by omega)] at hv6
        simp only [FictionetSpec.Ip.Ipv6HasError, FictionetSpec.Ip.v6Version, ← hb0] at herr
        exact herr.2 hv6
    | some fixed =>
      dsimp only
      obtain ⟨_, _, _, hnh, _, _, _⟩ := ho
      have hb6 := IcmpHeaderRfc.idx_val p 6 (by omega)
      have hnh6 : fixed.next_header.val = byte p.val 6 := by
        rw [hnh, byte_eq_getElem! p.val 6 (by omega)]
        unfold FictionetSpec.Ip.v6NextHeader; exact hb6.symm
      have hh : fictionet_proto_ip.ipv6.HEADER = 40#usize := ProtoIp.ipv6_HEADER_eq
      rw [hh]
      obtain ⟨o1, ho1_ok, ho1⟩ := Library.ok_of_spec
        (Ipv6Upper.ipv6_upper_skipping_ah p fixed.next_header 40#usize (p.length + 1) (by omega))
      rw [ho1_ok, bind_ok]
      have hwire_len : (List.map (fun (x : U8) => UInt8.ofBitVec x.bv) p.val).length = p.length :=
        List.length_map _
      have hch := Ipv6Carries.quotedUpperBy_eq_chainUpperBy true
        (List.map (fun (x : U8) => UInt8.ofBitVec x.bv) p.val)
        (p.length + 1) fixed.next_header.val 40 (by omega) (by omega)
      unfold RouterAccept.upper at hup; rw [ite_eq_right hv4, ← hnh6] at hup
      rw [← wire_eq_map_ofNat', List.map_drop, ← hch] at hup
      have h40v : (40#usize).val = 40 := rfl
      rw [h40v] at ho1
      cases o1 with
      | none =>
        dsimp only at ho1; rw [← ho1] at hup; cases hup
      | some p1 =>
        rcases p1 with ⟨prU, startU⟩
        dsimp only at ho1
        have ho1_eq := ho1.trans hup
        simp only [Option.some.injEq, Prod.mk.injEq] at ho1_eq
        exact ⟨prU, startU, ho1_eq.1, ho1_eq.2, rfl⟩

private theorem ports_of_ok_of_canSay {p : Slice U8} {flow : flows.Flow} {prU : U8} {startU : Usize}
    (hup : flows.upper p = ok (.Here prU startU)) (hcs : CanSay flow p.val) :
    ∃ ports : flows.Ports,
      flows.ports_of p (.Here prU startU) = ok (.Ok (some ports)) ∧
      (match ports with
        | .Both _ => True
        | .Source _ => flow.destination.port = 0#u16
        | .Destination _ => flow.source.port = 0#u16) := by
  have hp_vl : p.val.length = p.length := rfl
  have hu := upper_here_spec headerLenSpec hup
  have h0 : 0 < p.length := by rcases hu.version with ⟨_, h20, _⟩ | ⟨_, _, h40, _⟩ <;> omega
  obtain ⟨_, pr, start, src, dst, hup_s, hpa, _, hlen_ok, _, _, hsrc0, hdst0⟩ := hcs
  have ⟨hpr_eq, hst_eq⟩ : prU.val = pr ∧ startU.val = start :=
    Prod.mk.inj (Option.some.inj (hu.upper_eq.symm.trans hup_s))
  unfold flows.ports_of; simp only [lift, bind_ok]
  set left := core.num.Usize.saturating_sub (Slice.len p) startU
  have hleftv : left.val = p.length - startU.val := by
    rw [show left = core.num.Usize.saturating_sub (Slice.len p) startU from rfl,
      Library.usize_saturating_sub_val, Slice.len_val]
  cases hpa with
  | @both pr' st' hhere hkind =>
    have ⟨hpr', hst'⟩ : pr' = pr ∧ st' = start := Prod.mk.inj (Option.some.inj (hhere.symm.trans hup_s))
    subst hpr'; subst hst'
    rw [ite_eq_left hkind] at hlen_ok
    have htu : ((prU = fictionet_proto_ip.ip.protocol.TCP) || (prU = fictionet_proto_ip.ip.protocol.UDP)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases hkind with rfl | rfl
      · exact Or.inl (UScalar.eq_of_val_eq (by rw [hpr_eq]; unfold fictionet_proto_ip.ip.protocol.TCP; rfl))
      · exact Or.inr (UScalar.eq_of_val_eq (by rw [hpr_eq]; unfold fictionet_proto_ip.ip.protocol.UDP; rfl))
    rw [ite_eq_left htu, ite_eq_right (by scalar_tac : ¬ left < 4#usize)]
    exact ⟨.Both startU, rfl, trivial⟩
  | @request pr' st' hhere hkind =>
    have ⟨hpr', hst'⟩ : pr' = pr ∧ st' = start := Prod.mk.inj (Option.some.inj (hhere.symm.trans hup_s))
    subst hpr'; subst hst'
    have hnot_tu : ¬ (pr' = 6 ∨ pr' = 17) := by
      by_cases hv4 : IsV4 p.val <;> (simp only [hv4, ↓reduceIte, Prod.mk.injEq] at hkind; omega)
    rw [ite_eq_right hnot_tu] at hlen_ok
    have htu_f : ((prU = fictionet_proto_ip.ip.protocol.TCP) || (prU = fictionet_proto_ip.ip.protocol.UDP)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨fun h => hnot_tu (Or.inl (by rw [← hpr_eq, h]; unfold fictionet_proto_ip.ip.protocol.TCP; rfl)),
             fun h => hnot_tu (Or.inr (by rw [← hpr_eq, h]; unfold fictionet_proto_ip.ip.protocol.UDP; rfl))⟩
    rw [htu_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨bi, hbi_ok, hbi⟩ := Library.ok_of_spec (RouterProofs.Flows.is_icmp_spec p prU h0)
    rw [hbi_ok, bind_ok]
    obtain ⟨k0, hk0_ok, hk0_e⟩ := Library.ok_of_spec (Slice.index_usize_spec p startU (by omega))
    have hk0_b : k0.val = byte p.val st' := by
      rw [hk0_e, ← byte_eq_getElem p.val startU.val (by omega), hst_eq]
    have hmax : p.length ≤ Usize.max := by simp
    have hnot_lt8 : ¬ (left < 8#usize) := fun h => by have : left.val < 8 := h; omega
    obtain ⟨a4, ha4_ok, _⟩ := Library.ok_of_spec (Usize.add_spec (x := startU) (y := 4#usize) (by show startU.val + 4 ≤ Usize.max; omega))
    by_cases hv4 : IsV4 p.val
    · rw [ite_eq_left hv4, Prod.mk.injEq] at hkind
      have hpr1 : prU = 1#uscalar := UScalar.eq_of_val_eq (by rw [hpr_eq, hkind.1]; rfl)
      have hk8 : k0 = 8#uscalar := UScalar.eq_of_val_eq (by rw [hk0_b, hkind.2]; rfl)
      have hbit : bi = true := by
        have h4d : p.val[0]!.val / 16 = 4 := by rw [← byte_eq_getElem! p.val 0 h0]; exact hv4
        rw [hbi, ite_eq_left h4d, hpr1]; unfold fictionet_proto_ip.ip.protocol.ICMP; rfl
      refine ⟨.Source a4, ?_, hdst0 rfl⟩
      rw [hbit, ite_eq_left rfl, ite_eq_right hnot_lt8, hk0_ok, bind_ok, hpr1, hk8]
      change Std.bind (startU + 4#usize) (fun i2 => ok (core.result.Result.Ok (some (flows.Ports.Source i2)))) = _
      rw [ha4_ok, bind_ok]
    · rw [ite_eq_right hv4, Prod.mk.injEq] at hkind
      have hpr58 : prU = 58#uscalar := UScalar.eq_of_val_eq (by rw [hpr_eq, hkind.1]; rfl)
      have hk128 : k0 = 128#uscalar := UScalar.eq_of_val_eq (by rw [hk0_b, hkind.2]; rfl)
      have hbit : bi = true := by
        have hne4 : p.val[0]!.val / 16 ≠ 4 := by rw [← byte_eq_getElem! p.val 0 h0]; exact hv4
        rw [hbi, ite_eq_right hne4, hpr58]; unfold fictionet_proto_ip.ipv6.ICMPV6; rfl
      refine ⟨.Source a4, ?_, hdst0 rfl⟩
      rw [hbit, ite_eq_left rfl, ite_eq_right hnot_lt8, hk0_ok, bind_ok, hpr58, hk128]
      change Std.bind (startU + 4#usize) (fun i2 => ok (core.result.Result.Ok (some (flows.Ports.Source i2)))) = _
      rw [ha4_ok, bind_ok]
  | @reply pr' st' hhere hkind =>
    have ⟨hpr', hst'⟩ : pr' = pr ∧ st' = start := Prod.mk.inj (Option.some.inj (hhere.symm.trans hup_s))
    subst hpr'; subst hst'
    have hnot_tu : ¬ (pr' = 6 ∨ pr' = 17) := by
      by_cases hv4 : IsV4 p.val <;> (simp only [hv4, ↓reduceIte, Prod.mk.injEq] at hkind; omega)
    rw [ite_eq_right hnot_tu] at hlen_ok
    have htu_f : ((prU = fictionet_proto_ip.ip.protocol.TCP) || (prU = fictionet_proto_ip.ip.protocol.UDP)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨fun h => hnot_tu (Or.inl (by rw [← hpr_eq, h]; unfold fictionet_proto_ip.ip.protocol.TCP; rfl)),
             fun h => hnot_tu (Or.inr (by rw [← hpr_eq, h]; unfold fictionet_proto_ip.ip.protocol.UDP; rfl))⟩
    rw [htu_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨bi, hbi_ok, hbi⟩ := Library.ok_of_spec (RouterProofs.Flows.is_icmp_spec p prU h0)
    rw [hbi_ok, bind_ok]
    obtain ⟨k0, hk0_ok, hk0_e⟩ := Library.ok_of_spec (Slice.index_usize_spec p startU (by omega))
    have hk0_b : k0.val = byte p.val st' := by
      rw [hk0_e, ← byte_eq_getElem p.val startU.val (by omega), hst_eq]
    have hmax : p.length ≤ Usize.max := by simp
    have hnot_lt8 : ¬ (left < 8#usize) := fun h => by have : left.val < 8 := h; omega
    obtain ⟨a4, ha4_ok, _⟩ := Library.ok_of_spec (Usize.add_spec (x := startU) (y := 4#usize) (by show startU.val + 4 ≤ Usize.max; omega))
    by_cases hv4 : IsV4 p.val
    · rw [ite_eq_left hv4, Prod.mk.injEq] at hkind
      have hpr1 : prU = 1#uscalar := UScalar.eq_of_val_eq (by rw [hpr_eq, hkind.1]; rfl)
      have hk0 : k0 = 0#uscalar := UScalar.eq_of_val_eq (by rw [hk0_b, hkind.2]; rfl)
      have hbit : bi = true := by
        have h4d : p.val[0]!.val / 16 = 4 := by rw [← byte_eq_getElem! p.val 0 h0]; exact hv4
        rw [hbi, ite_eq_left h4d, hpr1]; unfold fictionet_proto_ip.ip.protocol.ICMP; rfl
      refine ⟨.Destination a4, ?_, hsrc0 rfl⟩
      rw [hbit, ite_eq_left rfl, ite_eq_right hnot_lt8, hk0_ok, bind_ok, hpr1, hk0]
      change Std.bind (startU + 4#usize) (fun i2 => ok (core.result.Result.Ok (some (flows.Ports.Destination i2)))) = _
      rw [ha4_ok, bind_ok]
    · rw [ite_eq_right hv4, Prod.mk.injEq] at hkind
      have hpr58 : prU = 58#uscalar := UScalar.eq_of_val_eq (by rw [hpr_eq, hkind.1]; rfl)
      have hk129 : k0 = 129#uscalar := UScalar.eq_of_val_eq (by rw [hk0_b, hkind.2]; rfl)
      have hbit : bi = true := by
        have hne4 : p.val[0]!.val / 16 ≠ 4 := by rw [← byte_eq_getElem! p.val 0 h0]; exact hv4
        rw [hbi, ite_eq_right hne4, hpr58]; unfold fictionet_proto_ip.ipv6.ICMPV6; rfl
      refine ⟨.Destination a4, ?_, hsrc0 rfl⟩
      rw [hbit, ite_eq_left rfl, ite_eq_right hnot_lt8, hk0_ok, bind_ok, hpr58, hk129]
      change Std.bind (startU + 4#usize) (fun i2 => ok (core.result.Result.Ok (some (flows.Ports.Destination i2)))) = _
      rw [ha4_ok, bind_ok]

private theorem quote_of_none_of_canSay {p : Slice U8} {flow : flows.Flow} {prU : U8} {startU : Usize}
    (hup : flows.upper p = ok (.Here prU startU)) (hcs : CanSay flow p.val) :
    flows.quote_of p (.Here prU startU) = ok none := by
  have hp_vl : p.val.length = p.length := rfl
  have hu := upper_here_spec headerLenSpec hup
  have h0 : 0 < p.length := by rcases hu.version with ⟨_, h20, _⟩ | ⟨_, _, h40, _⟩ <;> omega
  obtain ⟨_, pr, start, src, dst, hup_s, hpa, _, _, _, _, _, _⟩ := hcs
  have ⟨hpr_eq, hst_eq⟩ : prU.val = pr ∧ startU.val = start :=
    Prod.mk.inj (Option.some.inj (hu.upper_eq.symm.trans hup_s))
  unfold flows.quote_of; dsimp only
  obtain ⟨bi, hbi_ok, hbi⟩ := Library.ok_of_spec (RouterProofs.Flows.is_icmp_spec p prU h0)
  rw [hbi_ok, bind_ok]
  cases bi with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]
  | true =>
    simp only [↓reduceIte]
    by_cases hge : startU >= Slice.len p
    · simp only [hge, ↓reduceIte]
    · simp only [hge, ↓reduceIte]
      have hst_lt : startU.val < p.length := by scalar_tac
      obtain ⟨k0, hk0_ok, hk0_e⟩ := Library.ok_of_spec (Slice.index_usize_spec p startU hst_lt)
      rw [hk0_ok, bind_ok]
      have hk0_b : k0.val = byte p.val start := by
        rw [hk0_e, ← byte_eq_getElem p.val startU.val (by omega), hst_eq]
      have hnot_err : flows.is_error prU k0 = ok false := by
        cases hpa with
        | @both pr' st' hhere hkind =>
          exfalso
          have ⟨hpr', _⟩ : pr' = pr ∧ st' = start := Prod.mk.inj (Option.some.inj (hhere.symm.trans hup_s))
          subst hpr'
          rcases hu.version with ⟨hv4, _⟩ | ⟨hn4, _⟩
          · have h4d : p.val[0]!.val / 16 = 4 := by rw [← byte_eq_getElem! p.val 0 h0]; exact hv4
            rw [ite_eq_left h4d] at hbi
            have h1 : prU = fictionet_proto_ip.ip.protocol.ICMP := of_decide_eq_true hbi.symm
            rw [← hpr_eq, h1] at hkind; unfold fictionet_proto_ip.ip.protocol.ICMP at hkind; rcases hkind with h | h <;> cases h
          · have hne4 : p.val[0]!.val / 16 ≠ 4 := by rw [← byte_eq_getElem! p.val 0 h0]; exact hn4
            rw [ite_eq_right hne4] at hbi
            have h58 : prU = fictionet_proto_ip.ipv6.ICMPV6 := of_decide_eq_true hbi.symm
            rw [← hpr_eq, h58] at hkind; unfold fictionet_proto_ip.ipv6.ICMPV6 at hkind; rcases hkind with h | h <;> cases h
        | @request pr' st' hhere hkind =>
          have ⟨hpr', hst'⟩ : pr' = pr ∧ st' = start := Prod.mk.inj (Option.some.inj (hhere.symm.trans hup_s))
          subst hpr'; subst hst'
          by_cases hv4 : IsV4 p.val
          · rw [ite_eq_left hv4, Prod.mk.injEq] at hkind
            rw [show prU = 1#u8 from UScalar.eq_of_val_eq (by rw [hpr_eq, hkind.1]; rfl),
              show k0 = 8#u8 from UScalar.eq_of_val_eq (by rw [hk0_b, hkind.2]; rfl)]
            unfold flows.is_error fictionet_proto_ip.ip.protocol.ICMP; rfl
          · rw [ite_eq_right hv4, Prod.mk.injEq] at hkind
            rw [show prU = 58#u8 from UScalar.eq_of_val_eq (by rw [hpr_eq, hkind.1]; rfl),
              show k0 = 128#u8 from UScalar.eq_of_val_eq (by rw [hk0_b, hkind.2]; rfl)]
            unfold flows.is_error fictionet_proto_ip.ip.protocol.ICMP; rfl
        | @reply pr' st' hhere hkind =>
          have ⟨hpr', hst'⟩ : pr' = pr ∧ st' = start := Prod.mk.inj (Option.some.inj (hhere.symm.trans hup_s))
          subst hpr'; subst hst'
          by_cases hv4 : IsV4 p.val
          · rw [ite_eq_left hv4, Prod.mk.injEq] at hkind
            rw [show prU = 1#u8 from UScalar.eq_of_val_eq (by rw [hpr_eq, hkind.1]; rfl),
              show k0 = 0#u8 from UScalar.eq_of_val_eq (by rw [hk0_b, hkind.2]; rfl)]
            unfold flows.is_error fictionet_proto_ip.ip.protocol.ICMP; rfl
          · rw [ite_eq_right hv4, Prod.mk.injEq] at hkind
            rw [show prU = 58#u8 from UScalar.eq_of_val_eq (by rw [hpr_eq, hkind.1]; rfl),
              show k0 = 129#u8 from UScalar.eq_of_val_eq (by rw [hk0_b, hkind.2]; rfl)]
            unfold flows.is_error fictionet_proto_ip.ip.protocol.ICMP; rfl
      rw [hnot_err, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem quote_of_some_of_error {p : Slice U8} {prU : U8} {startU : Usize}
    (herr : if IsV4 p.val then prU.val = 1 ∧ byte p.val startU.val ∈ [3, 4, 5, 11, 12]
            else prU.val = 58 ∧ byte p.val startU.val < 128)
    (hlt : startU.val + 8 < p.length) :
    ∃ q : Usize, q.val = startU.val + 8 ∧ flows.quote_of p (.Here prU startU) = ok (some q) := by
  have hp_vl : p.val.length = p.length := rfl
  have h0 : 0 < p.length := by omega
  unfold flows.quote_of; dsimp only
  obtain ⟨bi, hbi_ok, hbi⟩ := Library.ok_of_spec (RouterProofs.Flows.is_icmp_spec p prU h0)
  rw [hbi_ok, bind_ok]
  obtain ⟨k0, hk0_ok, hk0_e⟩ := Library.ok_of_spec (Slice.index_usize_spec p startU (by omega))
  have hk0_b : k0.val = byte p.val startU.val := by rw [hk0_e, byte_eq_getElem p.val startU.val (by omega)]
  have hbit : bi = true := by
    by_cases hv4 : IsV4 p.val
    · rw [ite_eq_left hv4] at herr
      have h4d : p.val[0]!.val / 16 = 4 := by rw [← byte_eq_getElem! p.val 0 h0]; exact hv4
      rw [hbi, ite_eq_left h4d, show prU = 1#u8 from UScalar.eq_of_val_eq herr.1]
      unfold fictionet_proto_ip.ip.protocol.ICMP; rfl
    · rw [ite_eq_right hv4] at herr
      have hne4 : p.val[0]!.val / 16 ≠ 4 := by rw [← byte_eq_getElem! p.val 0 h0]; exact hv4
      rw [hbi, ite_eq_right hne4, show prU = 58#u8 from UScalar.eq_of_val_eq herr.1]
      unfold fictionet_proto_ip.ipv6.ICMPV6; rfl
  have hicmp : fictionet_proto_ip.ip.protocol.ICMP = 1#u8 := by unfold fictionet_proto_ip.ip.protocol.ICMP; rfl
  have hberr : flows.is_error prU k0 = ok true := by
    unfold flows.is_error
    by_cases hv4 : IsV4 p.val
    · rw [ite_eq_left hv4] at herr
      rw [show prU = 1#u8 from UScalar.eq_of_val_eq herr.1, hicmp, ite_eq_left rfl]
      have hmem := herr.2; rw [← hk0_b] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h
      · rw [show k0 = 3#u8 from UScalar.eq_of_val_eq h]; rfl
      · rw [show k0 = 4#u8 from UScalar.eq_of_val_eq h]; rfl
      · rw [show k0 = 5#u8 from UScalar.eq_of_val_eq h]; rfl
      · rw [show k0 = 11#u8 from UScalar.eq_of_val_eq h]; rfl
      · rw [show k0 = 12#u8 from UScalar.eq_of_val_eq h]; rfl
    · rw [ite_eq_right hv4] at herr
      rw [show prU = 58#u8 from UScalar.eq_of_val_eq herr.1, hicmp,
        ite_eq_right (by decide : (58#u8 : U8) ≠ 1#u8)]
      have hk_lt : k0.val < 128 := by rw [hk0_b]; exact herr.2
      exact congrArg ok (decide_eq_true (show k0.val < 128 from hk_lt))
  have hmax : p.length ≤ Usize.max := by simp
  have hnot_ge : ¬ (startU >= Slice.len p) := fun h => by have : (Slice.len p).val ≤ startU.val := h; rw [Slice.len_val] at this; omega
  rw [hbit, ite_eq_left rfl, ite_eq_right hnot_ge, hk0_ok, bind_ok, hberr, bind_ok, ite_eq_left rfl]
  obtain ⟨rem, hrem_ok, hremv⟩ := Library.ok_of_spec (Usize.sub_spec (x := Slice.len p) (y := startU) (by rw [Slice.len_val]; omega))
  have hnot_rem8 : ¬ (rem < 8#usize) := fun h => by have : rem.val < 8 := h; rw [Slice.len_val] at hremv; omega
  rw [hrem_ok, bind_ok, ite_eq_right hnot_rem8]
  obtain ⟨q, hq_ok, hqv⟩ := Library.ok_of_spec (Usize.add_spec (x := startU) (y := 8#usize) (by show startU.val + 8 ≤ Usize.max; omega))
  rw [hq_ok, bind_ok]
  exact ⟨q, hqv, rfl⟩

private theorem direct_ok_of_ports {p : Slice U8} {prU : U8} {startU : Usize} {ports : flows.Ports}
    (hup : flows.upper p = ok (.Here prU startU))
    (hpo : flows.ports_of p (.Here prU startU) = ok (.Ok (some ports))) :
    ∃ old : flows.Flow,
      flows.direct p (.Here prU startU) = ok (.Ok (some old)) ∧
      fictionet_net.U8.Insts.CoreConvertFromIpProtocol.from old.protocol = ok prU ∧
      (octetsOf old.source.address).length = (if IsV4 p.val then 4 else 16) := by
  have hpost := ports_of_here_spec headerLenSpec hup hpo
  have hmax : p.length ≤ Usize.max := by simp
  have hv := (upper_here_spec headerLenSpec hup).version
  have hvalid : (IsV4 p.val ∧ 20 ≤ p.length) ∨ (¬ IsV4 p.val ∧ byte p.val 0 / 16 = 6 ∧ 40 ≤ p.length) :=
    hv.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1, h.2.2.1⟩)
  obtain ⟨⟨fromA, toA⟩, haddr, _, _, hfam, _⟩ := Library.ok_of_spec (addresses_exact_spec p hvalid)
  dsimp only at hfam
  obtain ⟨ip, hip, hrt⟩ := ipProtocol_from_u8_roundtrip prU
  have hprot : flows.protocol p = ok (.Ok ip) := by unfold flows.protocol; rw [hup, bind_ok]; dsimp only; rw [hip, bind_ok]
  have hlen_fam : (octetsOf fromA).length = (if IsV4 p.val then 4 else 16) := by
    by_cases hv4 : IsV4 p.val
    · rw [ite_eq_left hv4]; exact hfam.mp hv4
    · rw [ite_eq_right hv4]
      cases fromA with
      | V4 _ => exfalso; exact hv4 (hfam.mpr (by simp [octetsOf]))
      | V6 a => exact a.property
  unfold flows.direct
  rw [hpo, bind_ok]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  cases ports with
  | Both a =>
    obtain ⟨rfl, _, ha4, _⟩ := hpost.detail
    obtain ⟨i, hi, _⟩ := Library.ok_of_spec (port_at_val_spec p a (by omega))
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by show a.val + 2 ≤ Usize.max; omega))
    have h2v : (2#usize).val = 2 := rfl
    obtain ⟨i2, hi2, _⟩ := Library.ok_of_spec (port_at_val_spec p i1 (by omega))
    dsimp only; rw [hi, bind_ok, hi1, bind_ok, hi2, bind_ok, bind_ok]; simp only [uncurry_apply_pair]
    rw [haddr, bind_ok]; simp only [uncurry_apply_pair]
    rw [hprot, bind_ok]; simp only [fictionet_core.addresses.Endpoint.new, bind_ok]
    exact ⟨_, rfl, hrt, hlen_fam⟩
  | Source a =>
    obtain ⟨_, _, ha8, _⟩ := hpost.detail
    obtain ⟨i, hi, _⟩ := Library.ok_of_spec (port_at_val_spec p a (by omega))
    dsimp only; rw [hi, bind_ok, bind_ok]; simp only [uncurry_apply_pair]
    rw [haddr, bind_ok]; simp only [uncurry_apply_pair]
    rw [hprot, bind_ok]; simp only [fictionet_core.addresses.Endpoint.new, bind_ok]
    exact ⟨_, rfl, hrt, hlen_fam⟩
  | Destination a =>
    obtain ⟨_, _, ha8, _⟩ := hpost.detail
    obtain ⟨i, hi, _⟩ := Library.ok_of_spec (port_at_val_spec p a (by omega))
    dsimp only; rw [hi, bind_ok, bind_ok]; simp only [uncurry_apply_pair]
    rw [haddr, bind_ok]; simp only [uncurry_apply_pair]
    rw [hprot, bind_ok]; simp only [fictionet_core.addresses.Endpoint.new, bind_ok]
    exact ⟨_, rfl, hrt, hlen_fam⟩

theorem may_say_ok_of_canRewrite (p : Slice U8) (flow : flows.Flow)
    (hwhole : Whole p.val) (hcw : CanRewrite p.val (some flow)) :
    flows.may_say p flow = ok (.Ok ()) := by
  have hp_vl : p.val.length = p.length := rfl
  have hspk_all : ∃ (at_ : Usize) (prU : U8) (startU : Usize),
      at_.val ≤ p.length ∧
      flows.speaker p = ok (at_, .Here prU startU) ∧
      CanSay (if at_ > 0#usize then turned flow else flow) (p.val.drop at_.val) ∧
      ∀ s : Slice U8, s.val = p.val.drop at_.val → flows.upper s = ok (.Here prU startU) := by
    rcases hcw with hcs | hq
    · have ⟨hfr, pr, start, _, _, hup_s, _⟩ := hcs
      obtain ⟨prU, startU, _, _, hup⟩ := upper_here_of_spec p hfr hup_s
      have hqn := quote_of_none_of_canSay hup hcs
      refine ⟨0#usize, prU, startU, by scalar_tac, ?_, ?_, ?_⟩
      · unfold flows.speaker; rw [hup, bind_ok, hqn, bind_ok]
      · rw [ite_eq_right (by scalar_tac : ¬ (0#usize > 0#usize))]; simpa using hcs
      · intro s hs; rw [Effect.Common.slice_eq (a := s) (b := p) (by simpa using hs)]; exact hup
    · obtain ⟨pr, start, hup_s, herr, hlt, hveq, hcs_q⟩ := hq
      obtain ⟨prU, startU, hpr_e, hst_e, hup⟩ := upper_here_of_spec p (framed_of_whole hwhole) hup_s
      obtain ⟨q, hq_v, hqo⟩ := quote_of_some_of_error (prU := prU) (startU := startU) (by rw [hpr_e, hst_e]; exact herr) (by omega)
      have hq_st : q.val = start + 8 := hq_v.trans (by omega)
      have h0 : 0 < p.length := by omega
      have hq_lt : q.val < p.length := by omega
      obtain ⟨ba, hba_ok, hba⟩ := Library.ok_of_spec (Slice.index_usize_spec p q hq_lt)
      obtain ⟨va, hva_ok, hva, _⟩ := Library.ok_of_spec (U8.ShiftRight_IScalar_spec (x := ba) (y := 4#i32) (by decide) (by decide))
      obtain ⟨b0, hb0_ok, hb0⟩ := Library.ok_of_spec (Slice.index_usize_spec p 0#usize h0)
      obtain ⟨v0, hv0_ok, hv0, _⟩ := Library.ok_of_spec (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
      have h16 : 2 ^ (4#i32).toNat = 16 := by decide
      have hva_v : va.val = byte (p.val.drop q.val) 0 / 16 := by
        rw [hva, hba, Nat.shiftRight_eq_div_pow, h16, byte_eq_getElem (p.val.drop q.val) 0 (by rw [List.length_drop]; omega)]
        simp only [List.getElem_drop, Nat.add_zero]
      have hv0_v : v0.val = byte p.val 0 / 16 := by
        rw [hv0, hb0, Nat.shiftRight_eq_div_pow, h16, byte_eq_getElem p.val 0 h0]; rfl
      have hve : va = v0 := by
        apply UScalar.eq_of_val_eq; rw [hva_v, hv0_v]
        by_cases hv4 : IsV4 p.val
        · have hv4q : IsV4 (p.val.drop q.val) := hq_st ▸ hveq.mpr hv4
          rw [hv4, hv4q]
        · have hv6p : byte p.val 0 / 16 = 6 := (by have := framed_of_whole hwhole; rw [ite_eq_right hv4] at this; exact this.1)
          have hn4q : ¬ IsV4 (p.val.drop q.val) := fun h => hv4 (hveq.mp (hq_st ▸ h))
          have hv6q : byte (p.val.drop q.val) 0 / 16 = 6 := by
            have := hcs_q.1; rw [← hq_st, ite_eq_right hn4q] at this; exact this.1
          rw [hv6p, hv6q]
      have hidx_sp : core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) p { start := q } ⦃ s => s.val = p.val.drop q.val ⦄ := by
        step as ⟨s, hs, _⟩; exact hs
      obtain ⟨qs, hqs_ok, hqs_val⟩ := Library.ok_of_spec hidx_sp
      have hcs_qs : CanSay (turned flow) qs.val := by rw [hqs_val, hq_st]; exact hcs_q
      obtain ⟨hfr_q, pr_q, st_q, _, _, hup_qs, _⟩ := hcs_qs
      obtain ⟨prQU, stQU, _, _, hup_q⟩ := upper_here_of_spec qs hfr_q hup_qs
      have hspk : flows.speaker p = ok (q, .Here prQU stQU) := by
        unfold flows.speaker
        rw [hup, bind_ok, hqo, bind_ok]; dsimp only
        rw [ite_eq_left (by scalar_tac : q < Slice.len p), hba_ok, bind_ok, hva_ok, bind_ok,
          hb0_ok, bind_ok, hv0_ok, bind_ok, show (va != v0) = false by rw [hve]; simp]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hqs_ok, bind_ok, hup_q, bind_ok]
      refine ⟨q, prQU, stQU, by omega, hspk, ?_, ?_⟩
      · rw [ite_eq_left (by scalar_tac : q > 0#usize), hq_st]; exact hcs_q
      · intro s hs; rw [Effect.Common.slice_eq (hs.trans hqs_val.symm)]; exact hup_q
  obtain ⟨at_, prU, startU, hat_le, hspk, hcs_said, hup_said⟩ := hspk_all
  unfold flows.may_say
  rw [hspk, bind_ok]; simp only [uncurry_apply_pair]
  have hidx_sp : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) p { start := at_ } ⦃ s => s.val = p.val.drop at_.val ⦄ := by
    step as ⟨s, hs, _⟩; exact hs
  obtain ⟨said, hsaid_ok, hsaid_val⟩ := Library.ok_of_spec hidx_sp
  rw [hsaid_ok, bind_ok]
  have hup_s := hup_said said hsaid_val
  have hcs_s : CanSay (if at_ > 0#usize then turned flow else flow) said.val := hsaid_val.symm ▸ hcs_said
  obtain ⟨ports, hpo, hside⟩ := ports_of_ok_of_canSay hup_s hcs_s
  obtain ⟨old, hdir, hold_pr, hold_fam⟩ := direct_ok_of_ports hup_s hpo
  rw [hpo, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  rw [hdir, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  obtain ⟨new, hnew_ok, hnew_eq⟩ := RouterProofs.Flows.as_said_ok at_ flow
  rw [hnew_ok, bind_ok]
  have hnew_t : new = if at_ > 0#usize then turned flow else flow := hnew_eq
  obtain ⟨_, pr_s, _, _, _, hup_spec, _, hpr_num, _, hfam_s, hfam_d, _, _⟩ := hcs_s
  have hpr_u_eq : prU.val = pr_s :=
    (Prod.mk.inj (Option.some.inj ((upper_here_spec headerLenSpec hup_s).upper_eq.symm.trans hup_spec))).1
  obtain ⟨i1, hi1, hi1_v⟩ := u8_from_ipProtocol_val new.protocol
  have hi1_eq : i1 = prU := UScalar.eq_of_val_eq (by rw [hi1_v, hnew_t, hpr_num, ← hpr_u_eq])
  have hsf_s : (octetsOf new.source.address).length = (octetsOf old.source.address).length := by
    rw [hnew_t, hfam_s, hold_fam]
  have hsf_d : (octetsOf new.destination.address).length = (octetsOf old.source.address).length := by
    rw [hnew_t, hfam_d, hold_fam]
  cases ports with
  | Both _ =>
    dsimp only; simp [bind_ok, uncurry_apply_pair, hold_pr, hi1, hi1_eq, kinds_same_family_octets, hsf_s, hsf_d]
  | Source _ =>
    have hd0 : new.destination.port = 0#u16 := by rw [hnew_t]; exact hside
    dsimp only; simp [bind_ok, uncurry_apply_pair, hold_pr, hi1, hi1_eq, kinds_same_family_octets, hsf_s, hsf_d, hd0]
  | Destination _ =>
    have hs0 : new.source.port = 0#u16 := by rw [hnew_t]; exact hside
    dsimp only; simp [bind_ok, uncurry_apply_pair, hold_pr, hi1, hi1_eq, kinds_same_family_octets, hsf_s, hsf_d, hs0]

theorem may_say_err_not_canRewrite (p : Slice U8) (flow : flows.Flow) (e : rules.Refusal)
    (hwhole : Whole p.val) (herr : flows.may_say p flow = ok (.Err e)) :
    e = .Drop ∧ ¬ CanRewrite p.val (some flow) :=
  ⟨may_say_err_is_drop p flow e herr, fun hcw => by
    have hok := may_say_ok_of_canRewrite p flow hwhole hcw
    cases Library.ok_inj (herr.symm.trans hok)⟩

end RouterProofs.Contained.Flows
