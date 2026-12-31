import RouterAcceptance.Flows
import RouterProofs.Contained.Flows.WriteDirect
import RouterProofs.Effect.Header.Ipv4HeaderLen
import RouterProofs.Effect.Flows.Addresses
import RouterProofs.Effect.Flows.DirectAndRead
import RouterProofs.Effect.Flows.MaySay
import RouterProofs.Effect.Flows.Write
import Library

/-! # Flow rewrite proofs for `flows`

Semantic specifications for `flows.addresses`, `flows.follow`, `flows.direct`,
`flows.addresses_with`, `flows.may_say`, and `flows.write`, proving
`RouterAccept.Rewrites` (`Says` when `at = 0`, `SaysOfQuote` when `at > 0`)
together with length, `RouterAccept.Whole`, and header-framing preservation
invariants. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Flows

/-! ## Concrete contract instances and helpers -/

theorem headerLenSpec : RouterProofs.Flows.HeaderLenSpec := fun p h0 => by
  obtain ⟨hl, hok, hval, _⟩ := Library.ok_of_spec (RouterProofs.Effect.Header.ipv4_header_len_spec p h0)
  exact ⟨hl, hok, hval⟩

private theorem part_succ_elem {l : Octets} {i n : Nat} (h : i + n < l.length) :
    part l i (n + 1) = part l i n ++ [l[i + n]!] := by
  unfold part
  have hlt : n < (l.drop i).length := by simp only [List.length_drop]; omega
  rw [List.take_succ_eq_append_getElem hlt, List.getElem_drop, getElem!_pos l (i + n) h]

private theorem spec_beNat_eq_wire_beNat (l : Octets) (i n : Nat) (h : i + n ≤ l.length) :
    FictionetSpec.Ip.beNat (l.map fun x => UInt8.ofBitVec x.bv) i n = Wire.beNat (part l i n) := by
  induction n with
  | zero => simp [FictionetSpec.Ip.beNat, part, Wire.beNat]
  | succ n ih =>
    have hlt : i + n < l.length := by omega
    rw [FictionetSpec.Ip.beNat, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    change FictionetSpec.Ip.beNat (l.map fun x => UInt8.ofBitVec x.bv) i n * 256 +
      FictionetSpec.Ip.byteAt (l.map fun x => UInt8.ofBitVec x.bv) (i + n) = _
    rw [ih (by omega), Ipv6Write.byteAt_w l (i + n) hlt, part_succ_elem hlt, Wire.beNat_append_byte]

private theorem upper_valid_family {p : Slice U8} {pr : U8} {at_ : Usize}
    (hup : flows.upper p = ok (.Here pr at_)) :
    (IsV4 p.val ∧ 20 ≤ p.length) ∨ (¬ IsV4 p.val ∧ byte p.val 0 / 16 = 6 ∧ 40 ≤ p.length) := by
  rcases (upper_here_spec headerLenSpec hup).version with ⟨hv4, h20, _⟩ | ⟨hn4, hv6, h40, _⟩
  · exact Or.inl ⟨hv4, h20⟩
  · exact Or.inr ⟨hn4, hv6, h40⟩

private theorem spec_bind {α β : Type} {m : Result α} {f : α → Result β}
    {P : α → Prop} {Q : β → Prop} (hm : m ⦃ P ⦄) (hf : ∀ a, P a → f a ⦃ Q ⦄) :
    (Std.bind m f) ⦃ Q ⦄ := by
  obtain ⟨a, ha, hpa⟩ := Library.ok_of_spec hm; rw [ha, bind_ok]; exact hf a hpa

private theorem part_four_list {l : Octets} {i : Nat} (h : i + 4 ≤ l.length) :
    [l[i]'(by omega), l[i + 1]'(by omega), l[i + 2]'(by omega), l[i + 3]'(by omega)] =
      part l i 4 := by
  unfold part
  refine List.ext_getElem ?_ ?_
  · simp only [List.length_take, List.length_drop, List.length_cons, List.length_nil]; omega
  · intro k hk1 _
    have hk4 : k < 4 := by simp only [List.length_cons, List.length_nil] at hk1; omega
    simp only [List.getElem_take, List.getElem_drop]
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl <;> rfl

/-! ## `flows.addresses`, `flows.follow`, `flows.direct`, `flows.addresses_with` -/

theorem addresses_exact_spec (p : Slice U8)
    (hvalid : (IsV4 p.val ∧ 20 ≤ p.length) ∨ (¬ IsV4 p.val ∧ byte p.val 0 / 16 = 6 ∧ 40 ≤ p.length)) :
    flows.addresses p ⦃ res =>
      octetsOf res.1 = source p.val ∧
      octetsOf res.2 = destination p.val ∧
      (IsV4 p.val ↔ (octetsOf res.1).length = 4) ∧
      (IsV4 p.val ↔ (octetsOf res.2).length = 4) ⦄ := by
  have : p.val.length = p.length := rfl
  unfold flows.addresses
  step with Ipv6Write.ipv6_fixed_read Effect.Common.defaultV6Cfg p as ⟨o, ho⟩
  cases o with
  | none =>
    have ⟨hv4, h20⟩ : IsV4 p.val ∧ 20 ≤ p.length := by
      rcases hvalid with h | ⟨_, hv6, h40⟩
      · exact h
      · exfalso
        rcases ho with ⟨hlt, _⟩ | ⟨_, herr⟩
        · simp only [List.length_map] at hlt; change p.length < 40 at hlt; omega
        · have hb0 := IcmpHeaderRfc.idx_val p 0 (by omega)
          rw [byte_eq_getElem! p.val 0 (by omega)] at hv6
          simp only [FictionetSpec.Ip.Ipv6HasError, FictionetSpec.Ip.v6Version, ← hb0] at herr
          exact herr.2 hv6
    have hnot_lt : ¬ (Slice.len p < 20#usize) := by scalar_tac
    rw [ite_eq_right hnot_lt]
    step as ⟨b12, hb12⟩; step as ⟨b13, hb13⟩; step as ⟨b14, hb14⟩; step as ⟨b15, hb15⟩
    step as ⟨b16, hb16⟩; step as ⟨b17, hb17⟩; step as ⟨b18, hb18⟩; step as ⟨b19, hb19⟩
    refine ⟨?_, ?_, (by simp only [octetsOf_len_v4, hv4]),
      (by simp only [octetsOf_len_v4, hv4])⟩
    · unfold source; rw [ite_eq_left hv4]
      simp only [octetsOf, Array.make, Array.from_val, hb12, hb13, hb14, hb15]
      exact part_four_list (by omega)
    · unfold destination; rw [ite_eq_left hv4]
      simp only [octetsOf, Array.make, Array.from_val, hb16, hb17, hb18, hb19]
      exact part_four_list (by omega)
  | some fixed =>
    obtain ⟨h40w, hv6w, _, _, _, hsrc_eq, hdst_eq⟩ := ho
    have h40 : 40 ≤ p.length := by simpa only [List.length_map] using h40w
    have hnot4 : ¬ IsV4 p.val := by
      have hb0 := IcmpHeaderRfc.idx_val p 0 (by omega)
      unfold IsV4; rw [byte_eq_getElem! p.val 0 (by omega)]
      unfold FictionetSpec.Ip.v6Version at hv6w; rw [← hb0] at hv6w; omega
    unfold fictionet_core.addresses.Address.v6
    simp only [lift, bind_ok, WP.spec_ok]
    have h16_eq : ∀ (u : U128) (i : Nat), i + 16 ≤ p.length →
        u.val = FictionetSpec.Ip.beNat (p.val.map fun x => UInt8.ofBitVec x.bv) i 16 →
        (core.num.U128.to_be_bytes u).val = part p.val i 16 := fun u i hi hu => by
      rw [CodecMeaning.u128_to_be_bytes, hu, spec_beNat_eq_wire_beNat p.val i 16 hi]
      have hp16 : (part p.val i 16).length = 16 := by
        simp only [part, List.length_take, List.length_drop]; omega
      conv_rhs => rw [← Wire.beBytes_beNat (part p.val i 16), hp16]
    refine ⟨(by unfold source; rw [ite_eq_right hnot4]; exact h16_eq fixed.source 8 (by omega) hsrc_eq),
      (by unfold destination; rw [ite_eq_right hnot4]; exact h16_eq fixed.destination 24 (by omega) hdst_eq),
      (by simp only [octetsOf_len_v6, hnot4]; decide),
      (by simp only [octetsOf_len_v6, hnot4]; decide)⟩

theorem follow_exact_spec (addr : fictionet_core.addresses.Address)
    (old new : fictionet_core.addresses.Endpoint) :
    flows.follow addr old new ⦃ out =>
      octetsOf out =
        follows (octetsOf addr) (octetsOf old.address) (octetsOf new.address) ⦄ := by
  unfold flows.follow
  rw [kinds_same_octets old.address new.address, bind_ok]
  by_cases heq : octetsOf new.address = octetsOf old.address
  · rw [ite_eq_left (by simp only [decide_eq_true_eq, heq]), WP.spec_ok]
    unfold follows; rw [ite_eq_left heq]
  · rw [ite_eq_right (by simp only [decide_eq_true_eq]; exact Ne.symm heq), WP.spec_ok]
    unfold follows; rw [ite_eq_right heq]

theorem direct_addresses_spec {p : Slice U8} {pr : U8} {at_ : Usize} {ports : flows.Ports}
    (hup : flows.upper p = ok (.Here pr at_))
    (hpo : flows.ports_of p (.Here pr at_) = ok (.Ok (some ports))) :
    flows.direct p (.Here pr at_) ⦃ r =>
      ∃ old, r = .Ok (some old) ∧
        octetsOf old.source.address = source p.val ∧
        octetsOf old.destination.address = destination p.val ⦄ := by
  have hpost := ports_of_here_spec headerLenSpec hup hpo
  unfold flows.direct
  rw [hpo, bind_ok]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hdet := hpost.detail
  refine spec_bind (P := fun (_ : U16 × U16) => True) ?_ (fun ⟨_, _⟩ _ => ?_)
  · cases ports with
    | Both a =>
      obtain ⟨ha_eq, _, ha4, _⟩ := hdet; subst a
      dsimp only
      obtain ⟨i, hi, _⟩ := Library.ok_of_spec (port_at_val_spec p at_ (by omega))
      obtain ⟨i1, hi1, _⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 2#usize) (by scalar_tac))
      obtain ⟨i2, hi2, _⟩ := Library.ok_of_spec (port_at_val_spec p i1 (by scalar_tac))
      rw [hi, bind_ok, hi1, bind_ok, hi2, bind_ok, WP.spec_ok]; trivial
    | Source a | Destination a =>
      obtain ⟨_, _, ha8, _⟩ := hdet
      dsimp only
      obtain ⟨i, hi, _⟩ := Library.ok_of_spec (port_at_val_spec p a (by omega))
      rw [hi, bind_ok, WP.spec_ok]; trivial
  · obtain ⟨⟨fromA, toA⟩, haddr_ok, hsrc_eq, hdst_eq, _, _⟩ :=
      Library.ok_of_spec (addresses_exact_spec p (upper_valid_family hup))
    dsimp only at hsrc_eq hdst_eq
    simp only [haddr_ok, bind_ok, uncurry_apply_pair]
    have hproto_ok : ∃ ip, flows.protocol p = ok (.Ok ip) := by
      unfold flows.protocol; rw [hup, bind_ok]
      have hip : ∃ ip, core.convert.IntoFrom.into
          fictionet_net.address.IpProtocol.Insts.CoreConvertFromU8 pr = ok ip := by
        unfold core.convert.IntoFrom.into fictionet_net.address.IpProtocol.Insts.CoreConvertFromU8
          fictionet_net.address.IpProtocol.Insts.CoreConvertFromU8.from
        dsimp only; split <;> exact ⟨_, rfl⟩
      obtain ⟨ip, hip⟩ := hip; exact ⟨ip, (by dsimp only; rw [hip, bind_ok])⟩
    obtain ⟨_, hip_ok⟩ := hproto_ok
    rw [hip_ok, bind_ok]; simp only [bind_ok]
    simp only [fictionet_core.addresses.Endpoint.new, bind_ok, WP.spec_ok]
    exact ⟨_, rfl, hsrc_eq, hdst_eq⟩

theorem addresses_with_quoted_spec {p : Slice U8} {at_ : Usize} {pr : U8} {qat : Usize}
    {ports : flows.Ports} {flow : flows.Flow}
    (hsp : flows.speaker p = ok (at_, .Here pr qat)) (hat : at_ ≠ 0#usize)
    (hpo : ∀ s : Slice U8, s.val = p.val.drop at_.val →
      flows.ports_of s (.Here pr qat) = ok (.Ok (some ports))) :
    flows.addresses_with p (some flow) ⦃ res =>
      octetsOf res.1 =
        follows (source p.val) (destination (p.val.drop at_.val)) (octetsOf flow.source.address) ∧
      octetsOf res.2 =
        follows (destination p.val) (source (p.val.drop at_.val)) (octetsOf flow.destination.address) ⦄ := by
  have hsp_post := speaker_here_spec headerLenSpec hsp
  obtain ⟨_, _, hout_up, hq_post, _, hq_up⟩ := hsp_post.quoted hat
  unfold flows.addresses_with
  obtain ⟨⟨srcA, dstA⟩, haddr_ok, hsrc_eq, hdst_eq, _, _⟩ :=
    Library.ok_of_spec (addresses_exact_spec p (upper_valid_family hout_up))
  dsimp only at hsrc_eq hdst_eq
  simp only [haddr_ok, bind_ok, uncurry_apply_pair]
  have hread_ok : ∃ old, flows.read p = ok (.Ok (some old)) ∧
      octetsOf old.source.address = destination (p.val.drop at_.val) ∧
      octetsOf old.destination.address = source (p.val.drop at_.val) := by
    unfold flows.read; simp only [hsp, bind_ok, uncurry_apply_pair]
    have hidx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) p
        { start := at_ } ⦃ s => s.val = p.val.drop at_.val ⦄ := by
      have := hq_post.q_lt; step as ⟨s, hs, _⟩; exact hs
    obtain ⟨s, hs_ok, hs_val⟩ := Library.ok_of_spec hidx
    rw [hs_ok, bind_ok]
    obtain ⟨r, hr_ok, old0, hr_eq, hold_s, hold_d⟩ :=
      Library.ok_of_spec (direct_addresses_spec (hq_up s hs_val) (hpo s hs_val))
    rw [hr_ok, hr_eq, bind_ok]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨f, hf_ok, hf_eq⟩ := RouterProofs.Flows.as_said_ok at_ old0
    have hgt : at_ > 0#usize := by
      have : at_.val ≠ 0 := fun h => hat (UScalar.eq_of_val_eq h); scalar_tac
    rw [ite_eq_left hgt] at hf_eq
    rw [hf_ok, bind_ok, hf_eq]
    exact ⟨_, rfl, (by rw [← hs_val]; exact hold_d), (by rw [← hs_val]; exact hold_s)⟩
  obtain ⟨old, hread_eq, hold_s, hold_d⟩ := hread_ok
  rw [hread_eq, bind_ok]
  step with follow_exact_spec srcA old.source flow.source as ⟨a1, ha1⟩
  step with follow_exact_spec dstA old.destination flow.destination as ⟨a2, ha2⟩
  rw [hsrc_eq, hold_s] at ha1; rw [hdst_eq, hold_d] at ha2
  exact ⟨ha1, ha2⟩

/-! ## `flows.may_say` exact semantic specification -/

/-- Exact speaker, port, IP-family, and side-port properties ensured by
`flows.may_say p flow = ok (.Ok ())`. -/
structure MaySayAt (p : Slice U8) (flow : flows.Flow) (at_ : Usize) (pr : U8) (qat : Usize)
    (ports : flows.Ports) : Prop where
  speaker_eq : flows.speaker p = ok (at_, .Here pr qat)
  ports_eq : ∀ s : Slice U8, s.val = p.val.drop at_.val →
    flows.ports_of s (.Here pr qat) = ok (.Ok (some ports))
  fam_s : ∀ s : Slice U8, s.val = p.val.drop at_.val →
    (IsV4 s.val ↔ (octetsOf (if at_ > 0#usize then turned flow else flow).source.address).length = 4)
  fam_d : ∀ s : Slice U8, s.val = p.val.drop at_.val →
    (IsV4 s.val ↔ (octetsOf (if at_ > 0#usize then turned flow else flow).destination.address).length = 4)
  side : match ports with
    | .Both _ => True
    | .Source _ => (if at_ > 0#usize then turned flow else flow).destination.port = 0#u16
    | .Destination _ => (if at_ > 0#usize then turned flow else flow).source.port = 0#u16

def MaySayExact (p : Slice U8) (flow : flows.Flow) : Prop :=
  ∃ at_ pr qat ports, MaySayAt p flow at_ pr qat ports

private theorem u8_from_ipProtocol_ok (pr : fictionet_net.address.IpProtocol) :
    ∃ v, fictionet_net.U8.Insts.CoreConvertFromIpProtocol.from pr = ok v := by
  unfold fictionet_net.U8.Insts.CoreConvertFromIpProtocol.from
  cases pr <;> exact ⟨_, rfl⟩

theorem may_say_exact_spec (p : Slice U8) (flow : flows.Flow) :
    flows.may_say p flow ⦃ r => r = .Ok () → MaySayExact p flow ⦄ := by
  unfold flows.may_say
  obtain ⟨⟨at0, u0⟩, hspk, hsp⟩ := RouterProofs.Flows.speaker_ok headerLenSpec p
  simp only [hspk, bind_ok, uncurry_apply_pair]
  have hle := hsp.at_le
  step as ⟨said, hsaid, _⟩
  have hup := hsp.said_valid said hsaid
  obtain ⟨rp, hrp_ok, hrp⟩ := Library.ok_of_spec (RouterProofs.Flows.ports_of_spec said u0 hup)
  rw [hrp_ok, bind_ok]
  cases rp with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
  | Ok opt_p =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨rd, hrd_ok, _⟩ := Library.ok_of_spec (RouterProofs.Flows.direct_spec headerLenSpec said u0 hup)
    rw [hrd_ok, bind_ok]
    cases rd with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, WP.spec_ok]
    | Ok opt_d =>
      simp only [bind_ok]
      cases opt_p with
      | none => dsimp only; rw [WP.spec_ok]; intro h; cases h
      | some ports =>
        cases opt_d with
        | none => dsimp only; rw [WP.spec_ok]; intro h; cases h
        | some old =>
          dsimp only
          obtain ⟨pr, qat, rfl, _⟩ := hrp
          obtain ⟨new, hnew_ok, hnew_eq⟩ := RouterProofs.Flows.as_said_ok at0 flow
          rw [hnew_ok, bind_ok]
          have hsaid_up : flows.upper said = ok (.Here pr qat) := by
            have hpost := speaker_here_spec headerLenSpec hspk
            by_cases hz : at0 = 0#usize
            · rw [show said = p from Effect.Common.slice_eq (by rw [hsaid, hz]; rfl)]; exact hpost.direct hz
            · obtain ⟨_, _, _, _, _, hqup⟩ := hpost.quoted hz; exact hqup said hsaid
          have hold_len : (octetsOf old.source.address).length = 4 ↔ IsV4 said.val := by
            have : said.val.length = said.length := rfl
            obtain ⟨r', hr'_ok, old', hr'_eq, hsrc', _⟩ :=
              Library.ok_of_spec (direct_addresses_spec hsaid_up hrp_ok)
            have hreq := Library.ok_inj (hrd_ok.symm.trans hr'_ok)
            rw [hr'_eq] at hreq
            have heq : old = old' := Option.some.inj (core.result.Result.Ok.inj hreq)
            rw [heq, hsrc']; unfold source
            rcases upper_valid_family hsaid_up with ⟨hv4, h20⟩ | ⟨hn4, _, h40⟩
            · rw [ite_eq_left hv4]; simp only [part, List.length_take, List.length_drop, hv4, iff_true]; omega
            · rw [ite_eq_right hn4]; simp only [part, List.length_take, List.length_drop, hn4, iff_false]; omega
          obtain ⟨i, hfi⟩ := u8_from_ipProtocol_ok old.protocol
          obtain ⟨i1, hfi1⟩ := u8_from_ipProtocol_ok new.protocol
          have hnew_t : new = if at0 > 0#usize then turned flow else flow := hnew_eq
          have hmk_ms : ∀ (hsf_s : (octetsOf new.source.address).length = (octetsOf old.source.address).length)
              (hsf_d : (octetsOf new.destination.address).length = (octetsOf old.source.address).length),
              (match ports with
                | .Both _ => True
                | .Source _ => (if at0 > 0#usize then turned flow else flow).destination.port = 0#u16
                | .Destination _ => (if at0 > 0#usize then turned flow else flow).source.port = 0#u16) →
              MaySayExact p flow := fun hsf_s hsf_d hside =>
            ⟨at0, pr, qat, ports, hspk, fun s hs => by rw [Effect.Common.slice_eq (hs.trans hsaid.symm)]; exact hrp_ok,
              fun s hs => by rw [hs, ← hsaid, ← hold_len, ← hsf_s, hnew_t],
              fun s hs => by rw [hs, ← hsaid, ← hold_len, ← hsf_d, hnew_t],
              by cases ports <;> exact hside⟩
          cases ports with
          | Both _ =>
            dsimp only; simp only [bind_ok, uncurry_apply_pair, hfi, hfi1, kinds_same_family_octets]
            split
            · rw [WP.spec_ok]; intro h; cases h
            · rename_i hbad; rw [WP.spec_ok]; intro _
              exact hmk_ms
                (by by_contra hne; rw [decide_eq_false hne] at hbad; simp at hbad)
                (by by_contra hne; rw [decide_eq_false hne] at hbad; simp at hbad) trivial
          | Source _ =>
            dsimp only; simp only [bind_ok, uncurry_apply_pair, hfi, hfi1, kinds_same_family_octets]
            split
            · rw [WP.spec_ok]; intro h; cases h
            · rename_i hbad; rw [WP.spec_ok]; intro _
              exact hmk_ms
                (by by_contra hne; rw [decide_eq_false hne] at hbad; simp at hbad)
                (by by_contra hne; rw [decide_eq_false hne] at hbad; simp at hbad)
                (by dsimp only; rw [← hnew_t]; by_contra hne
                    have : (new.destination.port != 0#u16) = true := bne_iff_ne.mpr hne
                    rw [this] at hbad; simp at hbad)
          | Destination _ =>
            dsimp only; simp only [bind_ok, uncurry_apply_pair, hfi, hfi1, kinds_same_family_octets]
            split
            · rw [WP.spec_ok]; intro h; cases h
            · rename_i hbad; rw [WP.spec_ok]; intro _
              exact hmk_ms
                (by by_contra hne; rw [decide_eq_false hne] at hbad; simp at hbad)
                (by by_contra hne; rw [decide_eq_false hne] at hbad; simp at hbad)
                (by dsimp only; rw [← hnew_t]; by_contra hne
                    have : (new.source.port != 0#u16) = true := bne_iff_ne.mpr hne
                    rw [this] at hbad; simp at hbad)

/-! ## `flows.write` -> `RouterAccept.Rewrites` -/

private theorem write_quoted_says_spec {p : Slice U8} {flow : flows.Flow} {at_ : Usize} {pr : U8}
    {qat : Usize} {ports : flows.Ports} (hms : MaySayAt p flow at_ pr qat ports)
    (hat : at_ ≠ 0#usize) (hmax : p.length + 18 ≤ Usize.max) :
    (do
      let (src, dst) ← flows.addresses_with p (some flow)
      let (quoted, back) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) p { start := at_ }
      let before ← flows.sum quoted
      let (r1, quoted1) ← flows.write_direct quoted (.Here pr qat) (turned flow)
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | .Continue _ =>
        let after ← flows.sum quoted1
        let cs ← at_ - 6#usize
        let p1 := back quoted1
        let p2 ← flows.amend p1 cs before after
        let ((before1, after1), p3) ← flows.write_addresses p2 src dst
        let i ← Slice.index_usize p3 0#usize
        let i1 ← i >>> 4#i32
        if i1 = 6#u8 then
          let p4 ← flows.amend p3 cs before1 after1
          ok (core.result.Result.Ok (), p4)
        else ok (core.result.Result.Ok (), p3)
      | .Break residual =>
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame rules.Refusal) residual
        let p1 := back quoted1
        ok (r2, p1)) ⦃ res =>
      res.2.length = p.length ∧ res.1 = .Ok () ∧ SaysOfQuote flow p.val res.2.val ⦄ := by
  have : p.val.length = p.length := rfl
  have hgt : at_ > 0#usize := by
    have : at_.val ≠ 0 := fun h => hat (UScalar.eq_of_val_eq h); scalar_tac
  have hsp_post := speaker_here_spec headerLenSpec hms.speaker_eq
  obtain ⟨outerPr, outerStart, hout_up, hq_post, hveq, hq_up⟩ := hsp_post.quoted hat
  have hout_u := upper_here_spec headerLenSpec hout_up
  have hout_ge := upper_here_header_ge headerLenSpec hout_up
  have hat_lt := hq_post.q_lt
  have hat_eq := hq_post.q_eq
  have hout_min : if IsV4 p.val then 20 ≤ outerStart.val else 40 ≤ outerStart.val := by
    by_cases hv4 : IsV4 p.val <;> [rw [ite_eq_left hv4]; rw [ite_eq_right hv4]]
    · exact hout_ge.1 hv4
    · exact hout_ge.2 hv4
  have h20_os : 20 ≤ outerStart.val := by
    by_cases hv4 : IsV4 p.val <;> simp only [hv4, ↓reduceIte] at hout_min <;> omega
  apply spec_bind (addresses_with_quoted_spec (flow := flow) hms.speaker_eq hat hms.ports_eq)
  rintro ⟨awSrc, awDst⟩ ⟨haw_src, haw_dst⟩; dsimp only at haw_src haw_dst ⊢
  step as ⟨quoted, back, hq_val, hq_len, hback⟩
  have : quoted.val.length = quoted.length := rfl
  step with sum_val_spec quoted as ⟨before, hbefore⟩
  have hfs := hms.fam_s quoted hq_val; rw [ite_eq_left hgt] at hfs
  have hfd := hms.fam_d quoted hq_val; rw [ite_eq_left hgt] at hfd
  apply spec_bind
    (write_direct_says_spec headerLenSpec quoted pr qat ports (turned flow)
      (hq_up quoted hq_val) (hms.ports_eq quoted hq_val) (by omega) hfs hfd
      (by have hs := hms.side
          cases ports with
          | Both _ => trivial
          | Source _ => dsimp only at hs; rw [ite_eq_left hgt] at hs; exact hs
          | Destination _ => dsimp only at hs; rw [ite_eq_left hgt] at hs; exact hs))
  rintro ⟨r1, quoted1⟩ ⟨hr1, hsays⟩; dsimp only at hr1 hsays ⊢
  rw [hr1]; simp only [core.result.Result.Insts.CoreOpsTry.branch]
  have : quoted1.val.length = quoted1.length := rfl
  have hq1_len : quoted1.length = quoted.length := by
    obtain ⟨_, _, _, _, _, _, _, _, hr⟩ := hsays; exact hr.length
  step with sum_val_spec quoted1 as ⟨after, hafter⟩
  step as ⟨cs, hcs_val⟩
  have hcs_eq : cs.val = outerStart.val + 2 := by scalar_tac
  have hcs_at : checksumAt outerPr.val outerStart.val = cs.val := by
    have herr := hq_post.is_error; unfold checksumAt
    by_cases hv4 : IsV4 p.val
    · rw [ite_eq_left hv4] at herr
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    · rw [ite_eq_right hv4] at herr
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  have hp1_val : (back quoted1).val = p.val.take at_.val ++ quoted1.val := by
    rw [hback quoted1, list_setSlice_eq p.val quoted1.val at_.val (by omega),
      show at_.val + quoted1.val.length = p.val.length by omega, List.drop_length, List.append_nil]
  have hp1_len : (back quoted1).length = p.length := by
    show (back quoted1).val.length = p.val.length
    rw [hp1_val, List.length_append, List.length_take_of_le (by omega)]; omega
  have : (back quoted1).val.length = (back quoted1).length := rfl
  have hp1_pre : ∀ i < at_.val, byte (back quoted1).val i = byte p.val i := fun i hi => by
    rw [byte_eq_getElem (back quoted1).val i (by omega), byte_eq_getElem p.val i (by omega)]
    congr 1; simp only [hp1_val]
    rw [List.getElem_append_left (by rw [List.length_take_of_le (by omega)]; omega), List.getElem_take]
  have hp1_drop_at : (back quoted1).val.drop at_.val = quoted1.val := by
    have htk : (p.val.take at_.val).length = at_.val := List.length_take_of_le (by omega)
    rw [hp1_val, List.drop_left' htk]
  have hp1_drop_os : (back quoted1).val.drop outerStart.val =
      part p.val outerStart.val 8 ++ quoted1.val := by
    rw [hp1_val, List.drop_append,
      show outerStart.val - (p.val.take at_.val).length = 0 by rw [List.length_take_of_le (by omega)]; omega,
      List.drop_zero]
    have : (p.val.take at_.val).drop outerStart.val = part p.val outerStart.val 8 := by
      unfold part; rw [List.drop_take]; congr 1; omega
    rw [this]
  have hp_drop_os : p.val.drop outerStart.val = part p.val outerStart.val 8 ++ quoted.val := by
    rw [hq_val, ← List.take_append_drop 8 (p.val.drop outerStart.val), List.drop_drop]
    unfold part; rw [show outerStart.val + 8 = at_.val by omega]
  obtain ⟨p2, hp2_ok, hp2_len, hp2_same, _⟩ :=
    Library.ok_of_spec (amend_exact_spec (back quoted1) cs before after (by omega))
  have : p2.val.length = p2.length := rfl
  rw [hp2_ok, bind_ok]
  have hp2_drop_sum : SameSum (p.val.drop outerStart.val) (p2.val.drop outerStart.val) := by
    have hpart8 : (part p.val outerStart.val 8).length % 2 = 0 := by
      simp only [part, List.length_take, List.length_drop]; omega
    have hs0 : Wire.onesSum (p.val.drop outerStart.val) % 65535 =
        (Wire.onesSum (part p.val outerStart.val 8) + before.val) % 65535 := by
      rw [hp_drop_os, onesSum_append_mod _ _ hpart8, hbefore]
    have hs1 : Wire.onesSum ((back quoted1).val.drop outerStart.val) % 65535 =
        (Wire.onesSum (part p.val outerStart.val 8) + after.val) % 65535 := by
      rw [hp1_drop_os, onesSum_append_mod _ _ hpart8, hafter]
    have ham := amend_drop_onesSum hout_u.at_even (by omega) (by have := hout_u.at_even; omega)
      (by omega) hp2_ok
    unfold SameSum; omega
  have hp2_pre : ∀ i < outerStart.val, byte p2.val i = byte p.val i := fun i hi =>
    (hp2_same i (by omega) (by omega) (by omega)).trans (hp1_pre i (by omega))
  have ⟨hp2_v4, hp2_src, hp2_dst, hp2_hl⟩ :=
    addrs_eq_of_ge_start (hp2_len.trans hp1_len) hout_min hout_u.at_le hp2_pre
  have hp2_drop_at : p2.val.drop at_.val = quoted1.val := by
    rw [← hp1_drop_at]
    exact drop_eq_of_bytes_eq hp2_len (fun i hi hge => hp2_same i (by omega) (by omega) (by omega))
  have haw_fam : (IsV4 p.val → (octetsOf awSrc).length = 4 ∧ (octetsOf awDst).length = 4) ∧
      (¬ IsV4 p.val → (octetsOf awSrc).length = 16 ∧ (octetsOf awDst).length = 16) := by
    have hfl_len : ∀ a b c : Octets, (a.length = 4 ∧ c.length = 4 → (follows a b c).length = 4) ∧
        (a.length = 16 ∧ c.length = 16 → (follows a b c).length = 16) := fun a b c => by
      unfold follows; split <;> exact ⟨fun h => by omega, fun h => by omega⟩
    have hsd_len : (IsV4 p.val → (source p.val).length = 4 ∧ (destination p.val).length = 4) ∧
        (¬ IsV4 p.val → (source p.val).length = 16 ∧ (destination p.val).length = 16) := by
      constructor
      · intro hv4; unfold source destination
        simp only [hv4, ↓reduceIte, part, List.length_take, List.length_drop] at hout_min ⊢; omega
      · intro hn4; unfold source destination
        simp only [hn4, ↓reduceIte, part, List.length_take, List.length_drop] at hout_min ⊢; omega
    have hq_v4 : IsV4 p.val ↔ IsV4 quoted.val := by rw [hq_val]; exact hveq
    have hfs' : IsV4 p.val ↔ (octetsOf flow.destination.address).length = 4 := hq_v4.trans hfs
    have hfd' : IsV4 p.val ↔ (octetsOf flow.source.address).length = 4 := hq_v4.trans hfd
    have h16_of : ∀ a : fictionet_core.addresses.Address, (octetsOf a).length ≠ 4 → (octetsOf a).length = 16 :=
      fun a hne => (octetsOf_len_eq a).elim (fun h4 => absurd h4 hne) id
    rw [haw_src, haw_dst]
    exact ⟨fun hv4 => ⟨(hfl_len _ _ _).1 ⟨(hsd_len.1 hv4).1, hfd'.mp hv4⟩,
        (hfl_len _ _ _).1 ⟨(hsd_len.1 hv4).2, hfs'.mp hv4⟩⟩,
      fun hn4 => ⟨(hfl_len _ _ _).2 ⟨(hsd_len.2 hn4).1, h16_of _ (mt hfd'.mpr hn4)⟩,
        (hfl_len _ _ _).2 ⟨(hsd_len.2 hn4).2, h16_of _ (mt hfs'.mpr hn4)⟩⟩⟩
  apply spec_bind
    (write_addresses_exact_spec p2 awSrc awDst
      (fun hv4 => ⟨by have := hout_ge.1 (hp2_v4.mp hv4); have := hout_u.at_le; omega, haw_fam.1 (hp2_v4.mp hv4)⟩)
      (fun hn4 => ⟨by have := hout_ge.2 (mt hp2_v4.mpr hn4); have := hout_u.at_le; omega, haw_fam.2 (mt hp2_v4.mpr hn4)⟩))
  rintro ⟨⟨before1, after1⟩, p3⟩ hwa
  dsimp only at hwa ⊢
  have : p3.val.length = p3.length := rfl
  have hp3_len : p3.length = p.length := hwa.length.trans (hp2_len.trans hp1_len)
  have hp3_drop_os : p3.val.drop outerStart.val = p2.val.drop outerStart.val :=
    drop_eq_of_bytes_eq hwa.length fun i hi hge => hwa.same i (by omega) (by
      rw [ite_isV4 hp2_v4]; by_cases hv4 : IsV4 p.val <;> simp only [hv4, ↓reduceIte] at hout_min ⊢ <;> omega)
  have hp3_drop_at : p3.val.drop at_.val = quoted1.val := by
    rw [← hp2_drop_at]
    exact drop_eq_of_bytes_eq hwa.length fun i hi hge => hwa.same i (by omega) (by
      rw [ite_isV4 hp2_v4]; by_cases hv4 : IsV4 p.val <;> simp only [hv4, ↓reduceIte] at hout_min ⊢ <;> omega)
  have hp3_same_outer : ∀ i < p.length, ¬ (outerStart.val + 8 ≤ i) →
      ¬ (if IsV4 p.val then 10 ≤ i ∧ i < 20 else 8 ≤ i ∧ i < 40) →
      i ≠ cs.val → i ≠ cs.val + 1 → byte p3.val i = byte p.val i := fun i hi hlt hout hc0 hc1 =>
    (hwa.same i (by omega) (by rw [ite_isV4 hp2_v4]; exact hout)).trans
      ((hp2_same i (by omega) hc0 hc1).trans (hp1_pre i (by omega)))
  have hcond_cs : checksumAt outerPr.val outerStart.val + 2 ≤ p.length ∧
      ¬ (outerPr.val = 17 ∧ pair p.val (checksumAt outerPr.val outerStart.val) = 0) := by
    have herr := hq_post.is_error; refine ⟨(by omega), fun ⟨h17, _⟩ => ?_⟩
    by_cases hv4 : IsV4 p.val
    · rw [ite_eq_left hv4] at herr; omega
    · rw [ite_eq_right hv4] at herr; omega
  have hb0_3 : byte p3.val 0 = byte p.val 0 :=
    hp3_same_outer 0 (by omega) (by omega) (by split <;> omega) (by omega) (by omega)
  step as ⟨b0, hb0⟩
  step as ⟨ver, hver, _⟩
  have hver_val : ver.val = byte p.val 0 / 16 := by
    rw [← hb0_3, hver, hb0, Nat.shiftRight_eq_div_pow, byte_eq_getElem p3.val 0 (by omega)]
  by_cases hv6 : ver = 6#u8
  · rw [ite_eq_left hv6]
    have hnot4 : ¬ IsV4 p.val := by
      have : ver.val = 6 := by rw [hv6]; rfl
      unfold IsV4; omega
    have hpr58 : outerPr.val = 58 := by have := hq_post.is_error; rw [ite_eq_right hnot4] at this; exact this.1
    obtain ⟨p4, hp4_ok, hp4_len, hp4_same, _⟩ :=
      Library.ok_of_spec (amend_exact_spec p3 cs before1 after1 (by omega))
    have : p4.val.length = p4.length := rfl
    rw [hp4_ok, bind_ok, WP.spec_ok]
    have ⟨_, hsrc34, hdst34, _⟩ := addrs_eq_of_ge_start (k := cs.val) hp4_len
      (by rw [ite_isV4 (hwa.is_v4.trans hp2_v4), ite_eq_right hnot4]; have := hout_ge.2 hnot4; omega)
      (by omega) (fun i hi => hp4_same i (by omega) (by omega) (by omega))
    have hp4_drop_at : p4.val.drop (outerStart.val + 8) = quoted1.val := by
      rw [← hat_eq, ← hp3_drop_at]
      exact drop_eq_of_bytes_eq hp4_len (fun i hi hge => hp4_same i (by omega) (by omega) (by omega))
    refine ⟨hp4_len.trans hp3_len, rfl, outerPr.val, outerStart.val, hq_post.upper_eq, hq_post.is_error,
      (by rw [hp4_drop_at, ← hat_eq, ← hq_val]; exact hsays),
      hp4_len.trans hp3_len, hsrc34.trans (hwa.source_eq.trans (by rw [haw_src, hat_eq])),
      hdst34.trans (hwa.dest_eq.trans (by rw [haw_dst, hat_eq])),
      fun i hi hlt hout hc0 hc1 =>
        (hp4_same i (by omega) (by omega) (by omega)).trans (hp3_same_outer i hi hlt hout (by omega) (by omega)),
      fun hv4 => absurd hv4 hnot4, ?_⟩
    rw [ite_eq_left hcond_cs]
    have hne1 : outerPr.val ≠ 1 := by omega
    unfold covered
    simp only [hne1, ↓reduceIte, hsrc34.trans hwa.source_eq, hdst34.trans hwa.dest_eq]
    have hsd_even := source_dst_len_even (p := p.val) (by rw [ite_eq_right hnot4]; have := hout_ge.2 hnot4; have := hout_u.at_le; omega)
    have hsd4_even : (octetsOf awSrc ++ octetsOf awDst).length % 2 = 0 := by
      have h1 := octetsOf_len_eq awSrc; have h2 := octetsOf_len_eq awDst
      simp only [List.length_append]; omega
    apply sameSum_of_append hsd_even hsd4_even
    have ham4 := amend_drop_onesSum hout_u.at_even (by omega) (by have := hout_u.at_even; omega)
      (by omega) hp4_ok
    have hb1 : before1.val = Wire.onesSum (source p.val ++ destination p.val) := by
      rw [hwa.old_eq, hp2_src, hp2_dst]
    rw [hp3_drop_os, hb1, hwa.new_eq] at ham4
    unfold SameSum at hp2_drop_sum; omega
  · rw [ite_eq_right hv6, WP.spec_ok]
    have hv4 : IsV4 p.val := by
      rcases hout_u.version with ⟨h4, _⟩ | ⟨_, h6, _⟩
      · exact h4
      · exfalso; exact hv6 (UScalar.eq_of_val_eq (by rw [hver_val, h6]; rfl))
    have hpr1 : outerPr.val = 1 := by have := hq_post.is_error; rw [ite_eq_left hv4] at this; exact this.1
    refine ⟨hp3_len, rfl, outerPr.val, outerStart.val, hq_post.upper_eq, hq_post.is_error,
      (by rw [← hat_eq, hp3_drop_at, ← hq_val]; exact hsays),
      hp3_len, hwa.source_eq.trans (by rw [haw_src, hat_eq]),
      hwa.dest_eq.trans (by rw [haw_dst, hat_eq]),
      fun i hi hlt hout hc0 hc1 => hp3_same_outer i hi hlt hout (by omega) (by omega),
      ?_, ?_⟩
    · intro _
      rcases hout_u.version with ⟨_, _, hat_hl, _, _⟩ | ⟨hn4, _, _, _⟩
      · have htk : p2.val.take (headerLength p.val) = p.val.take (headerLength p.val) :=
          take_eq_of_bytes_eq (hp2_len.trans hp1_len) (by have := hout_u.at_le; omega)
            (fun i hi => hp2_pre i (by omega))
        have hhs := hwa.header_sum (hp2_v4.mpr hv4) (by rw [hp2_hl, ← hat_hl]; exact hout_ge.1 hv4)
          (by rw [hp2_hl, ← hat_hl]; have := hout_u.at_le; omega)
        rw [hp2_hl, htk] at hhs; exact hhs
      · exact absurd hv4 hn4
    · rw [ite_eq_left hcond_cs]; unfold covered
      simp only [hpr1, ↓reduceIte, List.nil_append, hp3_drop_os]; exact hp2_drop_sum

theorem write_rewrites_spec (p : Slice U8) (flow : flows.Flow)
    (hmax : p.length + 18 ≤ Usize.max) :
    flows.write p flow ⦃ res =>
      res.2.length = p.length ∧
      (res.1 = .Ok () → Rewrites p.val (some flow) res.2.val) ∧
      (res.1 ≠ .Ok () → res.2 = p) ⦄ := by
  unfold flows.write
  step with may_say_exact_spec p flow as ⟨rm, hrm⟩
  cases rm with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
  | Ok u =>
    cases u
    rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; dsimp only
    obtain ⟨at_, pr, qat, ports, hms⟩ := hrm rfl
    simp only [hms.speaker_eq, bind_ok, uncurry_apply_pair]
    obtain ⟨new, hnew_ok, hnew_eq⟩ := RouterProofs.Flows.as_said_ok at_ flow
    rw [hnew_ok, bind_ok]
    by_cases hat0 : at_ = 0#usize
    · rw [ite_eq_left hat0]
      have hnot_gt : ¬ (at_ > 0#usize) := by rw [hat0]; decide
      have hnew_fl : new = flow := by rw [hnew_eq, ite_eq_right hnot_gt]
      rw [hnew_fl]
      have hdrop0 : p.val = p.val.drop at_.val := by rw [hat0]; rfl
      have hfs := hms.fam_s p hdrop0; rw [ite_eq_right hnot_gt] at hfs
      have hfd := hms.fam_d p hdrop0; rw [ite_eq_right hnot_gt] at hfd
      have hup := (speaker_here_spec headerLenSpec hms.speaker_eq).direct hat0
      apply WP.spec_mono (write_direct_says_spec headerLenSpec p pr qat ports flow hup
        (hms.ports_eq p hdrop0) hmax hfs hfd
        (by have hs := hms.side
            cases ports with
            | Both _ => trivial
            | Source _ => dsimp only at hs; rw [ite_eq_right hnot_gt] at hs; exact hs
            | Destination _ => dsimp only at hs; rw [ite_eq_right hnot_gt] at hs; exact hs))
      intro res ⟨hr1, hsays⟩
      have hlen_res : res.2.length = p.length := by
        obtain ⟨_, _, _, _, _, _, _, _, hre⟩ := hsays; exact hre.length
      exact ⟨hlen_res, fun _ => Or.inl hsays, fun hne => absurd hr1 hne⟩
    · rw [ite_eq_right hat0]
      have hgt : at_ > 0#usize := by
        have : at_.val ≠ 0 := fun h => hat0 (UScalar.eq_of_val_eq h); scalar_tac
      have hnew_t : new = turned flow := by rw [hnew_eq, ite_eq_left hgt]; rfl
      rw [hnew_t]
      apply WP.spec_mono (write_quoted_says_spec hms hat0 hmax)
      intro res ⟨hlen, hr1, hsoq⟩
      exact ⟨hlen, fun _ => Or.inr hsoq, fun hne => absurd hr1 hne⟩

/-! ## Header framing and `RouterAccept.Whole` preservation -/

private theorem holds_of_sameSum_v4 {a b : Octets} (h4 : byte b 0 / 16 = 4) (h2 : 2 ≤ b.length)
    (ha : Holds a) (hss : SameSum a b) : Holds b := by
  unfold Holds at ha ⊢; unfold SameSum at hss
  rw [ha] at hss
  have hmod : Wire.onesSum b % 65535 = 0 := by omega
  have hlt : Wire.onesSum b < 65536 := Wire.foldCarries_lt _
  have hpos : 0 < (Wire.words16 b).sum := by
    cases hb : b with
    | nil => rw [hb] at h2; simp at h2
    | cons x0 t =>
      cases ht : t with
      | nil => rw [hb, ht] at h2; simp at h2
      | cons x1 rest =>
        have hx0 : x0.val / 16 = 4 := by
          rw [hb] at h4; simp only [byte, List.getD_cons_zero] at h4; exact h4
        unfold Wire.words16; simp only [List.sum_cons]; omega
  unfold Wire.onesSum at hmod hlt ⊢
  rw [Wire.foldCarries_eq] at hmod hlt ⊢
  rw [ite_eq_right (by omega : (Wire.words16 b).sum ≠ 0)] at hmod hlt ⊢
  omega

private theorem chainUpperBy_ge (past : Bool) :
    ∀ (l : List UInt8) (nh pos pr at_ : Nat),
      FictionetSpec.Ip.chainUpperBy past nh pos l = some (pr, at_) → pos ≤ at_ := by
  suffices ∀ (n : Nat) (l : List UInt8) (nh pos pr at_ : Nat),
      l.length = n →
      FictionetSpec.Ip.chainUpperBy past nh pos l = some (pr, at_) → pos ≤ at_ from
    fun l nh pos pr at_ h => this l.length l nh pos pr at_ rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l nh pos pr at_ hlen h
    rw [FictionetSpec.Ip.chainUpperBy.eq_def] at h
    split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · have hexp := FictionetSpec.Ip.extSize_pos nh (FictionetSpec.Ip.byteAt l 1)
                have hge := ih (l.drop (FictionetSpec.Ip.extSize nh (FictionetSpec.Ip.byteAt l 1))).length
                  (by simp only [List.length_drop]; omega) _ _ _ _ _ rfl h
                omega
              · cases h
      · cases h; exact Nat.le_refl _

theorem readdressed_preserves_framing {pr start : Nat} {free : Nat → Prop} {src dst p out : Octets}
    (hre : Readdressed pr start free src dst p out)
    (hfree : ∀ i, free i → start ≤ i) (hwhole : Whole p)
    (hstart : if IsV4 p then start = headerLength p else 40 ≤ start) :
    out.length = p.length ∧
    (IsV4 out ↔ IsV4 p) ∧
    headerLength out = headerLength p ∧
    Whole out ∧
    (if IsV4 p then byte out 8 = byte p 8 else byte out 7 = byte p 7) ∧
    (IsV4 p → byte out 9 = byte p 9 ∧ pair out 6 = pair p 6 ∧
      part out 20 (headerLength out - 20) = part p 20 (headerLength p - 20) ∧
      (Holds (p.take (headerLength p)) → Holds (out.take (headerLength out)))) ∧
    (¬ IsV4 p → byte out 0 = byte p 0 ∧ byte out 6 = byte p 6) := by
  have hcs_ge : start + 2 ≤ checksumAt pr start := by
    unfold checksumAt; split <;> [omega; split <;> omega]
  unfold Whole at hwhole
  by_cases hv4 : IsV4 p
  · rw [ite_eq_left hv4] at hwhole hstart
    have hpre : ∀ i < headerLength p, ¬ (10 ≤ i ∧ i < 20) → byte out i = byte p i := fun i hi hout =>
      hre.same i (by omega) (fun hf => by have := hfree i hf; omega)
        (by rw [ite_eq_left hv4]; exact hout) (by omega) (by omega)
    have hb0 : byte out 0 = byte p 0 := hpre 0 (by omega) (by omega)
    have hv4o : IsV4 out := by unfold IsV4; rw [hb0]; exact hv4
    have hhlo : headerLength out = headerLength p := by
      unfold headerLength; rw [ite_eq_left hv4o, ite_eq_left hv4, hb0]
    have hp2 : pair out 2 = pair p 2 :=
      pair_eq_of_bytes_eq hre.length (fun _ => hpre 2 (by omega) (by omega))
        (fun _ => hpre 3 (by omega) (by omega))
    have hp6 : pair out 6 = pair p 6 :=
      pair_eq_of_bytes_eq hre.length (fun _ => hpre 6 (by omega) (by omega))
        (fun _ => hpre 7 (by omega) (by omega))
    refine ⟨hre.length, ⟨fun _ => hv4, fun _ => hv4o⟩, hhlo, ?_,
      by rw [ite_eq_left hv4]; exact hpre 8 (by omega) (by omega), ?_, fun h => absurd hv4 h⟩
    · unfold Whole; rw [ite_eq_left hv4o, hhlo, hp2, hre.length]; exact hwhole
    · intro _
      have hlen_eq : out.length = p.length := hre.length
      refine ⟨hpre 9 (by omega) (by omega), hp6, ?_, ?_⟩
      · rw [hhlo]
        exact part_eq_of_bytes_eq hre.length (by omega) (fun k hk1 hk2 => hpre k (by omega) (by omega))
      · intro hholds
        rw [hhlo]
        apply holds_of_sameSum_v4 _ (by simp only [List.length_take]; omega) hholds (hre.header hv4)
        rw [byte_eq_getElem (out.take (headerLength p)) 0 (by simp only [List.length_take]; omega),
          List.getElem_take, ← byte_eq_getElem out 0 (by omega), hb0]
        exact hv4
  · rw [ite_eq_right hv4] at hwhole hstart
    have hpre : ∀ i < 8, byte out i = byte p i := fun i hi =>
      hre.same i (by omega) (fun hf => by have := hfree i hf; omega)
        (by rw [ite_eq_right hv4]; omega) (by omega) (by omega)
    have hb0 : byte out 0 = byte p 0 := hpre 0 (by omega)
    have hn4o : ¬ IsV4 out := by unfold IsV4; rw [hb0]; exact hv4
    have hhlo : headerLength out = headerLength p := by
      unfold headerLength; rw [ite_eq_right hn4o, ite_eq_right hv4]
    have hp4 : pair out 4 = pair p 4 :=
      pair_eq_of_bytes_eq hre.length (fun _ => hpre 4 (by omega)) (fun _ => hpre 5 (by omega))
    refine ⟨hre.length, ⟨fun h => absurd h hn4o, fun h => absurd h hv4⟩, hhlo, ?_,
      by rw [ite_eq_right hv4]; exact hpre 7 (by omega), fun h => absurd h hv4,
      fun _ => ⟨hb0, hpre 6 (by omega)⟩⟩
    unfold Whole; rw [ite_eq_right hn4o, hb0, hp4, hre.length]; exact hwhole

private theorem upper_start_spec {p : Octets} {pr start : Nat}
    (hup : RouterAccept.upper p = some (pr, start)) :
    if IsV4 p then start = headerLength p else 40 ≤ start := by
  unfold RouterAccept.upper at hup
  by_cases hv4 : IsV4 p
  · rw [ite_eq_left hv4] at hup ⊢
    split at hup
    · exact (Prod.mk.inj (Option.some.inj hup)).2.symm
    · cases hup
  · rw [ite_eq_right hv4] at hup ⊢
    exact chainUpperBy_ge true _ (byte p 6) 40 pr start hup

theorem rewrites_preserves_framing {p out : Octets} {flow : Option flows.Flow}
    (hwhole : Whole p) (hrew : Rewrites p flow out) :
    out.length = p.length ∧
    (IsV4 out ↔ IsV4 p) ∧
    headerLength out = headerLength p ∧
    Whole out ∧
    (if IsV4 p then byte out 8 = byte p 8 else byte out 7 = byte p 7) ∧
    (IsV4 p → byte out 9 = byte p 9 ∧ pair out 6 = pair p 6 ∧
      part out 20 (headerLength out - 20) = part p 20 (headerLength p - 20) ∧
      (Holds (p.take (headerLength p)) → Holds (out.take (headerLength out)))) ∧
    (¬ IsV4 p → byte out 0 = byte p 0 ∧ byte out 6 = byte p 6) := by
  cases flow with
  | none =>
    cases hrew
    exact ⟨rfl, Iff.rfl, rfl, hwhole, (by split <;> rfl), fun _ => ⟨rfl, rfl, rfl, id⟩, fun _ => ⟨rfl, rfl⟩⟩
  | some fl =>
    rcases hrew with ⟨pr, start, src, dst, hup, hpa, _, _, hre⟩ | ⟨pr, start, hup, _, _, hre⟩
    · refine readdressed_preserves_framing hre ?_ hwhole (upper_start_spec hup)
      intro i ⟨a, ha, hia⟩
      cases hpa with
      | both hup' _ =>
        have ⟨_, hst⟩ := Prod.mk.inj (Option.some.inj (hup.symm.trans hup'))
        simp only [Option.some.injEq] at ha; omega
      | request hup' _ =>
        have ⟨_, hst⟩ := Prod.mk.inj (Option.some.inj (hup.symm.trans hup'))
        simp only [Option.some.injEq, reduceCtorEq, or_false] at ha; omega
      | reply hup' _ =>
        have ⟨_, hst⟩ := Prod.mk.inj (Option.some.inj (hup.symm.trans hup'))
        simp only [Option.some.injEq, reduceCtorEq, false_or] at ha; omega
    · exact readdressed_preserves_framing hre (fun _ h => by omega) hwhole (upper_start_spec hup)

end RouterProofs.Contained.Flows
