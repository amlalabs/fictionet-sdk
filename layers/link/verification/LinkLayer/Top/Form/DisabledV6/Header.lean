import LinkLayer.Top.Form.EventSetting
import LinkLayer.Top.Form.DisabledV6.Calls

/-! # `header` on Ethernet under MTU 1280 -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerArp LinkLayerTop LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkLayerForm

private theorem destination_slot_v4_withMtu_cfg (mtu : U32) (s : ArrayLink) (a : Std.Array U8 4#usize) :
    Link.destination_slot Mem (withMtu mtu s) (.V4 a) = Link.destination_slot Mem s (.V4 a) := rfl

private theorem destination_v4_withMtu_cfg (mtu : U32) (s : ArrayLink) (a : Std.Array U8 4#usize) :
    Link.destination Mem (withMtu mtu s) (.V4 a) = Link.destination Mem s (.V4 a) := rfl

private theorem destination_for_send_v4_withMtu_cfg (mtu : U32) (s : ArrayLink) (a : Std.Array U8 4#usize) :
    ∀ o s_sh, Link.destination_for_send Mem (withMtu mtu s) (.V4 a) = ok (o, s_sh) →
      Link.destination_for_send Mem s (.V4 a) = ok (o, { s with neighbour_hint := s_sh.neighbour_hint }) := by
  intro o s_sh h
  unfold Link.destination_for_send at h ⊢
  rw [destination_slot_v4_withMtu_cfg] at h
  obtain ⟨dst, slot, hslot, h⟩ := bind_pair_ok_elim h
  rw [hslot, Std.bind_ok]
  simp only [uncurry_apply_pair] at h ⊢
  by_cases hne : (slot != core.num.Usize.MAX) = true
  · rw [ite_eq_left hne] at h ⊢
    obtain ⟨s1_sh, hrem_sh, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    unfold Link.remember_neighbour at hrem_sh ⊢
    simp only [withMtu, array_as_ref_eq, Std.bind_ok] at hrem_sh ⊢
    obtain ⟨nb, hnb, hrem_sh⟩ := bind_ok_elim hrem_sh
    rw [hnb, Std.bind_ok]; rw [ok.injEq] at hrem_sh; subst hrem_sh; rw [Std.bind_ok]
  · rw [ite_eq_right hne] at h ⊢
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

private theorem disabledV6EthConfigRel_header_answer {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (rq : fictionet_interface_packets.Frame U32) (hrel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ o, LinkEffect.headerAnswer Mem s rq = ok o ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        hd.least.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          out.length - hd.len.val = rq.bytes.val →
          ∃ s' out' es, linkLayer.wrap s now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            (Machines.Calls.pad hd.least.val out'.val).length ≤ max 60 (14 + c₀.station.deviceMtu) ∧
            DisabledV6EthConfigRel c₀ s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) l es
              ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
            ∀ e ∈ es, ¬ e.IsSetting) ∧
        ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool), ∃ g,
            Machines.Calls.headerRefusal linkLayer s hd.len selected f = ok g ∧ ∀ now : U64,
          ∃ es, DisabledV6EthConfigRel c₀ s (l ++ es)
              (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) l es
              ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
            ∀ e ∈ es, ¬ e.IsSetting) ∧
      (o = .Later → ∀ (now : U64) s', linkLayer.want s now rq = ok s' →
        ((∃ s₀, linkLayer.prepare s₀ now = ok (none, s)) ∨ LinkEffect.headerAnswer Mem s' rq = ok .Later) →
        Machines.Calls.Busy linkTakes s' now ∧
        ∀ s'', linkLayer.prepare s' now = ok (none, s'') →
          ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
      (∀ f, o = .Never f → ∀ now : U64, ∃ es,
        DisabledV6EthConfigRel c₀ s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        ∀ e ∈ es, ¬ e.IsSetting) := by
  obtain ⟨cs, body⟩ := hrel
  let c := effectiveConfig c₀ cs
  let q := cs.state
  have inv : DisabledV6EthInv c s q := body.inv
  have h14 : HEADER.val = 14 := by simp [HEADER]
  have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
  have hnever_emit : ∀ (f : fictionet_interface_datagrams.SendRefusal)
      (href : _root_.Link.Calls.SendRefusable c q (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f))
      (now : U64),
      ∃ es, DisabledV6EthConfigRel c₀ s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        ∀ e ∈ es, ¬ e.IsSetting := by
    intro f href now
    let ev := _root_.Link.Calls.Ev.sendRefused (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)
    have hst : _root_.Link.Calls.Step c q ev q := ⟨href, rfl⟩
    have body' := body.extend_normal (runs_single hst) (xs := [.above (.request rq), .up (.never f)])
      rfl (by cases rq.next_hop <;> rfl) (.cons (by cases f <;> rfl) .nil) .nil inv
    exact ⟨[.normal ev], ⟨{ cs with state := q }, body'⟩,
      (fun e he t' ht' => by simp at he; subst he; cases ht'),
      disabledV6EthConfig_onTime body'.runs body'.inv _ _, linkConfigKept_logs_no_setting body.kept body'.kept (by simp) (by simp)⟩
  cases hhop : rq.next_hop with
  | V6 a =>
    have hdis : LinkEffect.v6DisabledHop s rq.next_hop :=
      ⟨⟨a, hhop⟩, by change s.device_mtu.val < nd.MIN_LINK_MTU.val; simp [nd.MIN_LINK_MTU]; exact inv.device_mtu_lt⟩
    have ho : LinkEffect.headerAnswer Mem s rq = ok (.Never .LocalNetwork) :=
      (LinkEffect.header_effect Mem s rq _).mpr (.disabledV6 hdis)
    refine ⟨.Never .LocalNetwork, ho, (fun _ hc => by cases hc), (fun hc => by cases hc), fun f hf now => ?_⟩
    cases hf
    exact hnever_emit .LocalNetwork (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [readAddress, hhop, a.property], inv.q_ipv6_disabled⟩))) now
  | V4 a =>
    have hnot_dis : ¬ LinkEffect.v6DisabledHop s rq.next_hop := by
      rintro ⟨⟨_, h'⟩, -⟩; rw [hhop] at h'; cases h'
    by_cases hbig : rq.bytes > s.device_mtu
    · have ho : LinkEffect.headerAnswer Mem s rq = ok (.Never (.TooLarge (LinkEffect.sendMtu s rq.next_hop))) :=
        (LinkEffect.header_effect Mem s rq _).mpr (.tooLarge hnot_dis (by rw [hhop]; exact hbig))
      refine ⟨.Never (.TooLarge (LinkEffect.sendMtu s rq.next_hop)), ho, (fun _ hc => by cases hc), (fun hc => by cases hc), fun f hf now => ?_⟩
      cases hf
      have hgt : c.deviceMtu < rq.bytes.val := by rw [inv.device_mtu_eq]; exact hbig
      exact hnever_emit (.TooLarge (LinkEffect.sendMtu s rq.next_hop)) (Or.inl ⟨rfl, Or.inl ⟨by simp [readAddress, hhop, a.property], hgt⟩⟩) now
    · have hle_mtu : rq.bytes.val ≤ s.device_mtu.val := Nat.not_lt.mp hbig
      have hnot_big_sh : ¬ rq.bytes > LinkEffect.sendMtu (shadowLink s) rq.next_hop := by
        rw [hhop]; intro hgt; have : 1500 < rq.bytes.val := hgt; have := inv.device_mtu_lt; omega
      obtain ⟨o, post_h4⟩ := header_v4_spec inv.shadow rq a hhop
      have ho_sh := post_h4.run
      have ho_real : LinkEffect.headerAnswer Mem s rq = ok o := by
        cases (LinkEffect.header_effect Mem (shadowLink s) rq o).mp ho_sh with
        | disabledV6 dis => obtain ⟨⟨_, h'⟩, -⟩ := dis; rw [hhop] at h'; cases h'
        | tooLarge _ big => exact absurd big hnot_big_sh
        | bare _ _ hip => rw [inv.shadow.medium] at hip; cases hip
        | v6 _ _ _ hop' _ => rw [hhop] at hop'; cases hop'
        | v4 _ eth hop' send =>
          rw [hhop] at hop'; cases hop'
          have hdest_eq : ∀ res, Link.destination Mem (shadowLink s) (.V4 a) = ok res → Link.destination Mem s (.V4 a) = ok res :=
            fun _ h => by rw [← destination_v4_withMtu_cfg 1500#u32 s a]; exact h
          exact (LinkEffect.header_effect Mem s rq o).mpr (.v4 (by rw [hhop]; exact hbig) eth hhop
            (by cases send with
              | resolved d f => exact .resolved (hdest_eq _ d) f
              | failed d f => exact .failed (hdest_eq _ d) f
              | unaddressed d f u => exact .unaddressed (hdest_eq _ d) f u
              | waiting d f u => exact .waiting (hdest_eq _ d) f u))
      refine ⟨o, ho_real, ?_, ?_, ?_⟩
      · intro hd heq; subst heq
        obtain ⟨rfl, hwrap_sh⟩ := post_h4.now_case _ rfl
        refine ⟨by dsimp only; rw [h14]; omega, by dsimp only; rw [h60]; omega, ?_, ?_⟩
        · intro now out hout_ge hout_eq
          obtain ⟨s'_sh, out', q_step, hwr_sh, hs'_sh_eq, inv'_sh, hlen', hdrop, hstep_sh, hq_eq⟩ :=
            hwrap_sh now out hout_ge hout_eq
          rw [hq_eq] at hstep_sh inv'_sh
          let s' : ArrayLink := { s with neighbour_hint := s'_sh.neighbour_hint }
          have hs'_sh : shadowLink s' = s'_sh := by rw [hs'_sh_eq]; rfl
          have hwr : linkLayer.wrap s now rq out = ok (s', out') := by
            change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem (shadowLink s) now rq out = _ at hwr_sh
            change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = _
            have hm_eth : s.medium = .Ethernet := inv.shadow.medium
            have hs_eth : { s with medium := Medium.Ethernet } = s := by cases s; simp only at hm_eth ⊢; rw [hm_eth]
            have hsh_eth : { shadowLink s with medium := Medium.Ethernet } = shadowLink s := by
              change withMtu 1500#u32 { s with medium := Medium.Ethernet } = withMtu 1500#u32 s; rw [hs_eth]
            unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at hwr_sh ⊢
            rw [show (shadowLink s).medium = .Ethernet from hm_eth] at hwr_sh; rw [hm_eth]
            simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hs_eth, hsh_eth, hhop, Std.bind_ok] at hwr_sh ⊢
            obtain ⟨odst, s1_sh, hdst, hwr_sh⟩ := bind_pair_ok_elim hwr_sh
            have hdst_real : Link.destination_for_send Mem s (.V4 a) =
                ok (odst, { s with neighbour_hint := s1_sh.neighbour_hint }) :=
              destination_for_send_v4_withMtu_cfg 1500#u32 s a odst s1_sh hdst
            rw [hdst_real, Std.bind_ok]; simp only [uncurry_apply_pair] at hwr_sh ⊢
            cases odst with
            | none => rw [ok.injEq, Prod.mk.injEq] at hwr_sh; rcases hwr_sh with ⟨rfl, rfl⟩; rfl
            | some dst =>
              have h1m_eth : s1_sh.medium = .Ethernet := by
                unfold Link.destination_for_send at hdst
                obtain ⟨_, slot, -, hdst⟩ := bind_pair_ok_elim hdst
                split_ifs at hdst
                · obtain ⟨s2, hrem, hdst⟩ := bind_ok_elim hdst
                  rw [ok.injEq, Prod.mk.injEq] at hdst; rw [← hdst.2]
                  unfold Link.remember_neighbour at hrem
                  obtain ⟨_, -, hrem⟩ := bind_ok_elim hrem; obtain ⟨_, -, hrem⟩ := bind_ok_elim hrem
                  rw [ok.injEq] at hrem; rw [← hrem]; exact hm_eth
                · rw [ok.injEq, Prod.mk.injEq] at hdst; rw [← hdst.2]; exact hm_eth
              have hs1_sh_eth : { s1_sh with medium := Medium.Ethernet } = s1_sh := by
                cases s1_sh; simp only at h1m_eth ⊢; rw [h1m_eth]
              have hs1_eth : { { s with neighbour_hint := s1_sh.neighbour_hint } with medium := Medium.Ethernet } =
                  { s with neighbour_hint := s1_sh.neighbour_hint } := by
                cases s; simp only at hm_eth ⊢; rw [hm_eth]
              unfold Link.wrap_resolved at hwr_sh ⊢
              rw [h1m_eth] at hwr_sh; dsimp only at hwr_sh ⊢; rw [hm_eth]
              simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hs1_eth, hs1_sh_eth, hhop] at hwr_sh ⊢
              obtain ⟨et, het, hwr_sh⟩ := bind_ok_elim hwr_sh; rw [het, Std.bind_ok]
              obtain ⟨out1, hout1, hwr_sh⟩ := bind_ok_elim hwr_sh
              have haddr_eq : s1_sh.address = s.address := by
                unfold Link.destination_for_send at hdst
                obtain ⟨_, slot, -, hdst⟩ := bind_pair_ok_elim hdst
                split_ifs at hdst
                · obtain ⟨s2, hrem, hdst⟩ := bind_ok_elim hdst
                  rw [ok.injEq, Prod.mk.injEq] at hdst; rw [← hdst.2]
                  unfold Link.remember_neighbour at hrem
                  obtain ⟨_, -, hrem⟩ := bind_ok_elim hrem; obtain ⟨_, -, hrem⟩ := bind_ok_elim hrem
                  rw [ok.injEq] at hrem; rw [← hrem]; rfl
                · rw [ok.injEq, Prod.mk.injEq] at hdst; rw [← hdst.2]; rfl
              rw [haddr_eq] at hout1; rw [hout1, Std.bind_ok]
              rw [ok.injEq, Prod.mk.injEq] at hwr_sh; rcases hwr_sh with ⟨rfl, rfl⟩; rfl
          have inv' : DisabledV6EthInv c s' q :=
            mk_disabled_inv inv rfl rfl rfl inv.now_lt_max inv.nd_empty.owed_no_nd
              inv.q_link_mtu inv.q_ipv6_disabled inv.q_missed_false
              inv.nd_empty.q_own_nil inv.nd_empty.q_dups_nil inv.nd_empty.q_cache_none
              inv.nd_empty.q_routers_none inv.nd_empty.q_owedNa_nil inv.nd_empty.q_owedNs_nil
              inv.nd_empty.q_enabled_none inv.nd_empty.q_rs_nil
              (by rw [hs'_sh]; exact inv'_sh) inv.cap inv.fresh
          have hpad_len : (Machines.Calls.pad MIN_FRAME.val out'.val).length ≤ max 60 (14 + c₀.station.deviceMtu) := by
            rw [Machines.Calls.pad_length, h60]; change max 60 out'.length ≤ max 60 (14 + c.station.deviceMtu)
            rw [inv.station_device_mtu_eq, hlen']; rw [h14] at hout_ge hout_eq; omega
          let ev := _root_.Link.Calls.Ev.station (.send
            ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
            ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0))
          have hstep : _root_.Link.Calls.Step c q ev q := by
            obtain ⟨_, _, hs_sh, -⟩ := LinkStep.station_iff.mp hstep_sh
            obtain ⟨hhrd, dst, src, hsrc, hres, -, ⟨hgrp, hllc, htyp, hnt, hvid, hpad⟩, hzp⟩ := hs_sh.1
            have hbytes_le : ((out.val.drop 14).map _root_.Link.ofWire).length ≤ c.station.deviceMtu := by
              rw [List.length_map, List.length_drop, inv.station_device_mtu_eq]
              change out.length - 14 ≤ s.device_mtu.val; rw [h14] at hout_eq; omega
            refine LinkStep.station_iff.mpr ⟨q.arp, q.nd.missedDeadline,
              { station := ⟨⟨hhrd, dst, src, hsrc, hres, hbytes_le, ⟨hgrp, hllc, ?_, hnt, hvid, hpad⟩, hzp⟩, rfl⟩,
                missed := rfl, next := by cases q; rfl,
                ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv.shadow.bareIp_false }⟩
            intro et d hbody; obtain ⟨hmin, hlt, -⟩ := htyp et d hbody; cases hbody; exact ⟨hmin, hlt, hbytes_le⟩
          have hpad_eq : (Machines.Calls.pad MIN_FRAME.val out'.val).map _root_.Link.ofWire =
              (out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0 := by
            rw [pad_map_ofWire, h60]; have : out'.val.length = out.length := hlen'; rw [this]
          have body' := body.extend_normal (runs_single hstep)
            (xs := [.above (.unit rq (out.val.drop HEADER.val)), .down (.unit () (Machines.Calls.pad MIN_FRAME.val out'.val))])
            rfl (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkAddressOf, hhop, h14])
            .nil (.cons (by simp [_root_.Link.Calls.linkReading, hpad_eq]) .nil) inv'
          exact ⟨s', out', [.normal ev], hwr, hlen', by rw [h14]; exact hdrop, hpad_len,
            ⟨{ cs with state := q }, body'⟩,
            (fun e he t' ht' => by simp at he; subst he; cases ht'),
            disabledV6EthConfig_onTime body'.runs body'.inv _ _, linkConfigKept_logs_no_setting body.kept body'.kept (by simp) (by simp)⟩
        · intro f selected
          refine ⟨f, by cases selected <;> rfl, fun now => ?_⟩
          let ev := _root_.Link.Calls.Ev.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)
          have hst : _root_.Link.Calls.Step c q ev q := rfl
          have body' := body.extend_normal (runs_single hst)
            (xs := [.above (.request rq), .down (.request ()), .unsent f, .up (.never f)])
            rfl (by cases rq.next_hop <;> rfl) (.cons (by cases f <;> rfl) .nil) (.cons rfl .nil) inv
          exact ⟨[.normal ev], ⟨{ cs with state := q }, body'⟩,
            (fun e he t' ht' => by simp at he; subst he; cases ht'),
            disabledV6EthConfig_onTime body'.runs body'.inv _ _, linkConfigKept_logs_no_setting body.kept body'.kept (by simp) (by simp)⟩
      · intro hlat now s' hwant _
        subst hlat
        obtain ⟨sourceGroup, sourceFailure⟩ := LinkLayerTop.later_v4_guards inv.shadow rq a hhop ho_sh
        obtain ⟨hcond, -, -, hnot⟩ := post_h4.later_case rfl
        let now1 : U64 := if callNow now > s.now then callNow now else s.now
        let s1 : ArrayLink := { s with now := now1 }
        have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
        have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
        have hlt_max : now1.val < U64.max := by
          have h1 := inv.now_lt_max; have h2 : min now.val (U64.max - 1) < U64.max := by have := u64_max_nat; omega
          omega
        have hm_eth : s.medium = .Ethernet := inv.shadow.medium
        let target := core.num.U32.from_be_bytes a
        have hres4 : Link.resolve4 Mem s1 s1.now target = ok s' := by
          change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _ at hwant
          unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at hwant
          rw [hm_eth] at hwant
          simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, advance_spec, Std.bind_ok, hhop, lift] at hwant
          have hs1_eth : { s1 with medium := Medium.Ethernet } = s1 := by cases s; simp only [s1] at hm_eth ⊢; rw [hm_eth]
          change Link.resolve4 Mem { s1 with medium := Medium.Ethernet } s1.now target = ok s' at hwant
          rwa [hs1_eth] at hwant
        have inv1_sh : StateInv (shadowCfg c) (shadowLink s1) (shadowState (q.at now1.val)) := inv.shadow.tick now1 hle
        have unicast : Link.arp_group4 Mem (shadowLink s1) target = ok false := by
          have first := arp_group4_matches_station (shadowLink s) (shadowCfg c).station inv.shadow.station_broadcasts target
          have second := arp_group4_matches_station (shadowLink s1) (shadowCfg c).station inv1_sh.station_broadcasts target
          exact second.trans (first.symm.trans sourceGroup)
        have fresh4 : Link.failed4 Mem (shadowLink s1) (shadowLink s1).now target = ok false := by
          obtain ⟨before, original, reflected⟩ := failed4_read_at (shadowLink s) (shadowLink s).now target
          rw [sourceFailure, ok.injEq] at original
          obtain ⟨read, result, witnessed⟩ := failed4_read_at (shadowLink s1) (shadowLink s1).now target
          cases read with
          | false => exact result
          | true =>
            obtain ⟨row, member, empty, address, live⟩ := witnessed.mp rfl
            have earlier := reflected.mpr ⟨row, member, empty, address, Nat.lt_of_le_of_lt hle live⟩
            rw [← original] at earlier; cases earlier
        have hnot1 : ∀ n ∈ (shadowLink s1).neighbours.val, n.address = target →
            ¬ (n.kept = .Resolved ∧ (shadowLink s1).now.val < n.until.val) := fun n hn ha ⟨hr, hlt⟩ =>
          hnot n hn ha ⟨hr, Nat.lt_of_le_of_lt hle hlt⟩
        obtain ⟨s'_sh, post_r4⟩ := resolve4_spec inv1_sh target
        obtain ⟨hr4_sh, -, -, hdue', ho', hos', hol'⟩ := resolve4_withMtu 1500#u32 s1 s1.now target s' hres4
        have hs'_sh_eq : s'_sh = shadowLink s' := ok.injEq.mp (post_r4.run.symm.trans hr4_sh)
        subst hs'_sh_eq
        have progress := post_r4.scheduled hcond unicast fresh4 hnot1
        have hwake_of_arp : ∀ (st : ArrayLink),
            (st.arp_due.val < U64.max ∨ 0 < st.owed_up_len.val) → ∃ w, linkLayer.wake st = ok w ∧ w.val ≠ U64.max := by
          intro st hlt
          apply LinkEffect.wake_ne_max_of_plain Mem st
          unfold LinkEffect.plainWake
          split
          · have := u64_max_nat; intro h0; change (0 : Nat) = _ at h0; omega
          · rename_i noOutput
            have noUpper : ¬ 0 < st.owed_up_len.val := fun positive => by
              apply noOutput; have count : st.owed_up_len > 0#usize := positive
              rw [decide_eq_true count, Bool.or_true]
            have deadline : st.arp_due.val < U64.max := hlt.resolve_right noUpper
            split <;> rename_i hc
            · omega
            · have : st.due.val ≤ st.arp_due.val := by have : ¬ (st.arp_due.val < st.due.val) := fun h => hc h; omega
              omega
        have wakeNow : s'.arp_due.val < U64.max ∨ 0 < s'.owed_up_len.val :=
          progress.elim Or.inr (fun scheduled => Or.inl scheduled.1)
        refine ⟨Or.inl (hwake_of_arp s' wakeNow), ?_⟩
        intro s'' hprep
        have hs'_now : s'.now = now1 := congrArg (·.now) post_r4.frame
        have hnow_le_s' : min now.val (U64.max - 1) ≤ s'.now.val := by rw [hs'_now, hnow1_val]; exact le_max_right _ _
        rw [prepare_eq_at_now s' now hnow_le_s'] at hprep
        change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s' s'.now = _ at hprep
        have hnot_gt : ¬ (callNow s'.now > s'.now) := by
          intro hgt; have hlt : s'.now.val < (callNow s'.now).val := hgt; rw [callNow_val] at hlt; omega
        have hadv' : Link.advance Mem s' s'.now = ok s' := by rw [advance_spec]; simp only [hnot_gt, ↓reduceIte]
        have hnot_due' : ¬ (s'.now >= s'.due) := by
          rw [hs'_now, hdue', inv.nd_empty.due_max]
          intro hge; have hge' : (core.num.U64.MAX).val ≤ now1.val := hge; have hlt' : now1.val < U64.max := hlt_max; rw [u64_max_val] at hge'; omega
        have hno_nd' : ∀ out, Owed.Nd out ∉ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 := by
          rw [ho', hos', hol']; exact inv.nd_empty.owed_no_nd
        have hpr' : LinkEffect.PreparePrune Mem s' s'.now s' := by
          by_cases hpos_o : s'.owed_len > 0#usize
          · exact .owed hpos_o (prune_owed_noop hnot_due' post_r4.inv.owed_start_lt post_r4.inv.owed_len_le hno_nd')
          · exact .empty hpos_o
        have hsettle' : LinkEffect.PrepareSettle Mem s' s'.now s' s' s' :=
          { advance := hadv', timers := .early hnot_due', prune := hpr' }
        have hrun_p := (LinkEffect.prepare_effect Mem s' s'.now none s'').mp hprep
        by_cases hheld' : LinkEffect.deferredAt s'.deferred s'.now = true
        · obtain ⟨-, held⟩ := hrun_p.held_of hsettle' hheld'
          rw [held.eq_of_not_due hnot_due']; exact hwake_of_arp s' wakeNow
        have hdef' : LinkEffect.deferredAt s'.deferred s'.now = false := by simpa using hheld'
        have h0_o := hrun_p.owed_len_of_none hsettle' hdef'
        cases hrun_p.idle_of hsettle' hdef' h0_o hnot_due' with
        | quiet _ => exact hwake_of_arp s' wakeNow
        | request hge_arp hreq =>
          obtain ⟨hreq_sh, -, -, -, -, -, -⟩ := request_header_withMtu 1500#u32 s' none s'' hreq
          have hup_le' : s'.owed_up_len.val ≤ s''.owed_up_len.val := by
            simpa [shadowLink, withMtu] using request_header_upward_length_le post_r4.inv hreq_sh
          rcases progress with hup_pos | ⟨harp_lt, hpost⟩
          · exact hwake_of_arp s'' (Or.inr (by have : 0 < s'.owed_up_len.val := hup_pos; omega))
          · have hge_a : s'.arp_due.val ≤ s'.now.val := by have : ¬ (s'.now.val < s'.arp_due.val) := fun h => hge_arp h; omega
            have hcond3 : (shadowLink s').addresses_len.val > 0 ∧
                ((∃ n ∈ (shadowLink s').neighbours.val, LinkEffect.isPending n.kept ∧ n.want = .Yes) ∨
                  ((shadowLink s').now.val ≥ U64.max - 1 ∧
                    Link.free_place Mem (shadowLink s') (shadowLink s').now = ok 8#usize)) := by
              obtain ⟨hpos, hunres | ⟨capacity, -, hlt_m1⟩⟩ := hpost
              · exact ⟨hpos, Or.inl hunres⟩
              · refine ⟨hpos, Or.inr ⟨?_, ?_⟩⟩
                · change s'.now.val ≥ U64.max - 1
                  by_contra hlt_n
                  have h2 : s'.now.val < s'.arp_due.val := hlt_m1 (by change s'.now.val < U64.max - 1; omega)
                  omega
                · obtain ⟨index, read, bound, reusable, _⟩ := free_place_spec (shadowLink s') (shadowLink s').now
                  have atEnd : index.val = 8 := by
                    by_contra smaller
                    obtain ⟨row, found, eligible⟩ := reusable (by omega)
                    have hnow_eq : (shadowLink s').now = (shadowLink s1).now := congrArg (·.now) post_r4.frame
                    rw [hnow_eq] at eligible
                    rcases eligible with freshSlot | old
                    · exact (capacity row (List.mem_of_getElem? found)).1 freshSlot
                    · exact (capacity row (List.mem_of_getElem? found)).2 old
                  rwa [UScalar.eq_of_val_eq (j := 8#usize) (show index.val = (8#usize).val from atEnd)] at read
            have hbusy_sh := request_header_busy_of_resolve4 post_r4.inv harp_lt hreq_sh hcond3
            exact hwake_of_arp s'' hbusy_sh
      · intro f hf now
        subst hf
        have hdest_v4_cases : ∃ hnone : Link.destination Mem (shadowLink s) (.V4 a) = ok none,
            (∃ row ∈ (shadowLink s).neighbours.val, row.kept = .Empty ∧
              row.address = core.num.U32.from_be_bytes a ∧ (shadowLink s).now.val < row.until.val) ∨
            (shadowLink s).addresses_len = 0#usize := by
          cases (LinkEffect.header_effect Mem (shadowLink s) rq (.Never f)).mp ho_sh with
          | disabledV6 dis => have hdis := dis.2; simp [shadowLink, withMtu, nd.MIN_LINK_MTU] at hdis
          | tooLarge _ big => exact absurd big hnot_big_sh
          | v6 _ _ _ hop' _ => rw [hhop] at hop'; cases hop'
          | v4 _ _ hop' send =>
            rw [hhop] at hop'; cases hop'
            cases send with
            | failed hnone hfail =>
              obtain ⟨b_f, hread_f, hrefl_f⟩ := resolution_failed4_read (shadowLink s) a
              rw [hfail, ok.injEq] at hread_f; subst b_f; exact ⟨hnone, Or.inl (hrefl_f.mp rfl)⟩
            | unaddressed hnone _ hzero => exact ⟨hnone, Or.inr hzero⟩
        have hf_eq : f = .LocalNetwork := by
          cases (LinkEffect.header_effect Mem (shadowLink s) rq (.Never f)).mp ho_sh with
          | disabledV6 dis => have hdis := dis.2; simp [shadowLink, withMtu, nd.MIN_LINK_MTU] at hdis
          | tooLarge _ big => exact absurd big hnot_big_sh
          | v6 _ _ _ hop' _ => rw [hhop] at hop'; cases hop'
          | v4 _ _ hop' send =>
            rw [hhop] at hop'; cases hop'
            cases send with | failed _ _ => rfl | unaddressed _ _ _ => rfl
        subst hf_eq
        obtain ⟨hnone, heligible⟩ := hdest_v4_cases
        obtain ⟨hne_bc, hne_mc, hnot_held⟩ :=
          destination_v4_none_spec (shadowLink s) a inv.shadow.nb_nodup
            inv.shadow.nb_used_bound inv.shadow.nb_hint_valid hnone
        obtain ⟨esU, q1_sh, post_u⟩ :=
          inv.shadow.forget_unkept (core.num.U32.from_be_bytes a)
            (fun m hm hmr hmu haddr => hnot_held m hm haddr ⟨hmr, hmu⟩) inv.fresh
        have hnd_u : q1_sh.nd = (shadowState q).nd := post_u.nd_eq
        have hou_u : q1_sh.nd.owedUp = q.nd.owedUp := by rw [hnd_u]; rfl
        obtain ⟨esU', hrun_u, hb_u, ha_u, hu_u, hd_u, ht_u⟩ :=
          project_arp_runs (c := c) inv.shadow.bareIp_false inv.q_ipv6_disabled inv.q_missed_false
            (List.flatMap_eq_nil_iff.mpr fun e he => (post_u.quiet e he).above_nil)
            (List.flatMap_eq_nil_iff.mpr fun e he => (post_u.quiet e he).up_nil)
            (fun e he => Or.inl (post_u.quiet e he).below_nil)
            (fun e he => Or.inl (post_u.quiet e he).down_nil)
            (by rw [hou_u, List.drop_length]; simp) post_u.runs
        let q1 : _root_.Link.Calls.State := { q1_sh with nd := { q.nd with owedUp := q1_sh.nd.owedUp } }
        have hq1_nd : q1.nd = q.nd := by dsimp only [q1]; rw [hou_u]
        have hq1_sh : shadowState q1 = q1_sh := by
          cases q1_sh; dsimp only [shadowState, q1] at hnd_u ⊢; congr 1; rw [hnd_u]
        have hdups1 : q1.dups = [] := by
          dsimp only [q1]
          cases hd : q1_sh.dups with
          | nil => rfl
          | cons p _ =>
            exfalso
            obtain ⟨o, ho, -⟩ := (post_u.inv.dups_mem p.1).mp ⟨p.2, by rw [hd]; exact List.mem_cons_self⟩
            simp [shadowLink, withMtu, inv.nd_empty.own_len_zero] at ho
        have inv1 : DisabledV6EthInv c s q1 :=
          mk_disabled_inv inv rfl rfl rfl inv.now_lt_max inv.nd_empty.owed_no_nd
            (by rw [hq1_nd]; exact inv.q_link_mtu) (by rw [hq1_nd]; exact inv.q_ipv6_disabled)
            (by rw [hq1_nd]; exact inv.q_missed_false) (by rw [hq1_nd]; exact inv.nd_empty.q_own_nil) hdups1
            (by rw [hq1_nd]; exact inv.nd_empty.q_cache_none) (by rw [hq1_nd]; exact inv.nd_empty.q_routers_none)
            (by rw [hq1_nd]; exact inv.nd_empty.q_owedNa_nil) (by rw [hq1_nd]; exact inv.nd_empty.q_owedNs_nil)
            (by rw [hq1_nd]; exact inv.nd_empty.q_enabled_none) (by rw [hq1_nd]; exact inv.nd_empty.q_rs_nil)
            (by rw [hq1_sh]; exact post_u.inv) inv.cap post_u.fresh
        have hbytes_a := bytes4_from_be_bytes a
        have hno_tbl : ¬ ∃ ea ∈ q1.arp.table, ea.1.pro = _root_.Link.Eth.etherTypeIPv4 ∧
            ea.1.spa = a.val.map _root_.Link.ofWire := by
          rintro ⟨ea, hea, -, hspa⟩; exact post_u.spa_ne ea hea (by rw [hspa, hbytes_a])
        have hpermitted : q1.addrs4 = [] ∨ q1.ArpCoolingDown (a.val.map _root_.Link.ofWire) := by
          rcases heligible with hlive | hzero
          · right; rw [← hbytes_a]; exact (post_u.inv.arp_coolingDown_iff _).mpr hlive
          · left; change q1_sh.addrs4 = []; exact addrs4_nil post_u.inv (by simp [hzero])
        have href : _root_.Link.Calls.SendRefusable c q1 (readAddress rq.next_hop) rq.bytes.val .localNetwork := by
          rw [hhop]; exact Or.inr (Or.inl ⟨rfl, by simp [readAddress, a.property], hne_bc, hne_mc, hno_tbl, hpermitted⟩)
        let ev := _root_.Link.Calls.Ev.sendRefused (readAddress rq.next_hop) rq.bytes.val .localNetwork
        have hst : _root_.Link.Calls.Step c q1 ev q1 := ⟨href, rfl⟩
        have hb_u_nil : esU'.flatMap (_root_.Link.Calls.rfc c).below = [] := by
          rw [hb_u]; exact List.flatMap_eq_nil_iff.mpr fun e he => (post_u.quiet e he).below_nil
        have hd_u_nil : esU'.flatMap (_root_.Link.Calls.rfc c).down = [] := by
          rw [hd_u]; exact List.flatMap_eq_nil_iff.mpr fun e he => (post_u.quiet e he).down_nil
        have body' := body.extend_normal (.snoc hrun_u hst)
          (xs := [.above (.request rq), .up (.never .LocalNetwork)])
          (by rw [List.flatMap_append, hb_u_nil]; rfl)
          (by rw [List.flatMap_append, ha_u]; simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, readAddress, _root_.Link.Calls.linkAddressOf, hhop])
          (by rw [List.flatMap_append, hu_u]; exact .cons rfl .nil)
          (by rw [List.flatMap_append, hd_u_nil]; exact .nil) inv1
        exact ⟨(esU' ++ [ev]).map LinkConfigEv.normal, ⟨{ cs with state := q1 }, body'⟩,
          (disabledV6EthConfig_at_map_normal fun e he t' ht' => by
            have ht0 : (_root_.Link.Calls.rfc c).time e = some t' := ht'
            rcases List.mem_append.mp he with h1 | h2
            · obtain ⟨e0, he0, hte0, -⟩ := ht_u e h1
              rw [hte0, (post_u.quiet e0 he0).time_eq] at ht0; cases ht0
            · simp at h2; subst h2; cases ht0),
          disabledV6EthConfig_onTime body'.runs body'.inv _ _, linkConfigKept_logs_no_setting body.kept body'.kept (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | rfl <;> exact ⟨_, rfl⟩) (by simp)⟩

/-- `MeetsRfc.header` for `DisabledV6EthConfigRel c₀`. -/
theorem disabledV6EthConfigRel_header {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (rq : fictionet_interface_packets.Frame U32) (hrel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ o prepared, linkLayer.header s rq = ok (o, prepared) ∧ DisabledV6EthConfigRel c₀ prepared l h ∧
      linkLayer.header prepared rq = ok (o, prepared) ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        hd.least.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          out.length - hd.len.val = rq.bytes.val →
          ∃ s' out' es, linkLayer.wrap prepared now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            (Machines.Calls.pad hd.least.val out'.val).length ≤ max 60 (14 + c₀.station.deviceMtu) ∧
            DisabledV6EthConfigRel c₀ s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) l es
              ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
            ∀ e ∈ es, ¬ e.IsSetting) ∧
        ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool), ∃ g,
            Machines.Calls.headerRefusal linkLayer prepared hd.len selected f = ok g ∧ ∀ now : U64,
          ∃ es, DisabledV6EthConfigRel c₀ prepared (l ++ es)
              (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) l es
              ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
            ∀ e ∈ es, ¬ e.IsSetting) ∧
      (o = .Later → ∀ (now : U64) s', linkLayer.want prepared now rq = ok s' →
        ((∃ s₀, linkLayer.prepare s₀ now = ok (none, s)) ∨ ∃ waiting, linkLayer.header s' rq = ok (.Later, waiting)) →
        Machines.Calls.Busy linkTakes s' now ∧
        ∀ s'', linkLayer.prepare s' now = ok (none, s'') →
          ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
      (∀ f, o = .Never f → ∀ now : U64, ∃ es,
        DisabledV6EthConfigRel c₀ prepared (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        ∀ e ∈ es, ¬ e.IsSetting) := by
  obtain ⟨answer, readAnswer, _⟩ := disabledV6EthConfigRel_header_answer rq hrel
  have read := (LinkEffect.header_effect Mem s rq answer).mp readAnswer
  obtain ⟨cs, body⟩ := hrel
  have inv := body.inv
  have shadowCoherent := LinkLayerArp.LinkCoherent.of_stateInv inv.shadow
  have initial : LinkLayerArp.LinkCoherent s :=
    ⟨shadowCoherent.used_le, shadowCoherent.tail_empty, shadowCoherent.hint_valid⟩
  obtain ⟨prepared, actual, repeated, frame, coh⟩ :=
    LinkLayerArp.header_from_run_stable s rq initial answer read
  have related : DisabledV6EthConfigRel c₀ prepared l h := by
    refine ⟨cs, { body with inv := ?_ }⟩
    have shadowFrame : shadowLink prepared = { shadowLink s with neighbour_hint := prepared.neighbour_hint } :=
      congrArg shadowLink frame
    have shadowCoherent' : LinkLayerArp.LinkCoherent (shadowLink prepared) :=
      ⟨coh.used_le, coh.tail_empty, coh.hint_valid⟩
    have shadow : StateInv (shadowCfg (effectiveConfig c₀ cs)) (shadowLink prepared) (shadowState cs.state) := by
      rw [shadowFrame]
      exact LinkLayerArp.stateInv_with_hint inv.shadow _ (by rwa [← shadowFrame])
    rw [frame] at shadow ⊢
    refine { inv with shadow, nd_empty := ?_ }
    cases inv.nd_empty
    constructor <;> assumption
  obtain ⟨answer', returned, nowCase, laterCase, neverCase⟩ := disabledV6EthConfigRel_header_answer rq related
  have same := LinkEffect.header_answer_of_ok Mem prepared prepared rq answer repeated
  rw [same, ok.injEq] at returned
  subst answer'
  refine ⟨answer, prepared, actual, related, repeated, nowCase, ?_, neverCase⟩
  intro later now wanted want condition
  have leave := LinkEffect.header_without_destination Mem s rq answer read (by intro hd h; rw [later] at h; cases h)
  rw [leave, ok.injEq, Prod.mk.injEq] at actual
  obtain ⟨-, rfl⟩ := actual
  apply laterCase later now wanted want
  rcases condition with empty | ⟨waiting, checked⟩
  · exact Or.inl empty
  · exact Or.inr (LinkEffect.header_answer_of_ok Mem wanted waiting rq .Later checked)

end LinkLayerForm
