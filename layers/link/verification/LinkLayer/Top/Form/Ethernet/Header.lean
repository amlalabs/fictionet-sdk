import LinkLayer.Top.Form.EventSetting
import LinkLayer.Top.Form.Ethernet.HeaderLater
import LinkLayer.Top.Form.Ethernet.Recover

/-! # `header` on Ethernet with IPv6 -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerForm

private theorem linkConfig_header_answer_spec {c₀ : _root_.Link.Calls.Config}
    (hdeps : ∀ c : _root_.Link.Calls.Config, TopDeps c)
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (rq : fictionet_interface_packets.Frame U32) (hrel : LinkConfigRel c₀ s l h) :
    ∃ o, LinkEffect.headerAnswer Mem s rq = ok o ∧
      (∀ hd, o = .Now hd →
        hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        hd.least.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          out.length - hd.len.val = rq.bytes.val →
          ∃ s' out' es, linkLayer.wrap s now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            (Machines.Calls.pad hd.least.val out'.val).length ≤ max 60 (14 + c₀.station.deviceMtu) ∧
            LinkConfigRel c₀ s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) l es
              ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) l es
              ((linkConfigRfc c₀).clock l now + 1) ((linkConfigRfc c₀).clock l now + 1) ∧
            ∀ e ∈ es, ¬ e.IsSetting) ∧
        ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool), ∃ g,
            Machines.Calls.headerRefusal linkLayer s hd.len selected f = ok g ∧ ∀ now : U64,
          ∃ es, LinkConfigRel c₀ s (l ++ es)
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
        LinkConfigRel c₀ s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        ∀ e ∈ es, ¬ e.IsSetting) := by
  obtain ⟨cs, body⟩ := hrel
  let c := effectiveConfig c₀ cs
  have inv : StateInv c s cs.state := body.inv
  have hsol : SolicitAtInv s := body.solicit_at
  have hcap : ResolutionCapacity s := body.cap_fresh.1
  have hfresh : ∀ ea ∈ cs.state.arp.table, cs.state.arp.clock < ea.2 + c.station.timeout := body.cap_fresh.2
  have hquiet : Quiet c s cs.state := body.quiet
  have hlate : NsLate s cs.state := body.ns_late
  have hqn : QuietNext c s cs.state := body.quiet_next
  have h14 : HEADER.val = 14 := by simp [HEADER]
  have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
  have hnow_devref : ∀ (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
      (now : U64) (f : fictionet_interface_datagrams.SendRefusal),
      ∃ es, LinkConfigRel c₀ s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never f)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        ∀ e ∈ es, ¬ e.IsSetting := by
    intro hd now f
    obtain ⟨hst, hbe, hae, hue, hde, hte, -⟩ := header_now_device_refused_spec inv rq f
    dsimp only [c] at hbe hae hue hde hte
    let ev := _root_.Link.Calls.Ev.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)
    have hrun_es : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) [ev] cs.state :=
      runs_single hst
    have hkept' := linkConfigKept_extend_normal body.runs hrun_es body.kept
      (xs := [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never f)])
      (by simp [Machines.Calls.tookBelow, ev, hbe, linkReading])
      (by simp [Machines.Calls.tookAbove, ev, hae, linkReading])
      (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, hue, linkReading])
      (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, hde, linkReading])
    have hon : Machines.Calls.OnTime (linkConfigRfc c₀) l ([ev].map LinkConfigEv.normal)
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) := by
      rw [linkConfig_clock_eq_max body.runs inv now]
      exact linkConfig_onTime_of_cleanAt body.runs hrun_es inv inv hquiet (le_max_left _ _)
        (by rw [inv.clock_eq]; exact le_max_left _ _) id
    exact ⟨[ev].map LinkConfigEv.normal,
      ⟨cs, { runs := linkConfigRuns_append_normal body.runs hrun_es
             kept := hkept', inv := inv, solicit_at := hsol, cap_fresh := ⟨hcap, hfresh⟩,
             quiet := hquiet, ns_late := hlate, quiet_next := hqn }⟩,
      linkConfig_at_of_normal_time_eq (cs := cs) (by simp [ev, hte]), hon, linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core hkept') (by simp) (by simp)⟩
  cases hhop : rq.next_hop with
  | V4 a =>
    obtain ⟨o, header_v4_post⟩ := header_v4_spec inv rq a hhop
    have ho := header_v4_post.run
    refine ⟨o, ho, ?_, ?_, ?_⟩
    · intro hd heq
      subst heq
      obtain ⟨rfl, hwrap⟩ := header_v4_post.now_case _ rfl
      have hle_mtu := header_v4_now_le_mtu inv rq a hhop ho
      refine ⟨by dsimp only; rw [h14]; omega, by dsimp only; rw [h60]; omega, ?_,
        fun f selected => ⟨f, by cases selected <;> rfl, fun now => hnow_devref _ now f⟩⟩
      intro now out hout_ge hout_eq
      obtain ⟨s', out', q_step, hwr, hs'_f, inv', hlen', hdrop, hstep, hq_eq⟩ := hwrap now out hout_ge hout_eq
      rw [hq_eq] at hstep inv'
      have hpad_len : (Machines.Calls.pad MIN_FRAME.val out'.val).length ≤ max 60 (14 + c₀.station.deviceMtu) := by
        rw [Machines.Calls.pad_length, h60]
        change max 60 out'.length ≤ max 60 (14 + c.station.deviceMtu)
        rw [inv.station_device_mtu_eq]
        have := inv.mtu_bounds.2
        rw [hlen']; rw [h14] at hout_ge hout_eq; omega
      let ev := _root_.Link.Calls.Ev.station (.send
        ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
        ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0))
      have hrun_es : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c) [ev] cs.state :=
        runs_single hstep
      have hpad_eq : (Machines.Calls.pad MIN_FRAME.val out'.val).map _root_.Link.ofWire =
          (out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0 := by
        rw [pad_map_ofWire, h60]
        have : out'.val.length = out.length := hlen'
        rw [this]
      have hkept' := linkConfigKept_extend_normal body.runs hrun_es body.kept
        (xs := [.above (.unit rq (out.val.drop HEADER.val)),
                .down (.unit () (Machines.Calls.pad MIN_FRAME.val out'.val))])
        (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readAddress, hhop, h14])
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, hpad_eq])
      have hon : ∀ t, (linkConfigRfc c₀).clock l now ≤ t →
          Machines.Calls.OnTime (linkConfigRfc c₀) l ([ev].map LinkConfigEv.normal) t t := by
        intro t ht
        rw [linkConfig_clock_eq_max body.runs inv now] at ht
        exact linkConfig_onTime_of_cleanAt body.runs hrun_es inv inv' hquiet ((le_max_left _ _).trans ht)
          (by rw [inv.clock_eq]; exact (le_max_left _ _).trans ht)
          (fun hcl => cleanAt_of_nd_eq hcl (le_refl _) (nd_with_missed_false hcl.1) hcl.1
            (by rw [hs'_f]) (by rw [hs'_f]))
      have hsol' : SolicitAtInv s' := solicitAtInv_of_rsFields (by rw [hs'_f]) hsol
      have hcap' : ResolutionCapacity s' :=
        hcap.frame (by rw [hs'_f]) (congrArg nd.Nd.cache (by rw [hs'_f])) (by rw [hs'_f])
      exact ⟨s', out', [ev].map LinkConfigEv.normal, hwr, hlen', by rw [h14]; exact hdrop, hpad_len,
        ⟨cs, { runs := linkConfigRuns_append_normal body.runs hrun_es
               kept := hkept', inv := inv', solicit_at := hsol', cap_fresh := ⟨hcap', hfresh⟩,
               quiet := by unfold Quiet; rw [show s'.now = s.now by rw [hs'_f]]; exact hquiet,
               ns_late := by unfold NsLate; rw [show s'.now = s.now by rw [hs'_f]]; exact hlate,
               quiet_next := by unfold QuietNext; rw [show s'.now = s.now by rw [hs'_f]]; exact hqn }⟩,
        linkConfig_at_of_normal_time_eq (cs := cs) (by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]),
        hon _ le_rfl, hon _ (Nat.le_succ _), linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core hkept') (by simp) (by simp)⟩
    · intro hlat now s' hwant hguard
      subst hlat
      obtain ⟨hcond, -, -, hnot⟩ := header_v4_post.later_case rfl
      exact linkConfig_header_v4_later (hdeps c) inv rq a hhop ho hcond hnot now hwant hguard
    · intro f heq now
      subst heq
      change LinkEffect.headerAnswer Mem s rq = _ at ho
      obtain ⟨esF, qF, hrunsF, hsilF, hclkF, hndF, invF, hfreshF, hstep⟩ : ∃ esF qF,
          Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c) esF qF ∧
          (∀ e ∈ esF, LinkSilentUntimed c e) ∧
          qF.arp.clock = cs.state.arp.clock ∧ qF.nd = cs.state.nd ∧ StateInv c s qF ∧
          (∀ ea ∈ qF.arp.table, qF.arp.clock < ea.2 + c.station.timeout) ∧
          _root_.Link.Calls.Step c qF
            (.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)) qF := by
        cases (LinkEffect.header_effect Mem s rq _).mp ho with
        | disabledV6 dis => obtain ⟨⟨_, h⟩, -⟩ := dis; rw [hhop] at h; cases h
        | tooLarge _ big =>
          rw [hhop] at big
          have hgt : c.deviceMtu < rq.bytes.val := by
            rw [inv.device_mtu_eq]; change rq.bytes > s.device_mtu at big; scalar_tac
          exact ⟨[], cs.state, .nil rfl, by simp, rfl, rfl, inv, hfresh,
            ⟨Or.inl ⟨rfl, Or.inl ⟨by simp [a.property], hgt⟩⟩, rfl⟩⟩
        | v6 _ _ _ hop' _ => rw [hhop] at hop'; cases hop'
        | v4 _ _ hop' send =>
          rw [hhop] at hop'; cases hop'
          obtain ⟨failure, readFailure, reflects⟩ := resolution_failed4_read s a
          have ⟨refusal, er, reason⟩ : f = .LocalNetwork ∧ Link.destination Mem s (.V4 a) = ok none ∧
              ((∃ row ∈ s.neighbours.val, row.kept = .Empty ∧
                row.address = core.num.U32.from_be_bytes a ∧ s.now.val < row.until.val) ∨
                s.addresses_len = 0#usize) := by
            cases send with
            | failed dest failed =>
              rw [readFailure] at failed; cases Result.ok_injective failed
              exact ⟨rfl, dest, Or.inl (reflects.mp rfl)⟩
            | unaddressed dest _ unaddressed => exact ⟨rfl, dest, Or.inr unaddressed⟩
          subst refusal
          obtain ⟨hne_bc, hne_mc, hnot_held⟩ := destination_v4_none_spec s a inv.nb_nodup inv.nb_used_bound inv.nb_hint_valid er
          have octets := bytes4_from_be_bytes a
          obtain ⟨esU, q1, hrunsU, hsilU, hclkU, haddrU, hndU, inv1, hfresh1, hnone⟩ :=
            inv.forget_unkept (core.num.U32.from_be_bytes a)
              (fun m hm hmr hmu haddr => hnot_held m hm haddr ⟨hmr, hmu⟩) hfresh
          have eligible : q1.addrs4 = [] ∨ q1.ArpCoolingDown (a.val.map _root_.Link.ofWire) := by
            rcases reason with cooling | absent
            · right; rw [← octets]; exact (inv1.arp_coolingDown_iff _).mpr cooling
            · left; rw [haddrU]; exact addrs4_nil inv (by simp [absent])
          have missing : ¬ ∃ ea ∈ q1.arp.table, ea.1.pro = _root_.Link.Eth.etherTypeIPv4 ∧
              ea.1.spa = a.val.map _root_.Link.ofWire := by
            rintro ⟨ea, member, _, value⟩; exact hnone ea member (by rwa [octets])
          exact ⟨esU, q1, hrunsU, hsilU, hclkU, hndU, inv1, hfresh1,
            ⟨Or.inr (Or.inl ⟨rfl, by simp [a.property], hne_bc, hne_mc, missing, eligible⟩), rfl⟩⟩
      let ev := _root_.Link.Calls.Ev.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)
      have hrun_es : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c) (esF ++ [ev]) qF :=
        runs_append hrunsF (runs_single hstep)
      have hbF : esF.flatMap (_root_.Link.Calls.rfc c).below = [] :=
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsilF e he).below_nil)
      have haF : esF.flatMap (_root_.Link.Calls.rfc c).above = [] :=
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsilF e he).above_nil)
      have huF : esF.flatMap (_root_.Link.Calls.rfc c).up = [] :=
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsilF e he).up_nil)
      have hdF : esF.flatMap (_root_.Link.Calls.rfc c).down = [] :=
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsilF e he).down_nil)
      have hkept' := linkConfigKept_extend_normal body.runs hrun_es body.kept
        (xs := [.above (.request rq), .up (.never f)])
        (by rw [List.flatMap_append, hbF]; simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by rw [List.flatMap_append, haF]; simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readAddress, hhop])
        (by rw [List.flatMap_append, huF]; simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading])
        (by rw [List.flatMap_append, hdF]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      have hon : Machines.Calls.OnTime (linkConfigRfc c₀) l ((esF ++ [ev]).map LinkConfigEv.normal)
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) := by
        rw [linkConfig_clock_eq_max body.runs inv now]
        exact linkConfig_onTime_of_cleanAt body.runs hrun_es inv invF hquiet (le_max_left _ _)
          (by rw [hclkF, inv.clock_eq]; exact le_max_left _ _)
          (fun hcl => cleanAt_of_nd_eq hcl (le_of_eq hclkF.symm)
            (by rw [hndF]; exact nd_with_missed_false hcl.1) (by rw [hndF]; exact hcl.1) rfl rfl)
      have hquietF : Quiet c s qF := by intro h1 h2; rw [hndF] at h1 h2 ⊢; exact hquiet h1 h2
      have hlateF : NsLate s qF := by intro h1; rw [hndF] at h1 ⊢; exact hlate h1
      have hqnF : QuietNext c s qF := by intro h1; rw [hndF] at h1 ⊢; exact hqn h1
      refine ⟨(esF ++ [ev]).map LinkConfigEv.normal,
        ⟨{ cs with state := qF }, { runs := linkConfigRuns_append_normal body.runs hrun_es
                                    kept := hkept', inv := invF, solicit_at := hsol,
                                    cap_fresh := ⟨hcap, hfreshF⟩, quiet := hquietF,
                                    ns_late := hlateF, quiet_next := hqnF }⟩,
        linkConfig_at_of_normal_time_eq (cs := cs) (fun e he => ?_), hon, linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core hkept') (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | rfl <;> exact ⟨_, rfl⟩) (by simp)⟩
      rcases List.mem_append.mp he with h1 | h2
      · exact Or.inl (hsilF e h1).time_eq
      · simp only [List.mem_singleton] at h2; subst h2
        left; simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
  | V6 a =>
    obtain ⟨o, header_v6_post⟩ := LinkLayerNdWire.header_v6_spec inv rq a hhop
    have ho := header_v6_post.run
    refine ⟨o, ho, ?_, ?_, ?_⟩
    · intro hd heq
      subst heq
      obtain ⟨rfl, hle_mtu, -, -, -, -⟩ := header_v6_post.now _ rfl
      have hmtu_le : s.nd.link_mtu.val ≤ c₀.station.deviceMtu := by
        change s.nd.link_mtu.val ≤ c.station.deviceMtu
        rw [inv.station_device_mtu_eq]; exact inv.mtu_bounds.2
      refine ⟨by dsimp only; rw [h14]; omega, by dsimp only; rw [h60]; omega, ?_,
        fun f selected => ⟨f, by cases selected <;> rfl, fun now => hnow_devref _ now f⟩⟩
      intro now out hout_ge hout_eq
      obtain ⟨s1, out', es, q1, wrap_v6_full_post⟩ :=
        wrap_v6_full inv rq a hhop _ ho now out hout_ge hout_eq
      have hwr := wrap_v6_full_post.run
      have hsol1 : SolicitAtInv s1 := by
        have hw_rs : rsFields s1.nd = rsFields s.nd := by
          change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = ok (s1, out') at hwr
          unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Link.wrap_resolved at hwr
          rw [inv.medium] at hwr; simp only [Std.bind_ok, hhop] at hwr
          obtain ⟨od, s_d, hdest, hwr⟩ := bind_pair_ok_elim hwr
          have hsd_eq : s_d = { s with medium := .Ethernet, neighbour_hint := s_d.neighbour_hint } := by
            unfold Link.destination_for_send at hdest
            obtain ⟨_, slot, -, hdest⟩ := bind_pair_ok_elim hdest
            split at hdest
            · obtain ⟨self1, hrem, hdest⟩ := bind_ok_elim hdest
              rw [ok.injEq, Prod.mk.injEq] at hdest
              rw [← hdest.2, ((LinkEffect.remember_neighbour_effect Mem _ self1 slot).mp hrem).frame]
            · rw [ok.injEq, Prod.mk.injEq] at hdest; rw [← hdest.2]
          cases od with
          | none => rw [ok.injEq, Prod.mk.injEq] at hwr; rw [← hwr.1, hsd_eq]
          | some _ =>
            dsimp only at hwr; rw [call_time_eq] at hwr
            have hsd_med : s_d.medium = .Ethernet := by rw [hsd_eq]
            rw [hsd_med] at hwr
            simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, lift, Std.bind_ok] at hwr
            obtain ⟨s2, hw6, hwr⟩ := bind_ok_elim hwr
            obtain ⟨_, -, hwr⟩ := bind_ok_elim hwr
            obtain ⟨_, -, hwr⟩ := bind_ok_elim hwr
            have result := Prod.mk.inj (Library.ok_inj hwr)
            rw [← result.1]
            have h2 : s_d.nd = s.nd := by rw [hsd_eq]
            simpa [rsFields, h2] using wrapping6_rs_eq hw6
        exact solicitAtInv_of_rsFields hw_rs hsol
      have hpad_len : (Machines.Calls.pad MIN_FRAME.val out'.val).length ≤ max 60 (14 + c₀.station.deviceMtu) := by
        rw [Machines.Calls.pad_length, h60]
        change max 60 out'.length ≤ max 60 (14 + c.station.deviceMtu)
        rw [inv.station_device_mtu_eq]
        have := inv.mtu_bounds.2
        rw [wrap_v6_full_post.len_eq]; rw [h14] at hout_ge hout_eq; omega
      obtain ⟨es_all, _, fpost⟩ :=
        finish_linkConfigRel body wrap_v6_full_post.runs (now := now)
          (xs := [.above (.unit rq (out.val.drop HEADER.val)),
                  .down (.unit () (Machines.Calls.pad MIN_FRAME.val out'.val))])
          (by simpa [Machines.Calls.tookBelow] using wrap_v6_full_post.below_nil)
          (by simpa [Machines.Calls.tookAbove, linkReading, readAddress, hhop, h14] using wrap_v6_full_post.above_eq)
          (by have hu := wrap_v6_full_post.up_nil; dsimp only [c] at hu; simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, hu])
          (by rw [wrap_v6_full_post.down_eq]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, linkReading, h60])
          wrap_v6_full_post.time_ok wrap_v6_full_post.inv hsol1
          (LinkLayerResCap.wrap_preserves_resolution_capacity inv hcap hwr)
          wrap_v6_full_post.clock_eq wrap_v6_full_post.clean
      have hnext : Machines.Calls.OnTime (linkConfigRfc c₀) l (es_all.map LinkConfigEv.normal)
          ((linkConfigRfc c₀).clock l now + 1) ((linkConfigRfc c₀).clock l now + 1) := by
        rw [linkConfig_clock_eq_max body.runs inv now]
        refine linkConfig_onTime_of_cleanAt body.runs fpost.runs inv fpost.inv hquiet
          ((le_max_left _ _).trans (Nat.le_succ _)) ?_
          (fun hcl => fpost.clean_from _ (wrap_v6_full_post.clock_eq.le.trans (Nat.le_succ _))
            (wrap_v6_full_post.clean_next hquiet hcl))
        rw [fpost.inv.clock_eq, ← wrap_v6_full_post.inv.clock_eq, wrap_v6_full_post.clock_eq]
        exact Nat.le_succ _
      exact ⟨s1, out', es_all.map LinkConfigEv.normal, hwr, wrap_v6_full_post.len_eq,
        by rw [h14]; exact wrap_v6_full_post.drop_eq, hpad_len, fpost.rel, fpost.at_time, fpost.on_time, hnext,
        linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp) (by simp)⟩
    · intro hlat now s' hwant hguard
      subst hlat
      obtain ⟨-, hcond6⟩ := header_v6_post.later rfl
      exact linkConfig_header_v6_later (hdeps c) inv rq a hhop ho hcond6 now hwant hguard
    · intro f heq now
      subst heq
      have hstep := header_v6_post.never f rfl
      let ev := _root_.Link.Calls.Ev.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)
      have hrun_es : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c) [ev] cs.state :=
        runs_single hstep
      have hkept' := linkConfigKept_extend_normal body.runs hrun_es body.kept
        (xs := [.above (.request rq), .up (.never f)])
        (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readAddress, hhop])
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading])
        (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      have hon : Machines.Calls.OnTime (linkConfigRfc c₀) l ([ev].map LinkConfigEv.normal)
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) := by
        rw [linkConfig_clock_eq_max body.runs inv now]
        exact linkConfig_onTime_of_cleanAt body.runs hrun_es inv inv hquiet (le_max_left _ _)
          (by rw [inv.clock_eq]; exact le_max_left _ _) id
      exact ⟨[ev].map LinkConfigEv.normal,
        ⟨cs, { runs := linkConfigRuns_append_normal body.runs hrun_es
               kept := hkept', inv := inv, solicit_at := hsol, cap_fresh := ⟨hcap, hfresh⟩,
               quiet := hquiet, ns_late := hlate, quiet_next := hqn }⟩,
        linkConfig_at_of_normal_time_eq (cs := cs) (by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]), hon, linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core hkept') (by simp) (by simp)⟩

/-- `MeetsRfc.header` for the evolving Link relation `LinkConfigRel c₀`. -/
theorem linkConfigRel_header_spec {c₀ : _root_.Link.Calls.Config}
    (hdeps : ∀ c : _root_.Link.Calls.Config, TopDeps c)
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (rq : fictionet_interface_packets.Frame U32) (hrel : LinkConfigRel c₀ s l h) :
    ∃ o prepared, linkLayer.header s rq = ok (o, prepared) ∧ LinkConfigRel c₀ prepared l h ∧
      linkLayer.header prepared rq = ok (o, prepared) ∧
      (∀ hd, o = .Now hd →
        hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        hd.least.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          out.length - hd.len.val = rq.bytes.val →
          ∃ s' out' es, linkLayer.wrap prepared now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            (Machines.Calls.pad hd.least.val out'.val).length ≤ max 60 (14 + c₀.station.deviceMtu) ∧
            LinkConfigRel c₀ s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) l es
              ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
            ∀ e ∈ es, ¬ e.IsSetting) ∧
        ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool), ∃ g,
            Machines.Calls.headerRefusal linkLayer prepared hd.len selected f = ok g ∧ ∀ now : U64,
          ∃ es, LinkConfigRel c₀ prepared (l ++ es)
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
        LinkConfigRel c₀ prepared (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        ∀ e ∈ es, ¬ e.IsSetting) := by
  obtain ⟨answer, before, _⟩ := linkConfig_header_answer_spec hdeps rq hrel
  have read := (LinkEffect.header_effect Mem s rq answer).mp before
  obtain ⟨cs, related⟩ := hrel
  obtain ⟨prepared, header, stable, frame, coh⟩ :=
    LinkLayerArp.header_from_run_stable s rq (LinkLayerArp.LinkCoherent.of_stateInv related.inv) answer read
  have stillRelated : LinkConfigRel c₀ prepared l h :=
    ⟨cs, { runs := related.runs, kept := related.kept,
           inv := by rw [frame]; exact LinkLayerArp.stateInv_with_hint related.inv _ (by rwa [← frame]),
           solicit_at := by rw [frame]; exact related.solicit_at,
           cap_fresh := by rw [frame]; exact related.cap_fresh,
           quiet := by rw [frame]; exact related.quiet,
           ns_late := by rw [frame]; exact related.ns_late,
           quiet_next := by rw [frame]; exact related.quiet_next }⟩
  obtain ⟨answer', answerEq, nowCase, laterCase, neverCase⟩ := linkConfig_header_answer_spec hdeps rq stillRelated
  have same := LinkEffect.header_answer_of_ok Mem prepared prepared rq answer stable
  rw [same, ok.injEq] at answerEq; subst answer'
  refine ⟨answer, prepared, header, stillRelated, stable, fun hd now => ?_, ?_, neverCase⟩
  · obtain ⟨len, least, sent, refused⟩ := nowCase hd now
    refine ⟨len, least, fun now out room size => ?_, refused⟩
    obtain ⟨s', out', es, ran, length, kept, wire, rel, at', on, -, plain⟩ := sent now out room size
    exact ⟨s', out', es, ran, length, kept, wire, rel, at', on, plain⟩
  intro later now wanted want condition
  have leave := LinkEffect.header_without_destination Mem s rq answer read (fun hd h => by rw [later] at h; cases h)
  rw [leave, ok.injEq, Prod.mk.injEq] at header
  obtain ⟨-, rfl⟩ := header
  apply laterCase later now wanted want
  rcases condition with empty | ⟨waiting, checked⟩
  · exact Or.inl empty
  · exact Or.inr (LinkEffect.header_answer_of_ok Mem wanted waiting rq .Later checked)

/-- A sent packet leaves nothing late, at the time of the call or the time after: the rules that
could still be met then before the packet can be met then after it. -/
theorem linkConfigRel_wrap_next_spec {c₀ : _root_.Link.Calls.Config}
    (hdeps : ∀ c : _root_.Link.Calls.Config, TopDeps c)
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (rq : fictionet_interface_packets.Frame U32) (hrel : LinkConfigRel c₀ s l h)
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} {prepared : ArrayLink}
    (asked : linkLayer.header s rq = ok (.Now hd, prepared)) (now : U64) (out : Slice U8)
    (room : hd.len.val ≤ out.length) (size : out.length - hd.len.val = rq.bytes.val) :
    ∃ s' out' es, linkLayer.wrap prepared now rq out = ok (s', out') ∧
      LinkConfigRel c₀ s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
        .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now + 1) ((linkConfigRfc c₀).clock l now + 1) := by
  obtain ⟨answer, prepared', again, related, repeated, -⟩ := linkConfigRel_header_spec hdeps rq hrel
  rw [asked, ok.injEq, Prod.mk.injEq] at again
  obtain ⟨rfl, rfl⟩ := again
  obtain ⟨answer', read, sends, -⟩ := linkConfig_header_answer_spec hdeps rq related
  rw [LinkEffect.header_answer_of_ok Mem prepared prepared rq _ repeated, ok.injEq] at read
  subst read
  obtain ⟨-, -, sent, -⟩ := sends hd rfl
  obtain ⟨s', out', es, ran, -, -, -, rel, at', on, next, -⟩ := sent now out room size
  exact ⟨s', out', es, ran, rel, at', on, next⟩

end LinkLayerForm
