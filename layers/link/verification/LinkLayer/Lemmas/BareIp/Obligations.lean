import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.Header
import LinkLayer.Effect.PullPop
import LinkLayer.Lemmas.BareIp.FrameTactic
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.BareIp.Inv
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls

/-! # Bare IP (`Medium::Ip`) refinement of `Link<Arrays>` against `Link.Calls.rfc` -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerBareIp

/-! ## Section 4: `MeetsRfc` obligations for bare IP -/

theorem bare_arrive {c : _root_.Link.Calls.Config} {s l h} (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8)) (hrel : BareIpRel c s l h) :
    ∃ a s', linkTakes.arrive s now below = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => True) below a ∧
      ((∃ es, BareIpRel c s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
        (a = .Held → Machines.Calls.HeldThen linkTakes (_root_.Link.Calls.rfc c)
          (fun _ _ => True) (BareIpRel c) s' (l ++ es) (h ++ [.below below]) now) ∧
        ∀ x, a = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
          BareIpRel c s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∨
       (a = .Done ∧ Machines.Calls.OwesPrepare linkTakes s now ∧
        (_root_.Link.Calls.rfc c).controlOnly l (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        ∃ es, BareIpRel c s' (l ++ es) (h ++ [.offered below]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now))) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  have harr_eq : linkTakes.arrive s now below =
      (do let a ← arrive_ip below.bytes (decide (s.device_mtu < nd.MIN_LINK_MTU)); ok (a, s)) := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem s now below = _
    have hm := inv.medium
    have hlim : ¬ Slice.len below.bytes > s.receive_limit := by
      rw [inv.receive_limit_eq]; exact LinkEffect.slice_len_not_gt_max below.bytes
    have hs_ip : { s with medium := .Ip } = s := by cases s; simp only at hm; subst hm; rfl
    rw [LinkEffect.arrive_ip_eq Mem s now (callNow now) below (LinkLayerState.call_time_eq now) hm hlim, hs_ip]
  let raw := below.bytes.val.map _root_.Link.ofWire
  have href_helper : ∀ (a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device)
      (es : List _root_.Link.Calls.Ev),
      BareIpRel c s (l ++ es) (h ++ .below below :: Machines.Calls.answer a) →
      ∀ x, a = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s now why = ok s'' ∧
        BareIpRel c s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now) := by
    intro a es hrel' x ha why _
    subst ha
    obtain ⟨q', hrun', hkept', inv'⟩ := hrel'
    have hst : _root_.Link.Calls.Step c q' (.station .taken) q' :=
      LinkStep.station_iff.mpr ⟨q'.arp, q'.nd.missedDeadline, { station := rfl, missed := rfl, next := by cases q'; rfl, ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inl rfl }⟩
    have hrun'' := LinkLayerState.runs_append hrun' (LinkLayerProgress.runs_single_step hst)
    have hkept'' : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading
        (l ++ es ++ [.station .taken])
        ((h ++ .below below :: Machines.Calls.answer (.Up x)) ++ [.above (.refusal why)]) :=
      bare_kept_extend hrun' (LinkLayerProgress.runs_single_step hst) hkept'
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
        (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    rw [List.append_assoc] at hkept''
    exact ⟨s, [.station .taken], rfl, ⟨q', hrun'', by simpa [List.append_assoc] using hkept'', inv'⟩,
      fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
      bare_onTime hrun'' inv' _ _⟩
  unfold arrive_ip at harr_eq
  cases hbytes : below.bytes.val with
  | nil =>
    have hemp : core.slice.Slice.is_empty below.bytes = ok true := by
      simp [core.slice.Slice.is_empty, Slice.length, hbytes]
    rw [hemp, Std.bind_ok, ite_eq_left rfl, Std.bind_ok] at harr_eq
    have hst : _root_.Link.Calls.Step c q (.bareIpIn raw none) q := ⟨inv.bareIp_true, rfl, by simp [raw, hbytes]⟩
    have hrun' := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hst)
    have hkept' := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hst) hkept (xs := [.below below])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
      (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    have hrel' : BareIpRel c s (l ++ [.bareIpIn raw none]) (h ++ .below below :: Machines.Calls.answer .Done) :=
      ⟨q, hrun', hkept', inv⟩
    exact ⟨.Done, s, harr_eq, trivial, Or.inl ⟨[.bareIpIn raw none], hrel',
      fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
      bare_onTime hrun' inv _ _, (fun hc => by cases hc), href_helper .Done _ hrel'⟩⟩
  | cons b0 rest =>
    have hne : core.slice.Slice.is_empty below.bytes = ok false := by
      simp [core.slice.Slice.is_empty, Slice.length, hbytes]
    have hidx0 : Slice.index_usize below.bytes 0#usize = ok b0 := by
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, hbytes]
    obtain ⟨v, hshr, hvv⟩ := LinkStationSend.ok_of_spec (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
    have hv_val : v.val = b0.val / 16 := by simpa [Nat.shiftRight_eq_div_pow] using hvv.1
    rw [hne, Std.bind_ok, ite_eq_right (show ¬ (false = true) by decide), hidx0, Std.bind_ok, hshr, Std.bind_ok] at harr_eq
    have hb0_of : (_root_.Link.ofWire b0).toNat = b0.val := by
      simp [_root_.Link.ofWire]
    by_cases hv4 : b0.val / 16 = 4
    · split at harr_eq
      · simp only [input_of, IPV4, Std.bind_ok, ↓reduceIte] at harr_eq
        have hst : _root_.Link.Calls.Step c q (.bareIpIn raw (some (.ipv4 raw .unicast))) q :=
          ⟨inv.bareIp_true, rfl, by simp [raw, hbytes, hb0_of, hv4]⟩
        have hrun' := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hst)
        have hkept' := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hst) hkept
          (xs := .below below :: Machines.Calls.answer (.Up (.Packet (.Ipv4 below.bytes .Unicast))))
          (by simp [Machines.Calls.answer, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
          (by simp [Machines.Calls.answer, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.answer, Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
          (by simp [Machines.Calls.answer, Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        have hrel' : BareIpRel c s (l ++ [.bareIpIn raw (some (.ipv4 raw .unicast))])
            (h ++ .below below :: Machines.Calls.answer (.Up (.Packet (.Ipv4 below.bytes .Unicast)))) :=
          ⟨q, hrun', hkept', inv⟩
        exact ⟨.Up (.Packet (.Ipv4 below.bytes .Unicast)), s, harr_eq, trivial, Or.inl ⟨[.bareIpIn raw (some (.ipv4 raw .unicast))], hrel',
          fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          bare_onTime hrun' inv _ _, (fun hc => by cases hc), href_helper _ _ hrel'⟩⟩
      · change 6 = b0.val / 16 at hv_val; omega
      · rename_i hne4 _; exact absurd (UScalar.eq_of_val_eq (by rw [hv_val, hv4]; rfl)) hne4
    · by_cases hv6 : b0.val / 16 = 6
      · split at harr_eq
        · change 4 = b0.val / 16 at hv_val; omega
        · by_cases hdis : s.device_mtu.val < 1280
          · have hdis_b : decide (s.device_mtu < nd.MIN_LINK_MTU) = true := by
              have : s.device_mtu < nd.MIN_LINK_MTU := by
                change s.device_mtu.val < nd.MIN_LINK_MTU.val; simp [nd.MIN_LINK_MTU]; exact hdis
              exact decide_eq_true this
            rw [hdis_b] at harr_eq
            simp only [↓reduceIte, Std.bind_ok] at harr_eq
            have hqdis : q.nd.ipv6Disabled = true := by
              rw [inv.nd_ipv6_disabled]; exact decide_eq_true hdis
            have hst : _root_.Link.Calls.Step c q (.bareIpIn raw none) q :=
              ⟨inv.bareIp_true, rfl, by simp [raw, hbytes, hb0_of, hv6, hqdis]⟩
            have hrun' := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hst)
            have hkept' := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hst) hkept (xs := [.below below])
              (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
              (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
            have hrel' : BareIpRel c s (l ++ [.bareIpIn raw none]) (h ++ .below below :: Machines.Calls.answer .Done) :=
              ⟨q, hrun', hkept', inv⟩
            exact ⟨.Done, s, harr_eq, trivial, Or.inl ⟨[.bareIpIn raw none], hrel',
              fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
              bare_onTime hrun' inv _ _, (fun hc => by cases hc), href_helper .Done _ hrel'⟩⟩
          · have hdis_b : decide (s.device_mtu < nd.MIN_LINK_MTU) = false := by
              have : ¬ (s.device_mtu < nd.MIN_LINK_MTU) := by
                intro hlt; have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [nd.MIN_LINK_MTU] at this; exact hdis this
              exact decide_eq_false this
            rw [hdis_b] at harr_eq
            simp only [Bool.false_eq_true, ↓reduceIte, input_of, IPV4, IPV6, Std.bind_ok,
              show ¬ (0x86dd#u16 = 0x0800#u16) by decide, not_true_eq_false, decide_false] at harr_eq
            have hqdis : q.nd.ipv6Disabled = false := by
              rw [inv.nd_ipv6_disabled]; exact decide_eq_false hdis
            have hst : _root_.Link.Calls.Step c q (.bareIpIn raw (some (.ipv6 raw false))) q :=
              ⟨inv.bareIp_true, rfl, by simp [raw, hbytes, hb0_of, hv6, hqdis]⟩
            have hrun' := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hst)
            have hkept' := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hst) hkept
              (xs := .below below :: Machines.Calls.answer (.Up (.Packet (.Ipv6 below.bytes false))))
              (by simp [Machines.Calls.answer, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
              (by simp [Machines.Calls.answer, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.answer, Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
              (by simp [Machines.Calls.answer, Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
            have hrel' : BareIpRel c s (l ++ [.bareIpIn raw (some (.ipv6 raw false))])
                (h ++ .below below :: Machines.Calls.answer (.Up (.Packet (.Ipv6 below.bytes false)))) :=
              ⟨q, hrun', hkept', inv⟩
            exact ⟨.Up (.Packet (.Ipv6 below.bytes false)), s, harr_eq, trivial, Or.inl ⟨[.bareIpIn raw (some (.ipv6 raw false))], hrel',
              fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
              bare_onTime hrun' inv _ _, (fun hc => by cases hc), href_helper _ _ hrel'⟩⟩
        · rename_i _ hne6; exact absurd (UScalar.eq_of_val_eq (by rw [hv_val, hv6]; rfl)) hne6
      · split at harr_eq
        · exact absurd (by change 4 = b0.val / 16 at hv_val; omega) hv4
        · exact absurd (by change 6 = b0.val / 16 at hv_val; omega) hv6
        · rw [Std.bind_ok] at harr_eq
          have hst : _root_.Link.Calls.Step c q (.bareIpIn raw none) q :=
            ⟨inv.bareIp_true, rfl, by simp [raw, hbytes, hb0_of, hv4, hv6]⟩
          have hrun' := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hst)
          have hkept' := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hst) hkept (xs := [.below below])
            (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
            (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          have hrel' : BareIpRel c s (l ++ [.bareIpIn raw none]) (h ++ .below below :: Machines.Calls.answer .Done) :=
            ⟨q, hrun', hkept', inv⟩
          exact ⟨.Done, s, harr_eq, trivial, Or.inl ⟨[.bareIpIn raw none], hrel',
            fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
            bare_onTime hrun' inv _ _, (fun hc => by cases hc), href_helper .Done _ hrel'⟩⟩

theorem bare_pull {c : _root_.Link.Calls.Config} {s l h} (now : U64)
    (hrel : BareIpRel c s l h) :
    ∃ p s' es, linkTakes.pull s now = ok (p, s') ∧
      BareIpRel c s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
      ∀ x, p = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
        BareIpRel c s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  change ∃ p s' es, fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = ok (p, s') ∧ _
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
  by_cases hfast : (s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hfast)]
    exact ⟨.Nothing, s, [], rfl, ⟨q, by simpa using hrun, by simpa [Machines.Calls.pulled] using hkept, inv⟩,
      (fun _ hc => by cases hc), bare_onTime (es := []) (by simpa using hrun) inv _ _, (fun _ hc => by cases hc)⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hfast)]
    unfold Link.pull_owed
    obtain ⟨hadv, hnow1, hstep_t, inv1⟩ := bare_tick inv now
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    let q1 : _root_.Link.Calls.State := q.at now1.val
    change now1.val = max s.now.val (min now.val (U64.max - 1)) at hnow1
    change BareIpInv c s1 q1 at inv1
    have htm : (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s1 := by
      split_ifs; exact bare_timers_noop inv1; rfl
    have arp : (if s1.now ≥ s1.arp_due then Link.fail_due_arp Mem s1 s1.now else ok s1) = ok s1 := by
      split_ifs
      · exact fail_due_arp_empty s1 s1.now (fun n member => (inv1.nb_empty n member).1)
      · rfl
    rw [hadv, Std.bind_ok, htm, Std.bind_ok, arp, Std.bind_ok]
    have hclk_eq := bare_clock_eq_max hrun inv now
    by_cases h0 : s1.owed_up_len = 0#usize
    · rw [ite_eq_left h0]
      have hrun1 := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hstep_t)
      have hkept1 := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hstep_t) hkept (xs := [])
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      exact ⟨.Nothing, s1, [.tick now1.val], rfl, ⟨q1, hrun1, hkept1, inv1⟩,
        fun e he => by rw [hclk_eq]; simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
        bare_onTime hrun1 inv1 _ _, fun _ hc => by cases hc⟩
    · rw [ite_eq_right h0]
      have hpos : 0 < s1.owed_up_len.val := by
        have : s1.owed_up_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e); omega
      obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s1.owed_up.to_slice s1.owed_up_start
          (by simpa [Slice.length, Array.val_to_slice, s1.owed_up.property] using inv1.owed_up_start_lt))
      obtain ⟨st1, hst1, hst1v⟩ := LinkLayerState.after_spec s1.owed_up_start 32#usize
        inv1.owed_up_start_lt (by scalar_tac)
      have hst1_mod : st1.val = (s1.owed_up_start.val + 1) % 32 := hst1v
      obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec
        (Usize.sub_spec (x := s1.owed_up_len) (y := 1#usize) (by scalar_tac))
      have hlen1_val : len1.val + 1 = s1.owed_up_len.val := by
        have : (1#usize).val = 1 := rfl; omega
      have hring_cons : ringElems s1.owed_up.val s1.owed_up_start.val s1.owed_up_len.val 32 =
          item :: ringElems s1.owed_up.val st1.val len1.val 32 := by
        have hitem_getD : s1.owed_up.val.getD (s1.owed_up_start.val % 32) default = item := by
          rw [Nat.mod_eq_of_lt inv1.owed_up_start_lt, LinkStationSend.getD_eq _ _ _ (by rw [s1.owed_up.property]; exact inv1.owed_up_start_lt)]
          simp only [Array.val_to_slice] at hitemv
          exact hitemv.symm
        unfold ringElems
        rw [show s1.owed_up_len.val = len1.val + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, hitem_getD, List.cons.injEq, true_and]
        apply List.map_congr_left
        intro j _; simp only [Function.comp_def, hst1_mod]
        congr 1; omega
      let s2 : ArrayLink := { s1 with owed_up_start := st1, owed_up_len := len1 }
      let q2 : _root_.Link.Calls.State :=
        { q1 with nd := { q1.nd with owedUp := (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 32).map readOwedUp } }
      have hstep_up : _root_.Link.Calls.Step c q1 (.up (readOwedUp item) none) q2 :=
        ⟨[], (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 32).map readOwedUp,
          by rw [inv1.owed_up_eq, hring_cons]; rfl, by simp [inv1.bareIp_true, q2]⟩
      have inv2 : BareIpInv c s2 q2 :=
        (LinkBareIpFrame.inv_frame inv1 [.owedUpStart, .owedUpLen] [.ndOwedUp]
          (by frame_same [hst1_mod])
          (by frame_same)
          (by
            bare_frame_rest
            case owedUpStartLt =>
              change st1.val < 32; rw [hst1_mod]; exact Nat.mod_lt _ (by decide)
            case owedUpLenLe =>
              change len1.val ≤ s1.upward_notices.val; have := inv1.owed_up_len_le; omega))
      have hrun2 := LinkLayerState.runs_append hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hstep_up))
      let toIp := queuedNotice item
      have hexec : (do
          let s_up ← Mem.coreconvertAsRefSelf_OwedUpSliceOwedUpInst.as_ref s1.owed_up
          let item0 ← Slice.index_usize s_up s1.owed_up_start
          let width ← Link.up_capacity Mem s1
          let i1 ← after s1.owed_up_start width
          let i2 ← s1.owed_up_len - 1#usize
          let popped ← LinkEffect.retryAfterPop Mem s1 { s1 with owed_up_start := i1, owed_up_len := i2 }
          match item0 with
          | .Address rep => ok (fictionet_core.layer.Pulled.Up (.Address rep), popped)
          | .Parameters par => ok (fictionet_core.layer.Pulled.Up (.Parameters par), popped)
          | .Unreachable hop resolution => do
              let a ← lift (core.num.U128.to_be_bytes hop)
              let s_e ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET ()
              ok (fictionet_core.layer.Pulled.Up (.Unreachable { next_hop := .V6 a, resolution, packet := s_e }), popped)
          | .Unreachable4 hop => do
              let a ← lift (core.num.U32.to_be_bytes hop)
              let s_e ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET ()
              ok (fictionet_core.layer.Pulled.Up (.Unreachable { next_hop := .V4 a, resolution := 0#u64, packet := s_e }), popped)) =
          ok (fictionet_core.layer.Pulled.Up toIp, s2) := by
        rw [mem_owed_up_ref, Std.bind_ok, hitem, Std.bind_ok, up_capacity_spec, Std.bind_ok, hst1, Std.bind_ok, hlen1, Std.bind_ok]
        rw [LinkEffect.retryAfterPop_bare Mem (popped := s2) inv1.medium rfl, Std.bind_ok]
        have empty : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET () =
            ok EMPTY_PACKET.to_slice := rfl
        cases item <;> simp [toIp, queuedNotice, s2, lift, Std.bind_ok, empty]
      have hread_eq : _root_.Link.Calls.linkReading.up (.record toIp) (readOwedUp item) := by
        cases item with
        | Address rep => cases rep <;> rfl
        | Parameters par => rfl
        | Unreachable hop =>
          simp [toIp, queuedNotice, readOwedUp, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkAddressOf,
            LinkLayerNdWire.to_be_bytes16_eq]
        | Unreachable4 hop =>
          simp [toIp, queuedNotice, readOwedUp, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkAddressOf,
            LinkLayerArp.to_be_bytes4_eq]
      have hkept2 := bare_kept_extend hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hstep_up)) hkept
        (xs := Machines.Calls.pulled (.Up toIp))
        (by simp [Machines.Calls.pulled, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.pulled, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.pulled, Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hread_eq])
        (by simp [Machines.Calls.pulled, Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      refine ⟨.Up toIp, s2, [.tick now1.val, .up (readOwedUp item) none], hexec, ⟨q2, hrun2, hkept2, inv2⟩,
        fun e he => by
          rw [hclk_eq]; simp at he; rcases he with rfl | rfl
          · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1]
          · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
        bare_onTime hrun2 inv2 _ _, ?_⟩
      intro x hx why _; cases hx
      have hst_t : _root_.Link.Calls.Step c q2 (.station .taken) q2 :=
        LinkStep.station_iff.mpr ⟨q2.arp, q2.nd.missedDeadline, { station := rfl, missed := rfl, next := (by cases q2; rfl), ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inl rfl }⟩
      have hrun3 := LinkLayerState.runs_append hrun2 (LinkLayerProgress.runs_single_step hst_t)
      have hkept3 := bare_kept_extend hrun2 (LinkLayerProgress.runs_single_step hst_t) hkept2 (xs := [.above (.refusal why)])
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
        (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      exact ⟨s2, [.station .taken], rfl, ⟨q2, hrun3, by rw [Machines.Calls.pulled] at hkept3; simp only [List.append_assoc, List.cons_append, List.nil_append] at hkept3 ⊢; exact hkept3, inv2⟩,
        fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
        bare_onTime hrun3 inv2 _ _⟩

private theorem bare_header_answer {c : _root_.Link.Calls.Config} {s l h}
    (rq : fictionet_interface_packets.Frame U32) (hrel : BareIpRel c s l h) :
    ∃ o, LinkEffect.headerAnswer Mem s rq = ok o ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧ hd.least.val ≤ max 60 (14 + c.station.deviceMtu) ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          _root_.Link.Calls.linkSized rq (out.length - hd.len.val) →
          ∃ s' out' es, linkLayer.wrap s now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            (Machines.Calls.pad hd.least.val out'.val).length ≤ max 60 (14 + c.station.deviceMtu) ∧
            BareIpRel c s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
        ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool), ∃ g,
            Machines.Calls.headerRefusal linkLayer s hd.len selected f = ok g ∧ ∀ now : U64, ∃ es,
          BareIpRel c s (l ++ es) (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
            ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
      (o = .Later → ∀ (now : U64) s', linkLayer.want s now rq = ok s' →
        ((∃ s₀, linkLayer.prepare s₀ now = ok (none, s)) ∨ LinkEffect.headerAnswer Mem s' rq = ok .Later) →
        Machines.Calls.Busy linkTakes s' now ∧ ∀ s'', linkLayer.prepare s' now = ok (none, s'') →
          ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
      (∀ f, o = .Never f → ∀ now : U64, ∃ es,
        BareIpRel c s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  by_cases hdis : LinkEffect.v6DisabledHop s rq.next_hop
  · have hhdr : LinkEffect.headerAnswer Mem s rq = ok (.Never .LocalNetwork) :=
      (LinkEffect.header_effect Mem s rq _).mpr (.disabledV6 hdis)
    refine ⟨.Never .LocalNetwork, hhdr, (fun _ hc => by cases hc), (fun hc => by cases hc), ?_⟩
    intro f hf now; cases hf
    obtain ⟨⟨a, hnh⟩, hlt⟩ := hdis
    have hlt_nat : s.device_mtu.val < 1280 := by
      have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [nd.MIN_LINK_MTU] at this; omega
    have hqdis : q.nd.ipv6Disabled = true := by
      rw [inv.nd_ipv6_disabled]; exact decide_eq_true hlt_nat
    have href : _root_.Link.Calls.SendRefusable c q (_root_.Link.Calls.linkAddressOf rq.next_hop) rq.bytes.val .localNetwork := by
      right; right; left; exact ⟨rfl, by simp [_root_.Link.Calls.linkAddressOf, hnh, a.property], hqdis⟩
    let ev := _root_.Link.Calls.Ev.sendRefused (_root_.Link.Calls.linkAddressOf rq.next_hop) rq.bytes.val .localNetwork
    have hst : _root_.Link.Calls.Step c q ev q := ⟨href, rfl⟩
    have hrun' := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hst)
    have hkept' := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hst) hkept
      (xs := [.above (.request rq), .up (.never .LocalNetwork)])
      (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkSendRefusalOf])
      (by simp [Machines.Calls.downs, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    exact ⟨[ev], ⟨q, hrun', hkept', inv⟩,
      fun e he => by simp at he; subst he; simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
      bare_onTime hrun' inv _ _⟩
  · have mtu : LinkEffect.sendMtu s rq.next_hop = s.device_mtu := by
      cases hnh : rq.next_hop <;> simp [LinkEffect.sendMtu, inv.s_mtu]
    by_cases hbig : rq.bytes > s.device_mtu
    · have hhdr : LinkEffect.headerAnswer Mem s rq = ok (.Never (.TooLarge (LinkEffect.sendMtu s rq.next_hop))) :=
        (LinkEffect.header_effect Mem s rq _).mpr (.tooLarge hdis (by rw [mtu]; exact hbig))
      refine ⟨.Never (.TooLarge (LinkEffect.sendMtu s rq.next_hop)), hhdr, (fun _ hc => by cases hc), (fun hc => by cases hc), ?_⟩
      intro f hf now; cases hf
      have href : _root_.Link.Calls.SendRefusable c q (_root_.Link.Calls.linkAddressOf rq.next_hop) rq.bytes.val .tooLarge := by
        left; refine ⟨rfl, ?_⟩
        cases hnh : rq.next_hop with
        | V4 b => left; exact ⟨by simp [_root_.Link.Calls.linkAddressOf, b.property], by rw [inv.device_mtu_eq.1]; exact hbig⟩
        | V6 b => right; exact ⟨by simp [_root_.Link.Calls.linkAddressOf, b.property], by rw [inv.vars_mtu]; exact hbig⟩
      let ev := _root_.Link.Calls.Ev.sendRefused (_root_.Link.Calls.linkAddressOf rq.next_hop) rq.bytes.val .tooLarge
      have hst : _root_.Link.Calls.Step c q ev q := ⟨href, rfl⟩
      have hrun' := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hst)
      have hkept' := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hst) hkept
        (xs := [.above (.request rq), .up (.never (.TooLarge (LinkEffect.sendMtu s rq.next_hop)))])
        (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkSendRefusalOf])
        (by simp [Machines.Calls.downs, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      exact ⟨[ev], ⟨q, hrun', hkept', inv⟩,
        fun e he => by simp at he; subst he; simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
        bare_onTime hrun' inv _ _⟩
    · have hhdr : LinkEffect.headerAnswer Mem s rq = ok (.Now { len := 0#usize, requested := (), least := 0#usize }) :=
        (LinkEffect.header_effect Mem s rq _).mpr (.bare hdis (by rw [mtu]; exact hbig) inv.medium)
      have hle_mtu : rq.bytes.val ≤ s.device_mtu.val := by have : ¬ (s.device_mtu.val < rq.bytes.val) := hbig; omega
      refine ⟨.Now { len := 0#usize, requested := (), least := 0#usize }, hhdr, ?_, (fun hc => by cases hc), (fun _ hc => by cases hc)⟩
      intro hd hhd; cases hhd
      refine ⟨by simp, by simp, ?_, ?_⟩
      · intro now out _ hsz
        have hlen_out : out.val.length = rq.bytes.val := by
          simpa [_root_.Link.Calls.linkSized, Slice.length] using hsz
        have hwrap : linkLayer.wrap s now rq out = ok (s, out) := by
          change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = _
          unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
          have hm := inv.medium
          have hs_ip : { s with medium := .Ip } = s := by cases s; simp only at hm; subst hm; rfl
          simp [hm, hs_ip]
        let f : _root_.StackBoundary.Frame :=
          ⟨_root_.Link.Calls.linkAddressOf rq.next_hop, out.val.map _root_.Link.ofWire, rq.tos.val⟩
        have hst : _root_.Link.Calls.Step c q (.bareIpOut f) q := by
          refine ⟨inv.bareIp_true, rfl, ?_⟩
          cases hnh : rq.next_hop with
          | V4 b => left; exact ⟨by simp [f, _root_.Link.Calls.linkAddressOf, hnh, b.property], by rw [inv.device_mtu_eq.1]; simp [f, hlen_out]; omega⟩
          | V6 b =>
            have hnot_lt : ¬ (s.device_mtu.val < 1280) := by
              intro hlt
              exact hdis ⟨⟨b, hnh⟩, by change s.device_mtu.val < nd.MIN_LINK_MTU.val; simp [nd.MIN_LINK_MTU]; exact hlt⟩
            have hqdis : q.nd.ipv6Disabled = false := by
              rw [inv.nd_ipv6_disabled]; exact decide_eq_false hnot_lt
            right; exact ⟨by simp [f, _root_.Link.Calls.linkAddressOf, hnh, b.property], hqdis, by simp [f, inv.vars_mtu, hlen_out]; omega⟩
        have hrun' := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hst)
        have hpad0 : Machines.Calls.pad 0 out.val = out.val := by simp [Machines.Calls.pad]
        have hkept' := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hst) hkept
          (xs := [.above (.unit rq (out.val.drop 0)), .down (.unit () (Machines.Calls.pad 0 out.val))])
          (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, f])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, f, hpad0])
        exact ⟨s, out, [.bareIpOut f], hwrap, rfl, rfl,
          by rw [inv.device_mtu_eq.2]; simp [Machines.Calls.pad, hlen_out]; omega,
          ⟨q, hrun', hkept', inv⟩,
          fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          bare_onTime hrun' inv _ _⟩
      · intro f selected
        refine ⟨f, by cases selected <;> rfl, fun now => ?_⟩
        let ev := _root_.Link.Calls.Ev.deviceRefusedSend (_root_.Link.Calls.linkAddressOf rq.next_hop) rq.bytes.val (_root_.Link.Calls.linkSendRefusalOf f)
        have hst : _root_.Link.Calls.Step c q ev q := rfl
        have hrun' := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hst)
        have hkept' := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hst) hkept
          (xs := [.above (.request rq), .down (.request ()), .unsent f, .up (.never f)])
          (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
          (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
        exact ⟨[ev], ⟨q, hrun', hkept', inv⟩,
          fun e he => by simp at he; subst he; simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          bare_onTime hrun' inv _ _⟩

/-! ## Section 5: `call` on bare IP -/

/-- What `bare_address4_spec` gives about `s'`, `q'`. -/
structure BareAddress4SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (rq : fictionet_interface_packets.Address4Request) (s' : ArrayLink) (q' : _root_.Link.Calls.State) : Prop where
  run : Link.address4 Mem s rq = ok s'
  step : _root_.Link.Calls.Step c q (.address4 (readAddress4Request rq)) q'
  inv : BareIpInv c s' q'

theorem bare_address4_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q)
    (rq : fictionet_interface_packets.Address4Request) :
    ∃ s' q', BareAddress4SpecPost c s q rq s' q' := by
  cases rq with
  | Install addr =>
    have hours : ∃ b, Link.ours Mem s addr = ok b ∧ (b = true ↔ addr ∈ s.addresses.val.take s.addresses_len.val) := by
      have hloop : ∀ (k : Nat) (at' : Usize), at'.val ≤ s.addresses_len.val → s.addresses_len.val - at'.val = k →
          ∃ b, Link.ours_loop s.addresses_len addr s.addresses.to_slice at' = ok b ∧
            (b = true ↔ ∃ j, at'.val ≤ j ∧ j < s.addresses_len.val ∧ s.addresses.val[j]? = some addr) := by
        intro k; induction k with
        | zero =>
          intro at' hat hm
          refine ⟨false, ?_, by constructor <;> intro h; cases h; rcases h with ⟨j, h1, h2, -⟩; omega⟩
          rw [Link.ours_loop, ite_eq_right (fun h => by have : at'.val < s.addresses_len.val := h; omega)]
        | succ k ih =>
          intro at' hat hm
          have hlt : at' < s.addresses_len := show at'.val < s.addresses_len.val by omega
          have hat4 : at'.val < 4 := by have := inv.addrs4_len; omega
          obtain ⟨a0, ha0, ha0v⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec s.addresses.to_slice at' (by simp [Slice.length, Array.val_to_slice, s.addresses.property]; exact hat4))
          have ha0_get : s.addresses.val[at'.val]? = some a0 := by
            rw [List.getElem?_eq_getElem (by rw [s.addresses.property]; exact hat4)]; simp only [Array.val_to_slice] at ha0v; rw [ha0v]
          obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (bare_usize_add1_bound (by omega)))
          have hat1e : at1.val = at'.val + 1 := by simpa using hat1v
          by_cases heq : a0 = addr
          · refine ⟨true, ?_, ⟨fun _ => ⟨at'.val, le_refl _, by omega, heq ▸ ha0_get⟩, fun _ => rfl⟩⟩
            rw [Link.ours_loop, ite_eq_left hlt, ha0, Std.bind_ok, ite_eq_left heq]
          · obtain ⟨b, hb, hiff⟩ := ih at1 (by omega) (by omega)
            refine ⟨b, ?_, ?_⟩
            · rw [Link.ours_loop, ite_eq_left hlt, ha0, Std.bind_ok, ite_eq_right heq, hat1, Std.bind_ok]; exact hb
            · constructor
              · intro hbt; obtain ⟨j, hj1, hj2, hjg⟩ := hiff.mp hbt; exact ⟨j, by omega, hj2, hjg⟩
              · rintro ⟨j, hj1, hj2, hjg⟩; apply hiff.mpr
                by_cases hja : j = at'.val
                · subst hja; rw [ha0_get, Option.some.injEq] at hjg; exact absurd hjg heq
                · exact ⟨j, by omega, hj2, hjg⟩
      unfold Link.ours
      obtain ⟨b, hb, hiff⟩ := hloop s.addresses_len.val 0#usize (Nat.zero_le _) (by simp)
      refine ⟨b, by rw [bare_addrs_ref, Std.bind_ok]; exact hb, hiff.trans ?_⟩
      constructor
      · rintro ⟨j, -, hj, hjg⟩
        have h1 : (s.addresses.val.take s.addresses_len.val)[j]? = some addr := by
          rw [List.getElem?_take_of_lt hj]; exact hjg
        exact List.mem_of_getElem? h1
      · intro hmem
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
        have hj_lt : j < s.addresses_len.val := by rw [List.length_take, s.addresses.property] at hj; omega
        have h1 := List.getElem?_eq_getElem hj
        rw [List.getElem?_take_of_lt hj_lt, hget] at h1
        exact ⟨j, Nat.zero_le _, hj_lt, h1⟩
    obtain ⟨b, hb, hb_iff⟩ := hours
    have hmem_iff : ((_root_.Link.Eth.etherTypeIPv4, bytes4 addr) ∈ q.addrs4) ↔ (b = true) := by
      rw [inv.addrs4_eq, List.mem_map, hb_iff]
      constructor
      · rintro ⟨x, hx, heq⟩; have := bare_addrs4_pair_inj heq; rwa [← this]
      · intro h; exact ⟨addr, h, rfl⟩
    by_cases hbt : b = true
    · have hmem : (_root_.Link.Eth.etherTypeIPv4, bytes4 addr) ∈ q.addrs4 := hmem_iff.mpr hbt
      have hst : _root_.Link.Calls.Step c q (.address4 (.install (bytes4 addr))) q := by
        simp [_root_.Link.Calls.Step, hmem]
      refine ⟨s, q, { run := ?_, step := hst, inv := inv }⟩
      unfold Link.address4; dsimp only
      rw [hb, Std.bind_ok, ite_eq_left hbt]
    · have hbf : b = false := by cases b <;> simp at hbt ⊢
      have hnmem : (_root_.Link.Eth.etherTypeIPv4, bytes4 addr) ∉ q.addrs4 := fun h => hbt (hmem_iff.mp h)
      have hlen4 : Slice.len s.addresses.to_slice = 4#usize :=
        UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.addresses.property])
      by_cases hlt4 : s.addresses_len < 4#usize
      · have hlt4n : s.addresses_len.val < 4 := hlt4
        obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec s.addresses.to_slice s.addresses_len addr (by simp [Slice.length, Array.val_to_slice, s.addresses.property]; exact hlt4n))
        obtain ⟨l1, hl1, hl1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := s.addresses_len) (y := 1#usize) (bare_usize_add1_bound (by omega)))
        have hl1e : l1.val = s.addresses_len.val + 1 := by simpa using hl1v
        let arr1 : Std.Array U32 4#usize := arrayMutBack s.addresses sl1
        have harr1_val : arr1.val = s.addresses.val.set s.addresses_len.val addr := by
          have hb1 : sl1.val = s.addresses.val.set s.addresses_len.val addr := by rw [hsl1v, slice_set_val, Array.val_to_slice]
          exact (arrayMutBack_val s.addresses sl1 (by rw [hb1, List.length_set, s.addresses.property])).trans hb1
        have htake1 : arr1.val.take l1.val = s.addresses.val.take s.addresses_len.val ++ [addr] := by
          rw [hl1e, harr1_val]
          apply List.ext_getElem
          · simp [List.length_take, s.addresses.property]; omega
          · intro j hj1 hj2
            have hj_le : j ≤ s.addresses_len.val := by simp [List.length_take, s.addresses.property] at hj1; omega
            by_cases hjeq : j = s.addresses_len.val
            · subst hjeq; simp [List.getElem_take, List.getElem_set_self, List.getElem_append_right, List.length_take, s.addresses.property, Nat.min_eq_left (Nat.le_of_lt hlt4n)]
            · have hjlt : j < s.addresses_len.val := by omega
              simp [List.getElem_take, List.getElem_set_ne (Ne.symm hjeq), List.getElem_append_left, List.length_take, s.addresses.property, Nat.min_eq_left (Nat.le_of_lt hlt4n), hjlt]
        let s_mid : ArrayLink := { s with addresses := arr1, addresses_len := l1 }
        let q' : _root_.Link.Calls.State := { q with addrs4 := q.addrs4 ++ [(_root_.Link.Eth.etherTypeIPv4, bytes4 addr)] }
        have inv_mid : BareIpInv c s_mid q' :=
          (LinkBareIpFrame.inv_frame inv [.addresses, .addressesLen] [.addrs4]
            (by frame_same)
            (by frame_same)
            (by
              bare_frame_rest
              case addrs4Len =>
                change l1.val ≤ 4; omega
              case addrs4Nodup =>
                change (arr1.val.take l1.val).Nodup; rw [htake1, List.nodup_append]
                refine ⟨inv.addrs4_nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
                simp at hy; subst hy; intro heq; subst heq; exact hbt (hb_iff.mpr hx)
              case addrs4Eq =>
                change q.addrs4 ++ [(_root_.Link.Eth.etherTypeIPv4, bytes4 addr)] = (arr1.val.take l1.val).map _
                rw [htake1, List.map_append, inv.addrs4_eq]; rfl))
        have hna := bare_next_arp_max inv_mid
        have hs_re : { s_mid with arp_due := core.num.U64.MAX } = s_mid := by
          dsimp only [s_mid]; have ha := inv.arp_due_max; cases s; simp only at ha; subst ha; rfl
        have hlen_lt : q.addrs4.length < 4 := by
          rw [inv.addrs4_eq, List.length_map, List.length_take, s.addresses.property]; omega
        have hst : _root_.Link.Calls.Step c q (.address4 (.install (bytes4 addr))) q' := by
          simp [_root_.Link.Calls.Step, bytes4_length, hnmem, inv.maxAddrs4_eq, show ¬ (4 ≤ q.addrs4.length) by omega, q']
        refine ⟨s_mid, q', { run := ?_, step := hst, inv := inv_mid }⟩
        unfold Link.address4; dsimp only
        rw [hb, Std.bind_ok, hbf, ite_eq_right (show ¬ (false = true) by decide)]
        rw [array_as_mut_eq, Std.bind_ok]; simp only [uncurry_apply_pair]; rw [hlen4]
        rw [ite_eq_left hlt4]
        rw [hsl1, Std.bind_ok, hl1, Std.bind_ok]
        change (do let i ← Link.next_arp Mem s_mid; ok { s_mid with arp_due := i }) = ok s_mid
        rw [hna, Std.bind_ok, hs_re]
      · have hs_eq : { s with addresses := s.addresses } = s := by cases s; rfl
        have hge4 : 4 ≤ q.addrs4.length := by
          have := inv.addrs4_len
          have h4 : s.addresses_len.val = 4 := by have : ¬ (s.addresses_len.val < 4) := hlt4; omega
          rw [inv.addrs4_eq, List.length_map, List.length_take, s.addresses.property, h4]; decide
        have hst : _root_.Link.Calls.Step c q (.address4 (.install (bytes4 addr))) q := by
          simp [_root_.Link.Calls.Step, hnmem, inv.maxAddrs4_eq, hge4]
        refine ⟨s, q, { run := ?_, step := hst, inv := inv }⟩
        unfold Link.address4; dsimp only
        rw [hb, Std.bind_ok, hbf, ite_eq_right (show ¬ (false = true) by decide)]
        rw [array_as_mut_eq, Std.bind_ok]; simp only [uncurry_apply_pair]; rw [hlen4]
        rw [ite_eq_right hlt4, bare_arrayMutBack_self]
  | Withdraw addr =>
    have hplace : ∃ p, Link.place4 Mem s addr = ok p ∧ p.val ≤ s.addresses_len.val ∧
        (p.val < s.addresses_len.val → s.addresses.val[p.val]? = some addr) ∧
        (p.val = s.addresses_len.val → addr ∉ s.addresses.val.take s.addresses_len.val) := by
      have hloop : ∀ (k : Nat) (at' : Usize), at'.val ≤ s.addresses_len.val → s.addresses_len.val - at'.val = k →
          (∀ j < at'.val, s.addresses.val[j]? ≠ some addr) →
          ∃ p, Link.place4_loop s.addresses_len addr s.addresses.to_slice at' = ok p ∧ p.val ≤ s.addresses_len.val ∧
            (p.val < s.addresses_len.val → s.addresses.val[p.val]? = some addr) ∧
            (p.val = s.addresses_len.val → addr ∉ s.addresses.val.take s.addresses_len.val) := by
        intro k; induction k with
        | zero =>
          intro at' hat hm hprev
          refine ⟨s.addresses_len, ?_, le_refl _, fun h => by omega, fun _ hmem => ?_⟩
          · rw [Link.place4_loop, ite_eq_right (fun h => by have : at'.val < s.addresses_len.val := h; omega)]
          · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
            have hj_lt : j < s.addresses_len.val := by rw [List.length_take, s.addresses.property] at hj; omega
            have h1 := List.getElem?_eq_getElem hj
            rw [List.getElem?_take_of_lt hj_lt, hget] at h1
            exact hprev j (by omega) h1
        | succ k ih =>
          intro at' hat hm hprev
          have hlt : at' < s.addresses_len := show at'.val < s.addresses_len.val by omega
          have hat4 : at'.val < 4 := by have := inv.addrs4_len; omega
          obtain ⟨a0, ha0, ha0v⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec s.addresses.to_slice at' (by simp [Slice.length, Array.val_to_slice, s.addresses.property]; exact hat4))
          have ha0_get : s.addresses.val[at'.val]? = some a0 := by
            rw [List.getElem?_eq_getElem (by rw [s.addresses.property]; exact hat4)]; simp only [Array.val_to_slice] at ha0v; rw [ha0v]
          obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (bare_usize_add1_bound (by omega)))
          have hat1e : at1.val = at'.val + 1 := by simpa using hat1v
          by_cases heq : a0 = addr
          · refine ⟨at', ?_, by omega, fun _ => heq ▸ ha0_get, fun h => by omega⟩
            rw [Link.place4_loop, ite_eq_left hlt, ha0, Std.bind_ok, ite_eq_left heq]
          · obtain ⟨p, hp, hp1, hp2, hp3⟩ := ih at1 (by omega) (by omega) (fun j hj => by
              by_cases hja : j = at'.val
              · subst hja; rw [ha0_get]; intro h; exact heq (Option.some.inj h)
              · exact hprev j (by omega))
            refine ⟨p, ?_, hp1, hp2, hp3⟩
            rw [Link.place4_loop, ite_eq_left hlt, ha0, Std.bind_ok, ite_eq_right heq, hat1, Std.bind_ok]; exact hp
      unfold Link.place4
      obtain ⟨p, hp, hp1, hp2, hp3⟩ := hloop s.addresses_len.val 0#usize (Nat.zero_le _) (by simp)
        (fun j hj => by change j < 0 at hj; omega)
      exact ⟨p, by rw [bare_addrs_ref, Std.bind_ok]; exact hp, hp1, hp2, hp3⟩
    obtain ⟨p, hp, hple, hplt, hpeq⟩ := hplace
    by_cases heq : p = s.addresses_len
    · have hnmem : addr ∉ s.addresses.val.take s.addresses_len.val := hpeq (by rw [heq])
      have hflt : q.addrs4.filter (· != (_root_.Link.Eth.etherTypeIPv4, bytes4 addr)) = q.addrs4 := by
        rw [List.filter_eq_self]; intro x hx; rw [inv.addrs4_eq, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx; simp [bne_iff_ne]; intro heq'; exact hnmem (bytes4_inj heq' ▸ hy)
      have hst : _root_.Link.Calls.Step c q (.address4 (.withdraw (bytes4 addr))) q := by
        simp [_root_.Link.Calls.Step, hflt]
      refine ⟨s, q, { run := ?_, step := hst, inv := inv }⟩
      unfold Link.address4 Link.withdraw4; dsimp only
      rw [hp, Std.bind_ok, ite_eq_left heq]
    · have hplt_v : p.val < s.addresses_len.val := by have : p.val ≠ s.addresses_len.val := fun e => heq (UScalar.eq_of_val_eq e); omega
      have hget_p := hplt hplt_v
      have hshift : ∀ (k : Nat) (sl : Slice U32) (at' : Usize),
          sl.val.length = 4 → at'.val < s.addresses_len.val → s.addresses_len.val - 1 - at'.val = k →
          ∃ sl', Link.withdraw4_loop s.addresses_len at' sl = ok sl' ∧
            sl'.val.length = 4 ∧
            sl'.val.take (s.addresses_len.val - 1) =
              sl.val.take at'.val ++ (sl.val.drop (at'.val + 1)).take (s.addresses_len.val - 1 - at'.val) := by
        intro k; induction k with
        | zero =>
          intro sl at' hsl hat hm
          have hge : ¬ (at'.val + 1 < s.addresses_len.val) := by omega
          obtain ⟨a1, ha1, ha1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (bare_usize_add1_bound (by have := inv.addrs4_len; omega)))
          have ha1e : a1.val = at'.val + 1 := by simpa using ha1v
          have h1 : at'.val = s.addresses_len.val - 1 := by omega
          refine ⟨sl, ?_, hsl, by rw [h1, Nat.sub_self]; simp⟩
          rw [Link.withdraw4_loop, ha1, Std.bind_ok, ite_eq_right (fun h => hge (by have : a1.val < s.addresses_len.val := h; omega))]
        | succ k ih =>
          intro sl at' hsl hat hm
          obtain ⟨a1, ha1, ha1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (bare_usize_add1_bound (by have := inv.addrs4_len; omega)))
          have ha1e : a1.val = at'.val + 1 := by simpa using ha1v
          have hlt1 : a1 < s.addresses_len := show a1.val < s.addresses_len.val by omega
          have hat4 : at'.val < 4 := by have := inv.addrs4_len; omega
          have ha14 : a1.val < 4 := by have := inv.addrs4_len; omega
          obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl a1 (by simp [Slice.length, hsl]; exact ha14))
          obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec sl at' v (by simp [Slice.length, hsl]; exact hat4))
          have hsl1_val : sl1.val = sl.val.set at'.val (sl.val[at'.val + 1]'(by omega)) := by
            rw [hsl1v, slice_set_val, hvv]; congr 1; simp [ha1e]
          obtain ⟨sl', hsl', hsl'_len, hsl'_take⟩ := ih sl1 a1 (by rw [hsl1_val, List.length_set, hsl]) (by omega) (by omega)
          refine ⟨sl', ?_, hsl'_len, ?_⟩
          · rw [Link.withdraw4_loop, ha1, Std.bind_ok, ite_eq_left hlt1, hv, Std.bind_ok, hsl1, Std.bind_ok]
            exact hsl'
          · rw [hsl'_take, hsl1_val, ha1e]
            apply List.ext_getElem
            · simp [List.length_take, List.length_drop, hsl]; have := inv.addrs4_len; omega
            · intro j hj1 hj2
              have hlen_l : ((sl.val.set at'.val (sl.val[at'.val + 1]'(by omega))).take (at'.val + 1)).length = at'.val + 1 := by
                rw [List.length_take, List.length_set, hsl]; omega
              by_cases hjlt : j < at'.val
              · rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp [List.length_take, hsl]; omega)]
                simp [List.getElem_take, List.getElem_set_ne (Ne.symm (Nat.ne_of_lt hjlt))]
              · by_cases hjeq : j = at'.val
                · subst hjeq
                  rw [List.getElem_append_left (by omega), List.getElem_append_right (by simp [List.length_take, hsl])]
                  simp [List.getElem_take, List.getElem_set_self, List.length_take, hsl, Nat.min_eq_left (Nat.le_of_lt hat4)]
                · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [List.length_take, hsl]; omega)]
                  simp [List.getElem_take, List.getElem_drop, List.length_take, List.length_set, hsl,
                    Nat.min_eq_left (Nat.le_of_lt hat4), Nat.min_eq_left (show at'.val + 1 ≤ 4 by omega)]
                  rw [List.getElem_set_ne (by omega)]
                  congr 1; omega
      obtain ⟨sl', hsl', hsl'_len, hsl'_take⟩ := hshift (s.addresses_len.val - 1 - p.val) s.addresses.to_slice p
        (by simp [Array.val_to_slice, s.addresses.property]) hplt_v rfl
      obtain ⟨l1, hl1, hl1v⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := s.addresses_len) (y := 1#usize) (by scalar_tac))
      have hl1e : l1.val = s.addresses_len.val - 1 := by have : (1#usize).val = 1 := rfl; omega
      obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec sl' l1 0#u32 (by simp [Slice.length, hsl'_len]; have := inv.addrs4_len; omega))
      let arr2 : Std.Array U32 4#usize := arrayMutBack s.addresses sl2
      have harr2_val : arr2.val = sl'.val.set l1.val 0#u32 := by
        have hb : sl2.val = sl'.val.set l1.val 0#u32 := by rw [hsl2v, slice_set_val]
        exact (arrayMutBack_val s.addresses sl2 (by rw [hb, List.length_set, hsl'_len]; rfl)).trans hb
      have hs4 : s.addresses.val.length = 4 := s.addresses.property
      have htake2 : arr2.val.take l1.val = (s.addresses.val.take s.addresses_len.val).filter (· != addr) := by
        have htake_sl' : arr2.val.take l1.val = sl'.val.take (s.addresses_len.val - 1) := by
          rw [harr2_val, hl1e]
          apply List.ext_getElem (by simp [List.length_take, hsl'_len])
          intro j hj1 hj2
          have hj_lt : j < s.addresses_len.val - 1 := by
            simp [List.length_take, hsl'_len] at hj1; omega
          simp [List.getElem_take, List.getElem_set_ne (Nat.ne_of_gt hj_lt)]
        rw [htake_sl', hsl'_take]
        have hsplit : s.addresses.val.take s.addresses_len.val =
            s.addresses.val.take p.val ++ addr :: (s.addresses.val.drop (p.val + 1)).take (s.addresses_len.val - 1 - p.val) := by
          apply List.ext_getElem
          · simp [List.length_take, List.length_drop, hs4]; have := inv.addrs4_len; omega
          · intro j hj1 hj2
            have hp_len : (s.addresses.val.take p.val).length = p.val := by
              rw [List.length_take, hs4]; have := inv.addrs4_len; omega
            by_cases hjlt : j < p.val
            · rw [List.getElem_append_left (by omega)]; simp [List.getElem_take]
            · by_cases hjeq : j = p.val
              · subst hjeq; rw [List.getElem_append_right (by omega)]; simp [hp_len, List.getElem_take]
                have h1 := List.getElem?_eq_getElem (show p.val < s.addresses.val.length by rw [hs4]; have := inv.addrs4_len; omega)
                rw [hget_p] at h1; exact (Option.some.inj h1).symm
              · rw [List.getElem_append_right (by omega)]
                have hdiff_pos : 0 < j - (s.addresses.val.take p.val).length := by omega
                obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdiff_pos)
                simp only [hm, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
                congr 1; omega
        have hnd := inv.addrs4_nodup
        rw [hsplit, List.nodup_append, List.nodup_cons] at hnd
        rw [hsplit, List.filter_append, List.filter_cons, bne_self_eq_false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hf1 : (s.addresses.val.take p.val).filter (· != addr) = s.addresses.val.take p.val := by
          rw [List.filter_eq_self]; intro x hx; simp [bne_iff_ne]
          intro heq'; have heq'' : x = addr := UScalar.eq_of_val_eq heq'; subst heq''
          exact hnd.2.2 _ hx _ (List.mem_cons_self ..) rfl
        have hf2 : ((s.addresses.val.drop (p.val + 1)).take (s.addresses_len.val - 1 - p.val)).filter (· != addr) =
            (s.addresses.val.drop (p.val + 1)).take (s.addresses_len.val - 1 - p.val) := by
          rw [List.filter_eq_self]; intro x hx; simp [bne_iff_ne]
          intro heq'; have heq'' : x = addr := UScalar.eq_of_val_eq heq'; subst heq''
          exact hnd.2.1.1 hx
        simp [Array.val_to_slice, hf1, hf2]
      let s_mid : ArrayLink := { s with addresses := arr2, addresses_len := l1 }
      let q' : _root_.Link.Calls.State :=
        { q with addrs4 := q.addrs4.filter (· != (_root_.Link.Eth.etherTypeIPv4, bytes4 addr)) }
      have inv_mid : BareIpInv c s_mid q' :=
        (LinkBareIpFrame.inv_frame inv [.addresses, .addressesLen] [.addrs4]
          (by frame_same)
          (by frame_same)
          (by
            bare_frame_rest
            case addrs4Len =>
              change l1.val ≤ 4; have := inv.addrs4_len; omega
            case addrs4Nodup =>
              change (arr2.val.take l1.val).Nodup; rw [htake2]; exact inv.addrs4_nodup.filter _
            case addrs4Eq =>
              change q.addrs4.filter (· != (_root_.Link.Eth.etherTypeIPv4, bytes4 addr)) = (arr2.val.take l1.val).map _
              rw [htake2, inv.addrs4_eq, List.filter_map]
              congr 1; apply List.filter_congr; intro x _
              show ((_root_.Link.Eth.etherTypeIPv4, bytes4 x) != (_root_.Link.Eth.etherTypeIPv4, bytes4 addr)) = (x != addr)
              by_cases hx : x = addr
              · subst hx; simp
              · have hne : bytes4 x ≠ bytes4 addr := fun h => hx (bytes4_inj h)
                simp [bne, hx, hne]))
      have hna := bare_next_arp_max inv_mid
      have hs_re : { s_mid with arp_due := core.num.U64.MAX } = s_mid := by
        dsimp only [s_mid]; have ha := inv.arp_due_max; cases s; simp only at ha; subst ha; rfl
      refine ⟨s_mid, q', { run := ?_, step := rfl, inv := inv_mid }⟩
      unfold Link.address4 Link.withdraw4; dsimp only
      rw [hp, Std.bind_ok, ite_eq_right heq]
      rw [array_as_mut_eq, Std.bind_ok]; simp only [uncurry_apply_pair]
      rw [hsl', Std.bind_ok, hl1, Std.bind_ok, hsl2, Std.bind_ok]
      change (do let i ← Link.next_arp Mem s_mid; ok { s_mid with arp_due := i }) = ok s_mid
      rw [hna, Std.bind_ok, hs_re]

theorem bare_drop_owed_na_noop {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) (addr : U128) :
    discovery.Link.drop_owed_na Mem s addr = ok s := by
  unfold discovery.Link.drop_owed_na
  have hlen8 : Slice.len s.owed.to_slice = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.owed.property])
  rw [bare_owed_ref, Std.bind_ok]; dsimp only; rw [hlen8]
  rw [discovery.Link.drop_owed_na_loop, inv.owed_len_zero, ite_eq_right (show ¬ (0#usize < 0#usize) by decide), Std.bind_ok]
  have hs_mk : ({
    medium := s.medium, receive_limit := s.receive_limit, device_mtu := s.device_mtu, address := s.address, addresses := s.addresses, addresses_len := s.addresses_len,
    ipv4_broadcasts := s.ipv4_broadcasts, broadcasts_capacity := s.broadcasts_capacity, broadcasts_len := s.broadcasts_len, neighbours := s.neighbours, neighbours_used := s.neighbours_used, neighbour_hint := s.neighbour_hint, keep_ms := s.keep_ms, unreachable_ms := s.unreachable_ms, resolution_serial := s.resolution_serial, nd := s.nd, owed := s.owed, owed_start := s.owed_start,
    owed_len := 0#usize, owed_up := s.owed_up, owed_up_start := s.owed_up_start, owed_up_len := s.owed_up_len,
    upward_notices := s.upward_notices,
    now := s.now, due := s.due, arp_due := s.arp_due, deferred := s.deferred, last_deferral := s.last_deferral, prior_deferral := s.prior_deferral } : ArrayLink) = s := by
    have h0 := inv.owed_len_zero; cases s; simp only at h0; subst h0; rfl
  exact congrArg ok hs_mk

theorem bare_header {c : _root_.Link.Calls.Config} {s l h}
    (rq : fictionet_interface_packets.Frame U32) (hrel : BareIpRel c s l h) :
    ∃ o prepared, linkLayer.header s rq = ok (o, prepared) ∧ BareIpRel c prepared l h ∧
      linkLayer.header prepared rq = ok (o, prepared) ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧ hd.least.val ≤ max 60 (14 + c.station.deviceMtu) ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          _root_.Link.Calls.linkSized rq (out.length - hd.len.val) →
          ∃ s' out' es, linkLayer.wrap prepared now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            (Machines.Calls.pad hd.least.val out'.val).length ≤ max 60 (14 + c.station.deviceMtu) ∧
            BareIpRel c s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
        ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool), ∃ g,
            Machines.Calls.headerRefusal linkLayer prepared hd.len selected f = ok g ∧ ∀ now : U64, ∃ es,
          BareIpRel c prepared (l ++ es) (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
            ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
      (o = .Later → ∀ (now : U64) s', linkLayer.want prepared now rq = ok s' →
        ((∃ s₀, linkLayer.prepare s₀ now = ok (none, s)) ∨ ∃ waiting, linkLayer.header s' rq = ok (.Later, waiting)) →
        Machines.Calls.Busy linkTakes s' now ∧ ∀ s'', linkLayer.prepare s' now = ok (none, s'') →
          ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
      (∀ f, o = .Never f → ∀ now : U64, ∃ es,
        BareIpRel c prepared (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) := by
  obtain ⟨answer, readAnswer, nowCase, laterCase, neverCase⟩ := bare_header_answer rq hrel
  have read := (LinkEffect.header_effect Mem s rq answer).mp readAnswer
  obtain ⟨q, runs, kept, inv⟩ := hrel
  have actual := LinkLayerArp.header_bare_state s rq inv.medium answer read
  refine ⟨answer, s, actual, ⟨q, runs, kept, inv⟩, actual, nowCase, ?_, neverCase⟩
  intro later now wanted want condition
  apply laterCase later now wanted want
  rcases condition with empty | ⟨waiting, checked⟩
  · exact Or.inl empty
  · exact Or.inr (LinkEffect.header_answer_of_ok Mem wanted waiting rq .Later checked)

end LinkLayerBareIp
