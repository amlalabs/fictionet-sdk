import LinkLayer.Effect.Discovery.DropOwedNa
import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Effect.Address4
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.Header
import LinkLayer.Effect.Pull
import LinkLayer.Lemmas.BareIp.FrameTactic
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.BareIp.Inv
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Constants

/-! # Bare IP (`Medium::Ip`) refinement of `Link<Arrays>` against `Link.Calls.rfc` -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerBareIp

variable {ahead : Prop}

/-! ## Section 4: `MeetsRfc` obligations for bare IP -/

theorem bare_arrive {c : _root_.Link.Calls.Config} {s l h} (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8)) (hrel : BareIpRel c s l h)
    (fits : below.bytes.length ≤ s.receive_limit.val) :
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
    have hlim : ¬ Slice.len below.bytes > s.receive_limit := Nat.not_lt.mpr fits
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
      · simp only [input_of, LinkEffect.ipv4_eq, Std.bind_ok, ↓reduceIte] at harr_eq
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
                change s.device_mtu.val < nd.MIN_LINK_MTU.val; simp [LinkEffect.min_link_mtu_eq]; exact hdis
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
                intro hlt; have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [LinkEffect.min_link_mtu_eq] at this; exact hdis this
              exact decide_eq_false this
            rw [hdis_b] at harr_eq
            simp only [Bool.false_eq_true, ↓reduceIte, input_of, LinkEffect.ipv4_eq, LinkEffect.ipv6_eq, Std.bind_ok,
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
  by_cases hfast : LinkEffect.Quiet s now
  · rw [LinkEffect.pull_quiet Mem hfast]
    exact ⟨.Nothing, s, [], rfl, ⟨q, by simpa using hrun, by simpa [Machines.Calls.pulled] using hkept, inv⟩,
      (fun _ hc => by cases hc), bare_onTime (es := []) (by simpa using hrun) inv _ _, (fun _ hc => by cases hc)⟩
  · rw [LinkEffect.pull_busy Mem hfast]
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
      · exact fail_due_arp_idle s1 s1.now (fun n member => (inv1.nb_idle n member).1)
      · rfl
    have passes : LinkEffect.Swept Mem s now s1 s1 := ⟨htm, arp⟩
    have hclk_eq := bare_clock_eq_max hrun inv now
    by_cases h0 : s1.owed_up_len = 0#usize
    · rw [LinkEffect.pull_owed_none Mem passes h0]
      have hrun1 := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hstep_t)
      have hkept1 := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hstep_t) hkept (xs := [])
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      exact ⟨.Nothing, s1, [.tick now1.val], rfl, ⟨q1, hrun1, hkept1, inv1⟩,
        fun e he => by rw [hclk_eq]; simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
        bare_onTime hrun1 inv1 _ _, fun _ hc => by cases hc⟩
    · have hpos : 0 < s1.owed_up_len.val := by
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
      have hexec : Link.pull_owed Mem s now = ok (.Up toIp, s2) := by
        rw [LinkEffect.pull_owed_first Mem passes (mem_owed_up_ref _) hitem (up_capacity_spec _) hst1 hlen1_val,
          LinkEffect.retryAfterPop_bare Mem (popped := s2) inv1.medium rfl, Std.bind_ok]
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
      have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [LinkEffect.min_link_mtu_eq] at this; omega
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
              exact hdis ⟨⟨b, hnh⟩, by change s.device_mtu.val < nd.MIN_LINK_MTU.val; simp [LinkEffect.min_link_mtu_eq]; exact hlt⟩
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
structure BareAddress4SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (rq : fictionet_interface_packets.Address4Request) (s' : ArrayLink) (q' : _root_.Link.Calls.State) (ahead : Prop := False) : Prop where
  run : Link.address4 Mem s rq = ok s'
  step : _root_.Link.Calls.Step c q (.address4 (readAddress4Request rq)) q'
  inv : BareIpInv (ahead := ahead) c s' q'

theorem bare_address4_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv (ahead := ahead) c s q)
    (rq : fictionet_interface_packets.Address4Request) :
    ∃ s' q', BareAddress4SpecPost (ahead := ahead) c s q rq s' q' := by
  have empty : s.owed_len.val = 0 := by rw [inv.owed_len_zero]; rfl
  obtain ⟨s', done⟩ := LinkEffect.address4_held s rq inv.addrs4_len inv.owed_start_lt (by rw [empty]; omega)
  obtain ⟨addrs4, step, same, nodup⟩ := address4_step inv.maxAddrs4_eq inv.addrs4_perm inv.addrs4_nodup done
  have kept := LinkEffect.address4_keeps_parts Mem done.run
  have due : s'.arp_due = core.num.U64.MAX := by
    rcases done.due with ⟨-, due⟩ | set
    · rw [due]
      exact inv.arp_due_max
    · apply UScalar.eq_of_val_eq
      rw [u64_max_val]
      rcases Nat.eq_zero_or_pos s'.addresses_len.val with none | some
      · exact set.none none
      · rcases (set.some some).reached with never | ⟨n, member, waits, -⟩
        · exact never
        · exact absurd waits (inv.nb_idle n (by rw [← kept.neighbours]; exact member)).1
  refine ⟨s', _, { run := done.run, step := step, inv := ?_ }⟩
  exact LinkBareIpFrame.inv_frame inv [.addresses, .addressesLen, .arpDue, .owed, .owedStart, .owedLen]
    [.addrs4, .arpOwed] kept
    (by frame_same)
    (by
      bare_frame_rest
      case addrs4Len => exact done.len
      case addrs4Nodup => exact nodup
      case addrs4Perm => exact same
      case arpOwedNil =>
        change repliesAfter q.arp.owed rq = []
        rw [inv.arp_owed_nil]
        cases rq <;> rfl
      case owedStartLt => exact done.owedStart inv.owed_start_lt
      case owedLenZero => exact UScalar.eq_of_val_eq (Nat.le_zero.mp (empty ▸ done.owedLen))
      case arpDueMax => exact due)

theorem bare_drop_owed_na_noop {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv (ahead := ahead) c s q) (addr : U128) :
    discovery.Link.drop_owed_na Mem s addr = ok s :=
  (LinkEffect.drop_owed_na_effect Mem _ _ _).mpr ⟨_, bare_owed_ref _, .past (by rw [inv.owed_len_zero]; decide)⟩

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
