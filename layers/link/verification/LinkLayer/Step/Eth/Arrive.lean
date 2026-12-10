import LinkLayer.Effect.Arrive
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Frame
import LinkLayer.Lemmas.Eth.Arrive
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls

/-! # Ethernet frame reception (`arrive`) and trivial `Takes`/`Layer`/`Holds` specs

This file: `arrive_eth_dispatch_spec`, `refused_spec`, `held_spec`, `held_refused_spec`, `release_spec`, `header_now_device_refused_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive

set_option autoImplicit false

namespace LinkLayerEthArrive

/-- Complete Ethernet `arrive` dispatch over all branches of `Link.arrive`:
* `ethernet.decode = Err _` → `Arrival.Done` via `[.tick now1, .station (.bad b err)]`
* Unrecognized unicast `dst ≠ s.address` → `Arrival.Done` via `[.tick now1, .station (.ip b f none)]` or `[.tick now1, .station (.arpIgnored b f)]`
* `Payload.Llc _` → `Arrival.Done` via `[.tick now1, .station (.ip b f none)]` or `[.tick now1, .station (.arpIgnored b f)]`
* `Payload.Typed kind span` with `kind ∉ {IPV4, IPV6, ARP}` → `Arrival.Done` via `[.tick now1, .station (.ip b f none)]`
* `kind = IPV4` → `Arrival.Up (.Packet (.Ipv4 sub cast))` via `[.tick now1, .station (.ip b f (some (.ipv4 ...)))]`
* `kind = ARP` → `Arrival.Done` via `LinkLayerArp.arp_frame_spec` (when `s1.owed_len < 8`) or `harp_full` (when `s1.owed_len = 8`)
* `kind = IPV6` → `hdisc` (if `handled = true`, `Arrival.Done`; if `handled = false`, `Arrival.Up (.Packet (.Ipv6 sub ...))` via `envelope_none_not_carriesNd`). -/
theorem arrive_eth_dispatch_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (now : U64) (below : fictionet_interface_frames.Wire (Slice U8))
    (harp_full : ∀ (f : _root_.Link.Eth.Frame) (sub : Slice U8) (q1 : _root_.Link.Calls.State),
      let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now }
      StateInv c s1 q1 →
      s1.owed_len.val = 8 →
      _root_.Link.Eth.Receives (below.bytes.val.map _root_.Link.ofWire) (.ok f) →
      c.station.recog.Recognizes f.dst → f.tag = none →
      f.payload = .typed _root_.Link.Eth.etherTypeArp (sub.val.map _root_.Link.ofWire) →
      ∃ s' es q',
        (do
          let s_t ← if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1
          let s_p ← discovery.Link.prune_owed Mem s_t s1.now
          if s_p.owed_len = 8#usize then ok s_p else fictionet_layer_link.Link.arp Mem s_p s1.now sub) = ok s' ∧
        Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es q' ∧
        (es.flatMap (_root_.Link.Calls.rfc c).below) = [.frame (below.bytes.val.map _root_.Link.ofWire)] ∧
        (es.flatMap (_root_.Link.Calls.rfc c).above) = [] ∧
        (es.flatMap (_root_.Link.Calls.rfc c).up) = [] ∧
        (es.flatMap (_root_.Link.Calls.rfc c).down) = [] ∧
        (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some s1.now.val) ∧
        StateInv c s' q')
    (hdisc : ∀ (f : _root_.Link.Eth.Frame) (srcMac : Std.Array U8 6#usize) (sub : Slice U8)
        (q1 : _root_.Link.Calls.State),
      let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now }
      StateInv c s1 q1 →
      _root_.Link.Eth.Receives (below.bytes.val.map _root_.Link.ofWire) (.ok f) →
      c.station.recog.Recognizes f.dst → f.tag = none →
      f.src = macOf srcMac →
      f.payload = .typed _root_.Link.Eth.etherTypeIPv6 (sub.val.map _root_.Link.ofWire) →
      ∃ handled s',
        discovery.Link.discovery Mem s1 s1.now srcMac sub = ok (handled, s') ∧
        (handled = true → ∃ es q',
          Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es q' ∧
          (es.flatMap (_root_.Link.Calls.rfc c).below) = [.frame (below.bytes.val.map _root_.Link.ofWire)] ∧
          (es.flatMap (_root_.Link.Calls.rfc c).above) = [] ∧
          (es.flatMap (_root_.Link.Calls.rfc c).up) = [] ∧
          (es.flatMap (_root_.Link.Calls.rfc c).down) = [] ∧
          (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
            (_root_.Link.Calls.rfc c).time e = some s1.now.val) ∧
          StateInv c s' q') ∧
        (handled = false → ndwire.envelope sub = ok none ∧ s' = s1)) :
    ∃ a s' es q',
      linkTakes.arrive s now below = ok (a, s') ∧
      (a = .Done ∨ ∃ x, a = .Up x) ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (es.flatMap (_root_.Link.Calls.rfc c).below) = [.frame (below.bytes.val.map _root_.Link.ofWire)] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).above) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).up) =
        (match a with | .Up x => [readToIp x] | _ => []) ∧
      (es.flatMap (_root_.Link.Calls.rfc c).down) = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1)))) ∧
      StateInv c s' q' := by
  let b : _root_.Link.Bytes := below.bytes.val.map _root_.Link.ofWire
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hnow_le : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hs_eth : { s with medium := Medium.Ethernet } = s := by
    have hm := inv.medium; cases s; simp only at hm; subst hm; rfl
  obtain ⟨m_tick, hm_tick⟩ := _root_.Link.Calls.exists_missedAt c q.nd now1.val
  let q1 : _root_.Link.Calls.State := { q.at now1.val with nd := { q.nd with missedDeadline := m_tick } }
  have hstep_tick : _root_.Link.Calls.Step c q (.tick now1.val) q1 :=
    ⟨by rw [inv.clock_eq]; exact hnow_le, m_tick, hm_tick, rfl⟩
  have hrun_tick : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [.tick now1.val] q1 := by
    have h1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([] ++ [.tick now1.val]) q1 :=
      Machines.Rfc.Runs.snoc (Machines.Rfc.Runs.nil rfl) hstep_tick
    simpa using h1
  have inv1 : StateInv c s1 q1 :=
    (inv.tick now1 hnow_le).with_missedDeadline m_tick (fun h => hm_tick.mpr (Or.inl h))
  -- Unfold arrive through medium check and advance
  obtain ⟨lng, hlong, -⟩ := LinkEffect.longest_frame_ok Mem s1 inv.device_mtu_bounds.2
  have hlng := LinkEffect.longest_frame_envelope Mem s1 hlong
  have harrive_unfold :
      linkTakes.arrive s now below =
      (do
        let r ← fictionet_proto_link.ethernet.decode_up_to below.bytes lng
        match r with
        | .Ok frame =>
          if core.option.Option.is_some frame.tag
          then ok (.Done, s1)
          else do
            let cast ← cast_of frame.destination
            let b1 ← match cast with
              | .Unicast => ok true
              | .Multicast => ok false
              | .Broadcast => ok false
            let b2 ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
              frame.destination s1.address
            if b1 && b2
            then ok (.Done, s1)
            else
              match frame.payload with
              | .Typed kind span =>
                let sub ← core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice U8) below.bytes
                  { start := span.start, «end» := span.end }
                Link.client Mem s1 frame.source kind cast sub
              | .Llc _ => ok (.Done, s1)
        | .Err _ => ok (.Done, s1)) := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem s now below = _
    have hlim : ¬ Slice.len below.bytes > s.receive_limit := by
      rw [inv.receive_limit_eq]; exact LinkEffect.slice_len_not_gt_max below.bytes
    have hadv : Link.advance Mem { s with medium := .Ethernet } (callNow now) = ok s1 := by
      rw [hs_eth, advance_spec, callNow_callNow]
    exact LinkEffect.arrive_eth_eq Mem s now (callNow now) below s1 (call_time_eq now) inv.medium hadv hlim hlong
  rw [harrive_unfold]
  obtain ⟨dec_out, hdec, hreceives⟩ := LinkRfc.eth_receives_up_to_rfc below.bytes lng hlng
  rw [hdec, Std.bind_ok]
  cases dec_out with
  | Err err =>
    -- Branch 1: decode = Err _ -> Arrival.Done, Step.station (.bad b err')
    dsimp only at hreceives ⊢
    let err' : _root_.Link.Eth.Error :=
      (fun e : fictionet_proto_link.ethernet.Error =>
        match e with
        | .TooShort => .tooShort
        | .TooLong => .tooLong
        | .UndefinedLengthType => .undefinedLengthType
        | .LengthMismatch => .lengthMismatch
        | .ReservedVid => .reservedVid) err
    have hstep_bad : _root_.Link.Calls.Step c q1 (.station (.bad b err')) q1 := by
      refine LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline, { station := ⟨hreceives, rfl⟩, missed := rfl, next := ?_, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv1.bareIp_false }⟩
      cases q1; rfl
    refine ⟨.Done, s1, [.tick now1.val, .station (.bad b err')], q1, rfl, Or.inl rfl,
      .snoc hrun_tick hstep_bad, rfl, rfl, rfl, rfl, ?_, inv1⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
    · exact Or.inl rfl
  | Ok frame =>
    dsimp only at hreceives ⊢
    let f : _root_.Link.Eth.Frame :=
      { dst := macOf frame.destination
        src := macOf frame.source
        tag := frame.tag.map fun v => _root_.Link.Eth.tciOf (v.val / 256) (v.val % 256)
        payload := match frame.payload with
          | .Typed n sp => .typed n.val
              (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire)
          | .Llc sp => .llc
              (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) }
    have hrec_f : _root_.Link.Eth.Receives b (.ok f) := hreceives
    by_cases htagged : frame.tag.isSome = true
    · -- A tagged frame -> Arrival.Done, Step.station (.ip b f none)
      simp only [core.option.Option.is_some, htagged, ↓reduceIte]
      have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 :=
        tagged_ip_step inv1 hrec_f (by intro h; simp [f] at h; simp [h] at htagged)
      refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
        .snoc hrun_tick hstep_ip, rfl, rfl, rfl, rfl, ?_, inv1⟩
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · exact Or.inl rfl
    have hftag : f.tag = none := by cases h : frame.tag <;> simp_all [f]
    simp only [core.option.Option.is_some, htagged, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨cast, cast_of_post⟩ := cast_of_spec frame.destination
    have hcast_ok := cast_of_post.run
    have hcast_eq := cast_of_post.read_cast
    have hbr_iff := cast_of_post.broadcast_iff
    have hmc_iff := cast_of_post.multicast_iff
    have huni_iff := cast_of_post.unicast_iff
    rw [hcast_ok, Std.bind_ok]
    have hb1 : ∀ x : fictionet_interface_packets.LinkCast,
        (match x with
        | .Unicast => ok true
        | .Multicast => ok false
        | .Broadcast => ok false) = ok (!isGroupCast x) := fun x => by
      cases x <;> rfl
    rw [hb1 cast, Std.bind_ok, LinkStationSend.array_ne, Std.bind_ok]
    by_cases hdrop_uni : (!isGroupCast cast) && decide (frame.destination.val ≠ s1.address.val)
    · -- Branch 2: Unrecognized unicast frame -> Arrival.Done
      simp only [hdrop_uni, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hdrop_uni
      have hcast_uni : cast = .Unicast := by
        cases hcg : cast <;> simp [hcg, isGroupCast] at hdrop_uni ⊢
      have hnot_grp : _root_.Link.Eth.isGroup (macOf frame.destination) = false :=
        huni_iff.mp hcast_uni
      have hnrecog : ¬ c.station.recog.Recognizes f.dst := by
        intro hrec
        have hr := (recognizes_iff_of_stateInv inv1 frame.destination).mp hrec
        rcases hr with hg | heq
        · rw [hnot_grp] at hg; cases hg
        · exact hdrop_uni.2 heq
      cases harpf : _root_.Link.Arp.ofFrame f with
      | none =>
        have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 := by
          refine LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline, { station := ⟨hrec_f, harpf, handsUp_unrecognized hnrecog, rfl⟩, missed := rfl, next := (by cases q1; rfl), ip_not_nd := fun _ _ _ h => ?_, medium := Or.inr inv1.bareIp_false }⟩
          cases h
          exact ⟨fun ⟨h1, _⟩ => hnrecog h1, Or.inl inv1.ipv6_enabled⟩
        refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
          .snoc hrun_tick hstep_ip, rfl, rfl, rfl, rfl, ?_, inv1⟩
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
        · exact Or.inl rfl
      | some x =>
        have hstep_ign : _root_.Link.Calls.Step c q1 (.station (.arpIgnored b f)) q1 := by
          refine LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline, { station := ⟨hrec_f, ⟨x, harpf⟩, Or.inl hnrecog, rfl⟩, missed := rfl, next := (by cases q1; rfl), ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv1.bareIp_false }⟩
        refine ⟨.Done, s1, [.tick now1.val, .station (.arpIgnored b f)], q1, rfl, Or.inl rfl,
          .snoc hrun_tick hstep_ign, rfl, rfl, rfl, rfl, ?_, inv1⟩
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
        · exact Or.inl rfl
    · -- Recognized frame!
      simp only [hdrop_uni, Bool.false_eq_true, ↓reduceIte]
      have hrecog : c.station.recog.Recognizes f.dst := by
        apply (recognizes_iff_of_stateInv inv1 frame.destination).mpr
        cases hg : _root_.Link.Eth.isGroup (macOf frame.destination) with
        | true => exact Or.inl rfl
        | false =>
          right
          by_contra hne
          apply hdrop_uni
          simp [huni_iff.mpr hg, isGroupCast, hne]
      cases hpl : frame.payload with
      | Llc sp =>
        -- Branch 3: Recognized LLC frame -> Arrival.Done
        have hf_llc : f.payload = .llc
            (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) := by
          simp [f, hpl]
        cases harpf : _root_.Link.Arp.ofFrame f with
        | none =>
          have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 := by
            refine LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline, { station := ⟨hrec_f, harpf, handsUp_llc_none hf_llc, rfl⟩, missed := rfl, next := (by cases q1; rfl), ip_not_nd := fun _ _ _ h => ?_, medium := Or.inr inv1.bareIp_false }⟩
            cases h
            exact ⟨fun ⟨_, hnd⟩ => not_carriesNd_of_llc hf_llc hnd, Or.inl inv1.ipv6_enabled⟩
          refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
            .snoc hrun_tick hstep_ip, rfl, rfl, rfl, rfl, ?_, inv1⟩
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
          · exact Or.inl rfl
        | some x =>
          have hstep_ign : _root_.Link.Calls.Step c q1 (.station (.arpIgnored b f)) q1 := by
            refine LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline, { station := ⟨hrec_f, ⟨x, harpf⟩, Or.inr (Or.inl ⟨_, hf_llc⟩), rfl⟩, missed := rfl, next := (by cases q1; rfl), ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv1.bareIp_false }⟩
          refine ⟨.Done, s1, [.tick now1.val, .station (.arpIgnored b f)], q1, rfl, Or.inl rfl,
            .snoc hrun_tick hstep_ign, rfl, rfl, rfl, rfl, ?_, inv1⟩
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
          · exact Or.inl rfl
      | Typed kind span =>
        dsimp only
        obtain ⟨hb1_le, hb2_le⟩ := eth_decode_up_to_typed_bounds below.bytes lng hdec hpl
        obtain ⟨sub, hsub_ok, hsub_val⟩ := eth_slice_range_spec below.bytes span.start span.end hb1_le hb2_le
        rw [hsub_ok, Std.bind_ok]
        have hf_typed : f.payload = .typed kind.val (sub.val.map _root_.Link.ofWire) := by
          simp [f, hpl, hsub_val]
        unfold Link.client
        obtain ⟨own, hown_ok, hown_iff⟩ := sent_here_spec s1 frame.source kind cast
        rw [hown_ok, Std.bind_ok]
        by_cases hown_t : own = true
        · -- A multicast IPv4 packet this link sent: not delivered up (RFC 1112 7.3)
          have hsent := hown_iff.mp hown_t
          subst hown_t
          simp only [↓reduceIte]
          have hf_v4 : f.payload = .typed _root_.Link.Eth.etherTypeIPv4 (sub.val.map _root_.Link.ofWire) := by
            rw [hf_typed, hsent.2.1, ipv4_val]
          have hownf : _root_.Link.Eth.OwnMulticast c.station.recog f :=
            (ownMulticast_iff inv1 rfl rfl hcast_eq hf_typed).mpr hsent
          have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 := by
            refine LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline, { station := ⟨hrec_f, arp_ofFrame_typed_ne_arp hf_v4 (by decide), handsUp_own hownf, rfl⟩, missed := rfl, next := (by cases q1; rfl), ip_not_nd := fun _ _ _ h => ?_, medium := Or.inr inv1.bareIp_false }⟩
            cases h
            exact ⟨fun ⟨_, hnd⟩ => not_carriesNd_of_typed_ne_ipv6 hf_v4 (by decide) hnd,
              Or.inl inv1.ipv6_enabled⟩
          refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
            .snoc hrun_tick hstep_ip, rfl, rfl, rfl, rfl, ?_, inv1⟩
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
          · exact Or.inl rfl
        have hsent : ¬ (cast = .Multicast ∧ kind = IPV4 ∧ frame.source.val = s1.address.val) :=
          fun h => hown_t (hown_iff.mpr h)
        simp only [Bool.not_eq_true] at hown_t
        subst hown_t
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnown : ¬ _root_.Link.Eth.OwnMulticast c.station.recog f :=
          fun h => hsent ((ownMulticast_iff inv1 rfl rfl hcast_eq hf_typed).mp h)
        obtain ⟨o_in, input_of_post⟩ := input_of_spec kind cast sub
        have ho_in := input_of_post.run
        have ho4 := input_of_post.ipv4
        have ho6 := input_of_post.ipv6
        have ho_none := input_of_post.other
        rw [ho_in, Std.bind_ok]
        by_cases hk4 : kind = IPV4
        · -- Branch 4: IPv4 typed frame -> Arrival.Up (.Packet (.Ipv4 sub cast))
          rw [ho4 hk4]
          have hne6 : kind ≠ IPV6 := fun h => by
            have := hk4.symm.trans h; simp [IPV4, IPV6] at this
          simp only [hne6, ↓reduceIte]
          have hf_v4 : f.payload = .typed _root_.Link.Eth.etherTypeIPv4 (sub.val.map _root_.Link.ofWire) := by
            rw [hf_typed, hk4, ipv4_val]
          have hstep_ip : _root_.Link.Calls.Step c q1
              (.station (.ip b f (some (readIpInput (.Ipv4 sub cast))))) q1 := by
            refine LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
              { station := ⟨hrec_f, arp_ofFrame_typed_ne_arp hf_v4 (by decide),
                    handsUp_typed_ipv4 hrecog hftag hnown hf_v4 hcast_eq, rfl⟩
                missed := rfl
                next := (by cases q1; rfl)
                ip_not_nd := fun _ _ _ h => ?_
                medium := Or.inr inv1.bareIp_false }⟩
            cases h
            exact ⟨fun ⟨_, hnd⟩ => not_carriesNd_of_typed_ne_ipv6 hf_v4 (by decide) hnd,
              Or.inl inv1.ipv6_enabled⟩
          refine ⟨.Up (.Packet (.Ipv4 sub cast)), s1,
            [.tick now1.val, .station (.ip b f (some (readIpInput (.Ipv4 sub cast))))], q1,
            rfl, Or.inr ⟨_, rfl⟩, .snoc hrun_tick hstep_ip, rfl, rfl, rfl, rfl, ?_, inv1⟩
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
          · exact Or.inl rfl
        · by_cases hk6 : kind = IPV6
          · -- Branch 5: IPv6 typed frame -> discovery callback
            rw [ho6 hk6]
            have hdis_f : Link.ipv6_disabled Mem s1 = ok false := by
              unfold Link.ipv6_disabled
              have h1280 : 1280 ≤ s1.device_mtu.val := Nat.le_trans inv1.mtu_bounds.1 inv1.mtu_bounds.2
              have : ¬ (s1.device_mtu < nd.MIN_LINK_MTU) := by
                intro hlt; have : s1.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [nd.MIN_LINK_MTU] at this; omega
              simp [this]
            simp only [hk6, ↓reduceIte, hdis_f, Std.bind_ok, Bool.false_eq_true]
            have hf_v6 : f.payload = .typed _root_.Link.Eth.etherTypeIPv6 (sub.val.map _root_.Link.ofWire) := by
              rw [hf_typed, hk6, ipv6_val]
            obtain ⟨handled, s', hdisc_ok, htrue, hfalse⟩ :=
              hdisc f frame.source sub q1 inv1 hrec_f hrecog hftag rfl hf_v6
            rw [hdisc_ok]
            simp only [Std.bind_ok]
            cases handled with
            | true =>
              obtain ⟨es2, q', hrun2, hbel2, hab2, hup2, hdn2, htm2, inv'⟩ := htrue rfl
              refine ⟨.Done, s', [.tick now1.val] ++ es2, q', rfl, Or.inl rfl,
                runs_append_local hrun_tick hrun2,
                by rw [List.flatMap_append, hbel2]; rfl,
                by rw [List.flatMap_append, hab2]; rfl,
                by rw [List.flatMap_append, hup2]; rfl,
                by rw [List.flatMap_append, hdn2]; rfl,
                ?_, inv'⟩
              intro e he
              rcases List.mem_append.mp he with h1 | h2
              · simp only [List.mem_singleton] at h1; subst h1
                exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
              · have h := htm2 e h2; dsimp only at h; rwa [hnow1_val] at h
            | false =>
              obtain ⟨henv_none, hs'_eq⟩ := hfalse rfl
              subst hs'_eq
              have hgrp_eq : isGroupCast cast = _root_.Link.Eth.isGroup f.dst := by
                cases hcg : cast with
                | Unicast => exact (huni_iff.mp hcg).symm
                | Multicast => exact (hmc_iff.mp hcg).2.symm
                | Broadcast =>
                  show true = _root_.Link.Eth.isGroup (macOf frame.destination)
                  rw [hbr_iff.mp hcg, _root_.Link.Eth.isGroup_broadcast]
              have hstep_ip : _root_.Link.Calls.Step c q1
                  (.station (.ip b f (some (readIpInput (.Ipv6 sub (isGroupCast cast)))))) q1 := by
                refine LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                  { station := ⟨hrec_f, arp_ofFrame_typed_ne_arp hf_v6 (by decide),
                        handsUp_typed_ipv6 hrecog hftag hf_v6 hgrp_eq, rfl⟩
                    missed := rfl
                    next := (by cases q1; rfl)
                    ip_not_nd := fun _ _ _ h => ?_
                    medium := Or.inr inv1.bareIp_false }⟩
                cases h
                exact ⟨fun ⟨_, hnd⟩ => envelope_none_not_carriesNd b f sub hf_v6 henv_none hnd,
                  Or.inl inv1.ipv6_enabled⟩
              refine ⟨.Up (.Packet (.Ipv6 sub (isGroupCast cast))),
                s1,
                [.tick now1.val, .station (.ip b f (some (readIpInput (.Ipv6 sub (isGroupCast cast)))))],
                q1, rfl, Or.inr ⟨_, rfl⟩, .snoc hrun_tick hstep_ip, rfl, rfl, rfl, rfl, ?_, inv1⟩
              intro e he
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
              · exact Or.inl rfl
          · -- Neither IPv4 nor IPv6
            rw [ho_none hk4 hk6]
            by_cases hkarp : kind = ARP
            · -- Branch 6: ARP typed frame -> arp_frame_spec or harp_full
              simp only [hkarp, ↓reduceIte]
              have hf_arp : f.payload = .typed _root_.Link.Eth.etherTypeArp (sub.val.map _root_.Link.ofWire) := by
                rw [hf_typed, hkarp, arp_val]
              rcases LinkLayerArp.arp_frame_spec inv1 b f sub hrec_f hrecog hftag hf_arp with
                ⟨hfull, harpf_eq⟩ | ⟨_, s', es2, q', harpf_ok, hrun2, hbel2, hab2, hup2, hdn2, htm2, inv'⟩
              · rw [harpf_eq]
                obtain ⟨s', es2, q', hdo_ok, hrun2, hbel2, hab2, hup2, hdn2, htm2, inv'⟩ :=
                  harp_full f sub q1 inv1 hfull hrec_f hrecog hftag hf_arp
                rw [hdo_ok, Std.bind_ok]
                refine ⟨.Done, s', [.tick now1.val] ++ es2, q', rfl, Or.inl rfl,
                  runs_append_local hrun_tick hrun2,
                  by rw [List.flatMap_append, hbel2]; rfl,
                  by rw [List.flatMap_append, hab2]; rfl,
                  by rw [List.flatMap_append, hup2]; rfl,
                  by rw [List.flatMap_append, hdn2]; rfl,
                  ?_, inv'⟩
                intro e he
                rcases List.mem_append.mp he with h1 | h2
                · simp only [List.mem_singleton] at h1; subst h1
                  exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                · have h := htm2 e h2; dsimp only at h; rwa [hnow1_val] at h
              · rw [harpf_ok, Std.bind_ok]
                refine ⟨.Done, s', [.tick now1.val] ++ es2, q', rfl, Or.inl rfl,
                  runs_append_local hrun_tick hrun2,
                  by rw [List.flatMap_append, hbel2]; rfl,
                  by rw [List.flatMap_append, hab2]; rfl,
                  by rw [List.flatMap_append, hup2]; rfl,
                  by rw [List.flatMap_append, hdn2]; rfl,
                  ?_, inv'⟩
                intro e he
                rcases List.mem_append.mp he with h1 | h2
                · simp only [List.mem_singleton] at h1; subst h1
                  exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                · have h := htm2 e h2; dsimp only [s1] at h; rwa [hnow1_val] at h
            · -- Branch 7: Other EtherType (not IPv4, IPv6, ARP) -> Arrival.Done
              simp only [hkarp, ↓reduceIte]
              have hne4_v : kind.val ≠ _root_.Link.Eth.etherTypeIPv4 := fun h =>
                hk4 (UScalar.eq_of_val_eq (by rw [h, ipv4_val]))
              have hne6_v : kind.val ≠ _root_.Link.Eth.etherTypeIPv6 := fun h =>
                hk6 (UScalar.eq_of_val_eq (by rw [h, ipv6_val]))
              have hnearp_v : kind.val ≠ _root_.Link.Eth.etherTypeArp := fun h =>
                hkarp (UScalar.eq_of_val_eq (by rw [h, arp_val]))
              have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 := by
                refine LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                  { station := ⟨hrec_f, arp_ofFrame_typed_ne_arp hf_typed hnearp_v,
                        handsUp_typed_other hf_typed hne4_v hne6_v, rfl⟩
                    missed := rfl
                    next := (by cases q1; rfl)
                    ip_not_nd := fun _ _ _ h => ?_
                    medium := Or.inr inv1.bareIp_false }⟩
                cases h
                exact ⟨fun ⟨_, hnd⟩ => not_carriesNd_of_typed_ne_ipv6 hf_typed hne6_v hnd,
                  Or.inl inv1.ipv6_enabled⟩
              refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
                .snoc hrun_tick hstep_ip, rfl, rfl, rfl, rfl, ?_, inv1⟩
              intro e he
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
              · exact Or.inl rfl

/-! ## Section 4: Trivial `Takes` / `Layer` / `Holds` trait methods -/

/-- Postcondition for `Takes.refused` on Ethernet links. -/
structure RefusedSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (q : _root_.Link.Calls.State) (now : U64) (why : fictionet_interface_packets.Taken) : Prop where
  refused_ok : linkTakes.refused s now why = ok s
  step : _root_.Link.Calls.Step c q (.station .taken) q
  below_nil : (_root_.Link.Calls.rfc c).below (.station .taken) = []
  above_eq : (_root_.Link.Calls.rfc c).above (.station .taken) = [.taken]
  up_nil : (_root_.Link.Calls.rfc c).up (.station .taken) = []
  down_nil : (_root_.Link.Calls.rfc c).down (.station .taken) = []
  time_none : (_root_.Link.Calls.rfc c).time (.station .taken) = none
  inv : StateInv c s q

/-- `Link.refused` is a no-op backed by the untimed `.station .taken` step. -/
theorem refused_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (now : U64) (why : fictionet_interface_packets.Taken) :
    RefusedSpecPost c s q now why := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, inv⟩
  exact LinkStep.station_iff.mpr ⟨q.arp, q.nd.missedDeadline, { station := rfl, missed := rfl, next := (by cases q; rfl), ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inl rfl }⟩

/-- `Link.held` always returns `ok none`. -/
theorem held_spec (s : ArrayLink) :
    linkTakes.held s = ok none := rfl

/-- `Link.held_refused` always returns `ok ()`. -/
theorem held_refused_spec (s : ArrayLink) (why : fictionet_interface_packets.Taken) :
    linkTakes.held_refused s why = ok () := rfl

/-- `Link.release` always returns `ok s`. -/
theorem release_spec (s : ArrayLink) (now : U64) (r : Option Unit) :
    linkTakes.HoldsInst.release s now r = ok s := rfl

/-- Postcondition for a device-refused send in `header` `.Now`. -/
structure HeaderNowDeviceRefusedPost (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (q : _root_.Link.Calls.State) (rq : fictionet_interface_packets.Frame U32)
    (f : fictionet_interface_datagrams.SendRefusal) : Prop where
  step : _root_.Link.Calls.Step c q
    (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) q
  below_eq : (_root_.Link.Calls.rfc c).below
    (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) =
    [.deviceRefused (readSendRefusal f)]
  above_eq : (_root_.Link.Calls.rfc c).above
    (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) =
    [.sendRequest (readAddress rq.next_hop) rq.bytes.val]
  up_eq : (_root_.Link.Calls.rfc c).up
    (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) =
    [.sendRefused (readSendRefusal f)]
  down_eq : (_root_.Link.Calls.rfc c).down
    (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) =
    [.deviceRequest]
  time_none : (_root_.Link.Calls.rfc c).time
    (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) = none
  inv : StateInv c s q

/-- Untimed `.deviceRefusedSend` step for `MeetsRfc.header` (`Now` branch when the layer below refuses). -/
theorem header_now_device_refused_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (f : fictionet_interface_datagrams.SendRefusal) :
    HeaderNowDeviceRefusedPost c s q rq f :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, inv⟩

end LinkLayerEthArrive
