import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Frame
import LinkLayer.Lemmas.Arp.Receive
import LinkLayer.Lemmas.Eth.Arrive
import LinkLayer.Lemmas.Nd.Bridge.Arrive.Dispatch
import LinkLayer.Lemmas.Nd.Bridge.Arrive.Prepare
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Results
import LinkLayer.Lemmas.Nd.Bridge.Base.LiveRow
import LinkLayer.Lemmas.Nd.Bridge.Base.NdRecvDeps
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Nd.Recv.Solicited
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.Receive.Envelope
import LinkLayer.Lemmas.Receive.Octets
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Lemmas.Nd.Bridge.Base.ClockConst

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

This file: `prepare_none_of_prefix_readback`, `arrive_dispatch_top_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerEthArrive LinkLayerProgress

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdBridge

/-- Direct `prepare = ok (none, s_none)` readback on `prepare`'s actual post-timer and post-prune
state `(s_t, s_p)`: every owed entry in `s_p.owed` is unresolved (`ready_owed_offset = owed_len`
and no `.Arp` or `.Known` `.Nd` entry exists), no due ND frame is ready, and no due ARP request
header is produced. -/
theorem prepare_none_of_prefix_readback {c : _root_.Link.Calls.Config}
    {s s_t s_p s_none : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now : U64)
    (ht : let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now };
      (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t)
    (hpr : let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now };
      (if s_t.owed_len > 0#usize then discovery.Link.prune_owed Mem s_t s1.now else ok s_t) = ok s_p)
    (hnone : linkTakes.LayerInst.prepare s now = ok (none, s_none)) :
    discovery.Link.ready_owed_offset Mem s_p = ok s_p.owed_len ∧
    (∀ o ∈ ringElems s_p.owed.val s_p.owed_start.val s_p.owed_len.val 8,
      match o with | .Arp _ => False | .Nd out => out.target_link = .Resolve) ∧
    (let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now };
     s1.now ≥ s_p.due → discovery.Link.nd_ready_len Mem s_p s1.now = ok 0#usize) := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  obtain ⟨s_t', s_p', q_p, ht', hpr', _, _, inv_p⟩ := prepare_prefix_spec inv now
  have hs_t_eq : s_t' = s_t := by
    have h1 : (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t := ht
    have h2 : (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t' := ht'
    rw [h1, ok.injEq] at h2; exact h2.symm
  subst hs_t_eq
  have hs_p_eq : s_p' = s_p := by
    have h1 : (if s_t'.owed_len > 0#usize then discovery.Link.prune_owed Mem s_t' s1.now else ok s_t') = ok s_p := hpr
    have h2 : (if s_t'.owed_len > 0#usize then discovery.Link.prune_owed Mem s_t' s1.now else ok s_t') = ok s_p' := hpr'
    rw [h1, ok.injEq] at h2; exact h2.symm
  subst hs_p_eq
  have hnot_owes : ¬ Machines.Calls.OwesPrepare linkTakes s now := by
    rintro ⟨hd, s_some, hsome⟩
    rw [hnone, ok.injEq, Prod.mk.injEq] at hsome
    cases hsome.1
  obtain ⟨ready, ready_owed_offset_post⟩ :=
    LinkLayerProgress.ready_owed_offset_spec s_p' inv_p.owed_start_lt inv_p.owed_len_le
  have hready := ready_owed_offset_post.off_run
  have hready_le := ready_owed_offset_post.le
  have hall_res := ready_owed_offset_post.ready_all
  have hready_eq : ready = s_p'.owed_len := by
    by_contra hne
    have hlt : ready.val < s_p'.owed_len.val := by
      have : ready.val ≠ s_p'.owed_len.val := fun e => hne (UScalar.eq_of_val_eq e); omega
    exact hnot_owes (owes_of_prepare_prefix_ready inv now ht' hpr' (Or.inl ⟨ready, hready, hlt⟩))
  refine ⟨by rw [← hready_eq]; exact hready, ?_, ?_⟩
  · intro o ho_mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho_mem
    have hj_lt : j < s_p'.owed_len.val := by simpa [ringElems] using hj
    obtain ⟨out, hout, hres⟩ := hall_res j (by rw [hready_eq]; exact hj_lt)
    have hge := List.getElem?_eq_getElem hj
    rw [hout, Option.some.injEq] at hge
    rw [← hge]; exact hres
  · dsimp only; intro hdue
    obtain ⟨len, _, _, _, _, _, _, _, _, hlen_ok, -⟩ := LinkLayerNdWire.nd_ready_len_spec s_p' s1.now inv_p.own_len_le
    have hlen_zero : len = 0#usize := by
      by_contra hne
      have hpos : 0 < len.val := by
        have : len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq e); omega
      exact hnot_owes (owes_of_prepare_prefix_ready inv now ht' hpr'
        (Or.inr (Or.inr (Or.inl ⟨len, hdue, hlen_ok, hpos⟩))))
    rwa [hlen_zero] at hlen_ok

/-- Bridge for `LinkLayerTop.TopDeps.arrive_dispatch_spec` with exact refused-control readback. -/
theorem arrive_dispatch_top_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (now : U64) (below : fictionet_interface_frames.Wire (Slice U8)) :
    ∃ a s' es q', ArriveDispatchTopSpecPost c s q now below a s' es q' := by
  let b : _root_.Link.Bytes := below.bytes.val.map _root_.Link.ofWire
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hnow_le : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hs_eth : { s with medium := Medium.Ethernet } = s := by
    cases s with
    | mk medium _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hm := inv.medium; simp only at hm; subst hm; rfl
  obtain ⟨m_tick, hm_tick⟩ := _root_.Link.Calls.exists_missedAt c q.nd now1.val
  let q1 : _root_.Link.Calls.State := { q.at now1.val with nd := { q.nd with missedDeadline := m_tick } }
  have hstep_tick : _root_.Link.Calls.Step c q (.tick now1.val) q1 :=
    ⟨by rw [inv.clock_eq]; exact hnow_le, m_tick, hm_tick, rfl⟩
  have hrun_tick : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [.tick now1.val] q1 :=
    runs_single hstep_tick
  have inv1 : StateInv c s1 q1 :=
    (inv.tick now1 hnow_le).with_missedDeadline m_tick (fun h => hm_tick.mpr (Or.inl h))
  have hclean1 : CleanAt c s q (max s.now.val (min now.val (U64.max - 1))) → CleanAt c s1 q1 (max s.now.val (min now.val (U64.max - 1))) := by
    intro hcl
    have hnm1 : q1.nd.missedDeadline = false := missedAt_false hm_tick hcl.1 (hnow1_val.symm ▸ hcl.2.1)
    have := cleanAt_of_not_overdue inv1 hnm1 (by change ¬ q.nd.Overdue c now1.val; rw [hnow1_val]; exact hcl.2.1)
    simpa only [s1, hnow1_val] using this
  -- Unfold arrive through medium check and advance
  have harrive_unfold :
      linkTakes.arrive s now below =
      (do
        let r ← fictionet_proto_link.ethernet.decode below.bytes
        match r with
        | .Ok frame =>
          if core.option.Option.is_some frame.tag then ok (.Done, s1)
          else do
            let cast ← cast_of frame.destination
            let b1 ← match cast with | .Unicast => ok true | .Multicast => ok false | .Broadcast => ok false
            let b2 ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 frame.destination s1.address
            if b1 && b2 then ok (.Done, s1)
            else match frame.payload with
              | .Typed kind span =>
                let sub ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
                  below.bytes { start := span.start, «end» := span.end }
                Link.client Mem s1 frame.source kind cast sub
              | .Llc _ => ok (.Done, s1)
        | .Err _ => ok (.Done, s1)) := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem s now below = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    have hmed : s.medium = .Ethernet := inv.medium
    simp only [hmed, Std.bind_tc_ok, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hs_eth, call_time_eq, callNow_callNow, advance_spec, s1, now1]; rfl
  obtain ⟨E, hE0⟩ : ∃ E, linkTakes.arrive s now below = E := ⟨_, rfl⟩
  have hE := hE0
  rw [harrive_unfold] at hE
  obtain ⟨dec_out, hdec, hreceives⟩ := LinkRfc.eth_receives_rfc below.bytes
  rw [hdec, Std.bind_ok] at hE
  -- Helper: any run of ARP events (`below = [.frame b]` where `f.payload = .typed etherTypeArp _`) contains no `.nd` event!
  have hno_nd_of_arp : ∀ (f : _root_.Link.Eth.Frame) (d_arp : _root_.Link.Bytes)
      (hrec : _root_.Link.Eth.Receives b (.ok f))
      (hpay : f.payload = .typed _root_.Link.Eth.etherTypeArp d_arp)
      (qa qb : _root_.Link.Calls.State) (xs : List _root_.Link.Calls.Ev),
      Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) xs qb →
      xs.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] →
      ∀ e ∈ xs, ∀ b' f' t' ip icmp out d, e ≠ .nd b' f' t' ip icmp out d := by
    intro f d_arp hrec hpay qa qb xs hr hbel e he b' f' t' ip icmp out d hnd
    subst hnd
    have hb_eq : b' = b := by
      have hm : _root_.Link.Calls.Below.frame b' ∈ xs.flatMap (_root_.Link.Calls.rfc c).below :=
        List.mem_flatMap.mpr ⟨_, he, by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]⟩
      rw [hbel, List.mem_singleton] at hm; cases hm; rfl
    subst hb_eq
    have hstep_mem : ∀ {S E : Type} {Step : S → E → S → Prop} {x0 xf : S} {l : List E} {ev : E},
        Machines.Rfc.Runs (fun x => x = x0) Step l xf → ev ∈ l → ∃ s_a s_b, Step s_a ev s_b := by
      intro S E Step x0 xf l ev hrun hm
      induction hrun with
      | nil _ => cases hm
      | snoc _ hst ih =>
        rcases List.mem_append.mp hm with h1 | h2
        · exact ih h1
        · simp only [List.mem_singleton] at h2; subst h2; exact ⟨_, _, hst⟩
    obtain ⟨sa, sb, hst_nd⟩ := hstep_mem hr he
    have hcar : _root_.Link.Calls.CarriesNd b f' ip icmp := hst_nd.2.2.1
    have hrec' : _root_.Link.Eth.Receives b (.ok f') := hcar.1
    have hf_eq := eth_receives_ok_det hrec hrec'
    subst hf_eq
    obtain ⟨_, _, d6, hf6, _, _⟩ := hcar
    rw [hpay] at hf6; cases hf6
  cases dec_out with
  | Err err =>
    dsimp only at hreceives hE
    let err' : _root_.Link.Eth.Error := match err with
      | .TooShort => .tooShort | .TooLong => .tooLong | .UndefinedLengthType => .undefinedLengthType
      | .LengthMismatch => .lengthMismatch | .ReservedVid => .reservedVid
    have hstep_bad : _root_.Link.Calls.Step c q1 (.station (.bad b err')) q1 := by
      cases err <;> exact LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline, { station := ⟨hreceives, rfl⟩, missed := rfl, next := (by cases q1; rfl), ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv1.bareIp_false }⟩
    refine ⟨.Done, s1, [.tick now1.val, .station (.bad b err')], q1,
      { run := hE0.trans hE.symm
        cases := Or.inl rfl
        runs := .snoc hrun_tick hstep_bad
        above_nil := rfl
        down_nil := rfl
        time_ok := fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl
        inv := inv1
        now_eq := hnow1_val
        clean := hclean1
        below_eq := Or.inl ⟨rfl, rfl⟩ }⟩
  | Ok frame =>
    dsimp only at hreceives hE
    let f : _root_.Link.Eth.Frame :=
      { dst := macOf frame.destination, src := macOf frame.source
        tag := frame.tag.map fun v => _root_.Link.Eth.tciOf (v.val / 256) (v.val % 256)
        payload := match frame.payload with
          | .Typed n sp => .typed n.val (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire)
          | .Llc sp => .llc (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) }
    have hrec_f : _root_.Link.Eth.Receives b (.ok f) := hreceives
    by_cases htagged : frame.tag.isSome = true
    · -- A tagged frame: not this station's (RFC 894, RFC 826, RFC 2464 section 3)
      simp only [core.option.Option.is_some, htagged, ↓reduceIte] at hE
      have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 :=
        LinkLayerEthArrive.tagged_ip_step inv1 hrec_f (by intro h; simp [f] at h; simp [h] at htagged)
      exact ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1,
        { run := hE0.trans hE.symm
          cases := Or.inl rfl
          runs := .snoc hrun_tick hstep_ip
          above_nil := rfl
          down_nil := rfl
          time_ok := fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl
          inv := inv1
          now_eq := hnow1_val
          clean := hclean1
          below_eq := Or.inl ⟨rfl, rfl⟩ }⟩
    have hftag : f.tag = none := by cases h : frame.tag <;> simp_all [f]
    simp only [core.option.Option.is_some, htagged, Bool.false_eq_true, ↓reduceIte] at hE
    obtain ⟨cast, cast_post⟩ := LinkLayerEthArrive.cast_of_spec frame.destination
    have hcast_ok := cast_post.run
    have hcast_eq := cast_post.read_cast
    have hbr_iff := cast_post.broadcast_iff
    have hmc_iff := cast_post.multicast_iff
    have huni_iff := cast_post.unicast_iff
    rw [hcast_ok, Std.bind_ok] at hE
    have hb1 : ∀ x : fictionet_interface_packets.LinkCast,
        (match x with | .Unicast => ok true | .Multicast => ok false | .Broadcast => ok false) = ok (!isGroupCast x) := fun x => by cases x <;> rfl
    rw [hb1 cast, Std.bind_ok, LinkStationSend.array_ne, Std.bind_ok] at hE
    by_cases hdrop_uni : (!isGroupCast cast) && decide (frame.destination.val ≠ s1.address.val)
    · simp only [hdrop_uni, Bool.false_eq_true, ↓reduceIte] at hE
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hdrop_uni
      have hcast_uni : cast = .Unicast := by cases hcg : cast <;> simp [hcg, isGroupCast] at hdrop_uni ⊢
      have hnot_grp := huni_iff.mp hcast_uni
      have hnrecog : ¬ c.station.recog.Recognizes f.dst := fun hrec => by
        rcases (recognizes_iff_of_stateInv inv1 frame.destination).mp hrec with hg | heq
        · rw [hnot_grp] at hg; cases hg
        · exact hdrop_uni.2 heq
      cases harpf : _root_.Link.Arp.ofFrame f with
      | none =>
        have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 :=
          LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline, { station := ⟨hrec_f, harpf, handsUp_unrecognized hnrecog, rfl⟩, missed := rfl, next := (by cases q1; rfl), ip_not_nd := fun _ _ _ h => by cases h; exact ⟨fun ⟨h1, _⟩ => hnrecog h1, Or.inl inv1.ipv6_enabled⟩, medium := Or.inr inv1.bareIp_false }⟩
        refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1,
          { run := hE0.trans hE.symm
            cases := Or.inl rfl
            runs := .snoc hrun_tick hstep_ip
            above_nil := rfl
            down_nil := rfl
            time_ok := fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl
            inv := inv1
            now_eq := hnow1_val
            clean := hclean1
            below_eq := Or.inl ⟨rfl, rfl⟩ }⟩
      | some x =>
        have hstep_ign : _root_.Link.Calls.Step c q1 (.station (.arpIgnored b f)) q1 :=
          LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline, { station := ⟨hrec_f, ⟨x, harpf⟩, Or.inl hnrecog, rfl⟩, missed := rfl, next := (by cases q1; rfl), ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv1.bareIp_false }⟩
        refine ⟨.Done, s1, [.tick now1.val, .station (.arpIgnored b f)], q1,
          { run := hE0.trans hE.symm
            cases := Or.inl rfl
            runs := .snoc hrun_tick hstep_ign
            above_nil := rfl
            down_nil := rfl
            time_ok := fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl
            inv := inv1
            now_eq := hnow1_val
            clean := hclean1
            below_eq := Or.inl ⟨rfl, rfl⟩ }⟩
    · simp only [hdrop_uni, Bool.false_eq_true, ↓reduceIte] at hE
      have hrecog : c.station.recog.Recognizes f.dst := by
        apply (recognizes_iff_of_stateInv inv1 frame.destination).mpr
        cases hg : _root_.Link.Eth.isGroup (macOf frame.destination) with
        | true => exact Or.inl rfl
        | false => right; by_contra hne; apply hdrop_uni; simp [huni_iff.mpr hg, isGroupCast, hne]
      cases hpl : frame.payload with
      | Llc sp =>
        rw [hpl] at hE
        have hf_llc : f.payload = .llc (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) := by simp [f, hpl]
        cases harpf : _root_.Link.Arp.ofFrame f with
        | none =>
          have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 :=
            LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
              { station := ⟨hrec_f, harpf, handsUp_llc_none hf_llc, rfl⟩
                missed := rfl
                next := (by cases q1; rfl)
                ip_not_nd := fun _ _ _ h => by
                    cases h; refine ⟨(fun ⟨_, ⟨_, _, _, _, d, hfd, _⟩⟩ => by rw [hf_llc] at hfd; cases hfd), Or.inl inv1.ipv6_enabled⟩
                medium := Or.inr inv1.bareIp_false }⟩
          refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1,
            { run := hE0.trans hE.symm
              cases := Or.inl rfl
              runs := .snoc hrun_tick hstep_ip
              above_nil := rfl
              down_nil := rfl
              time_ok := fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl
              inv := inv1
              now_eq := hnow1_val
              clean := hclean1
              below_eq := Or.inl ⟨rfl, rfl⟩ }⟩
        | some x =>
          have hstep_ign : _root_.Link.Calls.Step c q1 (.station (.arpIgnored b f)) q1 :=
            LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline, { station := ⟨hrec_f, ⟨x, harpf⟩, Or.inr (Or.inl ⟨_, hf_llc⟩), rfl⟩, missed := rfl, next := (by cases q1; rfl), ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv1.bareIp_false }⟩
          refine ⟨.Done, s1, [.tick now1.val, .station (.arpIgnored b f)], q1,
            { run := hE0.trans hE.symm
              cases := Or.inl rfl
              runs := .snoc hrun_tick hstep_ign
              above_nil := rfl
              down_nil := rfl
              time_ok := fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl
              inv := inv1
              now_eq := hnow1_val
              clean := hclean1
              below_eq := Or.inl ⟨rfl, rfl⟩ }⟩
      | Typed kind span =>
        rw [hpl] at hE
        dsimp only at hE
        obtain ⟨hb1_le, hb2_le⟩ := eth_decode_typed_bounds below.bytes hdec hpl
        obtain ⟨sub, hsub_ok, hsub_val⟩ := eth_slice_range_spec below.bytes span.start span.end hb1_le hb2_le
        rw [hsub_ok, Std.bind_ok] at hE
        have hf_typed : f.payload = .typed kind.val (sub.val.map _root_.Link.ofWire) := by simp [f, hpl, hsub_val]
        unfold Link.client at hE
        obtain ⟨own, hown_ok, hown_iff⟩ := sent_here_spec s1 frame.source kind cast
        rw [hown_ok, Std.bind_ok] at hE
        by_cases hown_t : own = true
        · have hsent := hown_iff.mp hown_t
          subst hown_t
          simp only [↓reduceIte] at hE
          have hf_v4 : f.payload = .typed _root_.Link.Eth.etherTypeIPv4 (sub.val.map _root_.Link.ofWire) := by
            rw [hf_typed, hsent.2.1, ipv4_val]
          have hownf : _root_.Link.Eth.OwnMulticast c.station.recog f :=
            (ownMulticast_iff inv1 rfl rfl hcast_eq hf_typed).mpr hsent
          have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 :=
            LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
              { station := ⟨hrec_f, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag, hf_v4]; decide,
                    handsUp_own hownf, rfl⟩
                missed := rfl
                next := (by cases q1; rfl)
                ip_not_nd := fun _ _ _ h => by
                    cases h; refine ⟨(fun ⟨_, ⟨_, _, _, _, d, hfd, _⟩⟩ => by rw [hf_v4] at hfd; cases hfd), Or.inl inv1.ipv6_enabled⟩
                medium := Or.inr inv1.bareIp_false }⟩
          exact ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1,
            { run := hE0.trans hE.symm
              cases := Or.inl rfl
              runs := .snoc hrun_tick hstep_ip
              above_nil := rfl
              down_nil := rfl
              time_ok := fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl
              inv := inv1
              now_eq := hnow1_val
              clean := hclean1
              below_eq := Or.inl ⟨rfl, rfl⟩ }⟩
        have hsent : ¬ (cast = .Multicast ∧ kind = IPV4 ∧ frame.source.val = s1.address.val) :=
          fun h => hown_t (hown_iff.mpr h)
        simp only [Bool.not_eq_true] at hown_t
        subst hown_t
        simp only [Bool.false_eq_true, ↓reduceIte] at hE
        have hnown : ¬ _root_.Link.Eth.OwnMulticast c.station.recog f :=
          fun h => hsent ((ownMulticast_iff inv1 rfl rfl hcast_eq hf_typed).mp h)
        obtain ⟨o_in, input_post⟩ := input_of_spec kind cast sub
        have ho_in := input_post.run
        have ho4 := input_post.ipv4
        have ho6 := input_post.ipv6
        have ho_none := input_post.other
        rw [ho_in, Std.bind_ok] at hE
        by_cases hk4 : kind = IPV4
        · rw [ho4 hk4] at hE
          have hne6 : kind ≠ IPV6 := fun h => by have := hk4.symm.trans h; simp [IPV4, IPV6] at this
          simp only [hne6, ↓reduceIte] at hE
          have hf_v4 : f.payload = .typed _root_.Link.Eth.etherTypeIPv4 (sub.val.map _root_.Link.ofWire) := by rw [hf_typed, hk4, ipv4_val]
          have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f (some (readIpInput (.Ipv4 sub cast))))) q1 :=
            LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
              { station := ⟨hrec_f, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag, hf_v4]; decide,
                    handsUp_typed_ipv4 hrecog hftag hnown hf_v4 hcast_eq, rfl⟩
                missed := rfl
                next := (by cases q1; rfl)
                ip_not_nd := fun _ _ _ h => by
                    cases h; refine ⟨(fun ⟨_, ⟨_, _, _, _, d, hfd, _⟩⟩ => by rw [hf_v4] at hfd; cases hfd), Or.inl inv1.ipv6_enabled⟩
                medium := Or.inr inv1.bareIp_false }⟩
          refine ⟨.Up (.Packet (.Ipv4 sub cast)), s1, [.tick now1.val, .station (.ip b f (some (readIpInput (.Ipv4 sub cast))))], q1,
            { run := hE0.trans hE.symm
              cases := Or.inr ⟨_, rfl⟩
              runs := .snoc hrun_tick hstep_ip
              above_nil := rfl
              down_nil := rfl
              time_ok := fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl
              inv := inv1
              now_eq := hnow1_val
              clean := hclean1
              below_eq := Or.inl ⟨rfl, rfl⟩ }⟩
        · by_cases hk6 : kind = IPV6
          · rw [ho6 hk6] at hE; simp only [hk6, ↓reduceIte] at hE
            have hf_v6 : f.payload = .typed _root_.Link.Eth.etherTypeIPv6 (sub.val.map _root_.Link.ofWire) := by rw [hf_typed, hk6, ipv6_val]
            obtain ⟨env_opt, henv_ok, henv_spec⟩ := LinkLayerReceive.envelope_spec sub
            unfold discovery.Link.discovery at hE
            rw [henv_ok, Std.bind_ok] at hE
            cases env_opt with
            | none =>
              simp only [Std.bind_ok] at hE
              have hgrp_eq : isGroupCast cast = _root_.Link.Eth.isGroup f.dst := by
                cases hcg : cast with
                | Unicast => exact (huni_iff.mp hcg).symm
                | Multicast => exact (hmc_iff.mp hcg).2.symm
                | Broadcast => show true = _root_.Link.Eth.isGroup (macOf frame.destination); rw [hbr_iff.mp hcg, _root_.Link.Eth.isGroup_broadcast]
              have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f (some (readIpInput (.Ipv6 sub (isGroupCast cast)))))) q1 :=
                LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                  { station := ⟨hrec_f, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag, hf_v6]; decide,
                        handsUp_typed_ipv6 hrecog hftag hf_v6 hgrp_eq, rfl⟩
                    missed := rfl
                    next := (by cases q1; rfl)
                    ip_not_nd := fun _ _ _ h => by
                        cases h; exact ⟨fun ⟨_, hnd⟩ => envelope_none_not_carriesNd b f sub hf_v6 henv_ok hnd, Or.inl inv1.ipv6_enabled⟩
                    medium := Or.inr inv1.bareIp_false }⟩
              refine ⟨.Up (.Packet (.Ipv6 sub (isGroupCast cast))), s1, [.tick now1.val, .station (.ip b f (some (readIpInput (.Ipv6 sub (isGroupCast cast)))))], q1,
                { run := hE0.trans hE.symm
                  cases := Or.inr ⟨_, rfl⟩
                  runs := .snoc hrun_tick hstep_ip
                  above_nil := rfl
                  down_nil := rfl
                  time_ok := fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl
                  inv := inv1
                  now_eq := hnow1_val
                  clean := hclean1
                  below_eq := Or.inl ⟨rfl, rfl⟩ }⟩
            | some env =>
              obtain ⟨hstart, hlt, hend, -, hsize, hmatch, hkind⟩ := henv_spec
              have hcarries :
                  let ip : _root_.Link.Nd.IpFields :=
                    { src := ip6Of env.source, dst := ip6Of env.destination,
                      hopLimit := env.hop_limit.val,
                      extensionHeaders := LinkLayerReceive.wireSlice sub 40 env.start.val,
                      securityOverhead := 0, checksumDestination := none }
                  let icmp := LinkLayerReceive.wireSlice sub env.start.val env.end.val
                  _root_.Link.Calls.CarriesNd b f ip icmp :=
                ⟨hrec_f, hftag, sub.val.map _root_.Link.ofWire, hf_v6, hmatch, hkind⟩
              have hctrl_nd : (_root_.Link.Calls.rfc c).controlOnly [] (.frame b) :=
                Or.inr ⟨f, _, _, hcarries⟩
              -- Step 1: `if now1 ≥ s1.due then timers s1 now1 else ok s1`
              have hstep_tim : ∃ st es_t qt,
                  (if now1 ≥ s1.due then discovery.Link.timers Mem s1 now1 else ok s1) = ok st ∧
                  st.now = now1 ∧
                  Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es_t qt ∧
                  (∀ e ∈ es_t, LinkLayerNdRecv.SilentAt c now1.val e) ∧
                  StateInv c st qt ∧
                  TimersQuiescent st := by
                by_cases hdue1 : now1 ≥ s1.due
                · have hdue_v : s1.due.val ≤ s1.now.val := by scalar_tac
                  obtain ⟨st, es_t, qt, tim_post⟩ :=
                    timers_quiescent_full inv1 hdue_v
                  have htim := tim_post.run
                  have hrun_t := tim_post.runs
                  have hsil_t := tim_post.silent
                  have hst_now := tim_post.now_eq
                  have inv_t := tim_post.inv
                  have hq_t := tim_post.quiescent
                  exact ⟨st, es_t, qt, by rw [ite_eq_left hdue1]; exact htim, hst_now,
                    hrun_t, hsil_t, inv_t, hq_t⟩
                · have hlt_due : s1.now.val < s1.due.val := by scalar_tac
                  exact ⟨s1, [], q1, by rw [ite_eq_right hdue1], rfl,
                    .nil rfl, by simp, inv1, timersQuiescent_of_lt_due inv1 hlt_due⟩
              obtain ⟨st, es_t, qt, htim_ok, hst_now, hrun_t, hsil_t, inv_t, hq_t⟩ := hstep_tim
              have htim_ok' : (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok st := htim_ok
              dsimp only at hE
              rw [htim_ok', Std.bind_ok] at hE
              by_cases hst_lt8 : st.owed_len.val < 8
              · obtain ⟨s_out, es_d, q_out, disp_post⟩ :=
                  LinkLayerNdRecv.discovery_read_dispatch_spec (ndRecvDeps c) inv_t b f sub env
                    hstart hlt hend hsize (fun _ => hst_lt8) inv_t.owed_up_len_le hq_t hcarries hrecog
                have hdisp := disp_post.run
                have hrun_d := disp_post.runs
                have hbel_d := disp_post.below_eq
                have hab_d := disp_post.above_nil
                have hup_d := disp_post.up_nil
                have hdn_d := disp_post.down_nil
                have htm_d := disp_post.time_ok
                have hcl_d := disp_post.clean
                have inv_out := disp_post.inv
                have hdisp' := hst_now ▸ hdisp
                have htm_all : ∀ e ∈ es_t ++ es_d, (_root_.Link.Calls.rfc c).time e = none ∨
                    (_root_.Link.Calls.rfc c).time e = some now1.val :=
                  fun e he => (List.mem_append.mp he).elim (fun h1 => (hsil_t e h1).time_eq) (fun h2 => hst_now ▸ htm_d e h2)
                have hs_out_now : s_out.now.val = max s.now.val (min now.val (U64.max - 1)) := by
                  rw [← inv_out.clock_eq, runs_clock_const (LinkLayerState.runs_append hrun_t hrun_d) htm_all rfl, hnow1_val]
                have hrun_all : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([.tick now1.val] ++ (es_t ++ es_d)) q_out :=
                  LinkLayerState.runs_append hrun_tick (LinkLayerState.runs_append hrun_t hrun_d)
                refine ⟨.Done, s_out, [.tick now1.val] ++ (es_t ++ es_d), q_out,
                  { run := ?_
                    cases := Or.inl rfl
                    runs := hrun_all
                    above_nil := by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_above hsil_t, hab_d]; rfl
                    down_nil := by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_down hsil_t, hdn_d]; rfl
                    time_ok := fun e he => by
                        rcases List.mem_append.mp he with h1 | h2
                        · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                        · exact hnow1_val ▸ htm_all e h2
                    inv := inv_out
                    now_eq := hs_out_now
                    clean := ?_
                    below_eq := Or.inl ⟨by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_below hsil_t, hbel_d]; rfl,
                        by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_up hsil_t, hup_d]; rfl⟩ }⟩
                · exact hE0.trans <| hE.symm.trans <| (show ∀ {α β : Type} {r : Result α} {a : α} {f : α → Result β}, r = ok a → (r >>= f) = f a from
                    fun h => by rw [h, bind_tc_ok]) hdisp'
                · intro hclean
                  have hcl1 := hclean1 hclean
                  obtain ⟨hnm1, hnod1⟩ := runs_silent_preserves_not_overdue hrun_t hsil_t hcl1.1 (by rw [hnow1_val]; exact hcl1.2.1) (owedNsMatched_of_stateInv inv1)
                  obtain ⟨hnm2, hnod2⟩ := hcl_d hnm1 (hst_now.symm ▸ hnod1)
                  have := cleanAt_of_not_overdue inv_out hnm2 (by rw [hs_out_now, ← hnow1_val, ← hst_now]; exact hnod2)
                  rwa [hs_out_now] at this
              · have hst_full : st.owed_len.val = 8 := by have := inv_t.owed_len_le; omega
                obtain ⟨s_out, es_d, q_out, disp_post⟩ :=
                  discovery_full_dispatch_spec inv_t b f sub env hstart hlt hend hsize hst_full hq_t hcarries hrecog
                have hdisp := disp_post.run
                have hrun_d := disp_post.runs
                have hab_d := disp_post.above_nil
                have hup_d := disp_post.up_nil
                have hdn_d := disp_post.down_nil
                have htm_d := disp_post.time_ok
                have hcl_d := disp_post.clean
                have inv_out := disp_post.inv
                have hbel_or := disp_post.below_eq
                have hdisp' := hst_now ▸ hdisp
                have htm_all : ∀ e ∈ es_t ++ es_d, (_root_.Link.Calls.rfc c).time e = none ∨
                    (_root_.Link.Calls.rfc c).time e = some now1.val :=
                  fun e he => (List.mem_append.mp he).elim (fun h1 => (hsil_t e h1).time_eq) (fun h2 => hst_now ▸ htm_d e h2)
                have hs_out_now : s_out.now.val = max s.now.val (min now.val (U64.max - 1)) := by
                  rw [← inv_out.clock_eq, runs_clock_const (LinkLayerState.runs_append hrun_t hrun_d) htm_all rfl, hnow1_val]
                have hrun_all : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([.tick now1.val] ++ (es_t ++ es_d)) q_out :=
                  LinkLayerState.runs_append hrun_tick (LinkLayerState.runs_append hrun_t hrun_d)
                have hcl_out : CleanAt c s q (max s.now.val (min now.val (U64.max - 1))) → CleanAt c s_out q_out (max s.now.val (min now.val (U64.max - 1))) := by
                  intro hclean
                  have hcl1 := hclean1 hclean
                  obtain ⟨hnm1, hnod1⟩ := runs_silent_preserves_not_overdue hrun_t hsil_t hcl1.1 (by rw [hnow1_val]; exact hcl1.2.1) (owedNsMatched_of_stateInv inv1)
                  obtain ⟨hnm2, hnod2⟩ := hcl_d hnm1 (hst_now.symm ▸ hnod1)
                  have := cleanAt_of_not_overdue inv_out hnm2 (by rw [hs_out_now, ← hnow1_val, ← hst_now]; exact hnod2)
                  rwa [hs_out_now] at this
                rcases hbel_or with hbel_d | ⟨hbel_nil, hpr_st, hs'_full, hready_or_nd⟩
                · refine ⟨.Done, s_out, [.tick now1.val] ++ (es_t ++ es_d), q_out,
                    { run := ?_
                      cases := Or.inl rfl
                      runs := hrun_all
                      above_nil := by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_above hsil_t, hab_d]; rfl
                      down_nil := by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_down hsil_t, hdn_d]; rfl
                      time_ok := fun e he => by
                          rcases List.mem_append.mp he with h1 | h2
                          · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                          · exact hnow1_val ▸ htm_all e h2
                      inv := inv_out
                      now_eq := hs_out_now
                      clean := hcl_out
                      below_eq := Or.inl ⟨by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_below hsil_t, hbel_d]; rfl,
                          by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_up hsil_t, hup_d]; rfl⟩ }⟩
                  exact hE0.trans <| hE.symm.trans <| (show ∀ {α β : Type} {r : Result α} {a : α} {f : α → Result β}, r = ok a → (r >>= f) = f a from
                    fun h => by rw [h, bind_tc_ok]) hdisp'
                · have hst_pos : st.owed_len > 0#usize := by change 0 < st.owed_len.val; omega
                  have hpr_if : (if st.owed_len > 0#usize then discovery.Link.prune_owed Mem st s1.now else ok st) = ok s_out := by
                    rw [ite_eq_left hst_pos]
                    change discovery.Link.prune_owed Mem st now1 = ok s_out
                    rw [← hst_now]; exact hpr_st
                  have hs_out_now_eq : s_out.now = s1.now := UScalar.eq_of_val_eq (by rw [hs_out_now, hnow1_val])
                  have howes_ns : Machines.Calls.OwesPrepare linkTakes s now :=
                    owes_of_prepare_prefix_ready inv now htim_ok' hpr_if
                      (hready_or_nd.elim Or.inl (fun ⟨len, hdue, hlen, hpos⟩ =>
                        Or.inr (Or.inr (Or.inl ⟨len, hs_out_now_eq ▸ hdue, hs_out_now_eq ▸ hlen, hpos⟩))))
                  refine ⟨.Done, s_out, [.tick now1.val] ++ (es_t ++ es_d), q_out,
                    { run := ?_
                      cases := Or.inl rfl
                      runs := hrun_all
                      above_nil := by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_above hsil_t, hab_d]; rfl
                      down_nil := by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_down hsil_t, hdn_d]; rfl
                      time_ok := fun e he => by
                          rcases List.mem_append.mp he with h1 | h2
                          · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                          · exact hnow1_val ▸ htm_all e h2
                      inv := inv_out
                      now_eq := hs_out_now
                      clean := hcl_out
                      below_eq := Or.inr ⟨rfl, howes_ns, hctrl_nd,
                          by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_below hsil_t, hbel_nil]; rfl,
                          by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_up hsil_t, hup_d]; rfl⟩ }⟩
                  exact hE0.trans <| hE.symm.trans <| (show ∀ {α β : Type} {r : Result α} {a : α} {f : α → Result β}, r = ok a → (r >>= f) = f a from
                    fun h => by rw [h, bind_tc_ok]) hdisp'
          · rw [ho_none hk4 hk6] at hE
            by_cases hkarp : kind = ARP
            · simp only [hkarp, ↓reduceIte] at hE
              have hf_arp : f.payload = .typed _root_.Link.Eth.etherTypeArp (sub.val.map _root_.Link.ofWire) := by rw [hf_typed, hkarp, arp_val]
              rcases LinkLayerArp.arp_frame_spec inv1 b f sub hrec_f hrecog hftag hf_arp with
                ⟨hfull, harpf_eq⟩ | ⟨_, s', es2, q', harpf_ok, hrun2, hbel2, hab2, hup2, hdn2, htm2, inv'⟩
              · rw [harpf_eq] at hE
                -- Step 1: `if s1.now ≥ s1.due then timers Mem s1 s1.now else ok s1 = ok s_t`
                have hstep_t : ∃ s_t es_t q_t,
                    (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t ∧
                    Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es_t q_t ∧
                    (∀ e ∈ es_t, LinkLayerNdRecv.SilentAt c s1.now.val e) ∧
                    s_t.now = s1.now ∧
                    StateInv c s_t q_t := by
                  by_cases hdue : s1.due ≤ s1.now
                  · obtain ⟨s_t, es_t, q_t, tim_post⟩ :=
                      LinkLayerNdCore.timers_spec inv1 hdue
                    have htim := tim_post.run
                    have hrun_t := tim_post.runs
                    have hsil_t := tim_post.silent
                    have hnow_t := tim_post.now_eq
                    have inv_t := tim_post.inv
                    exact ⟨s_t, es_t, q_t, by rw [ite_eq_left hdue]; exact htim, hrun_t, hsil_t, hnow_t, inv_t⟩
                  · exact ⟨s1, [], q1, by rw [ite_eq_right hdue], .nil rfl, by simp, rfl, inv1⟩
                obtain ⟨s_t, es_t, q_t, htim_ok, hrun_t, hsil_t, hs_t_now, inv_t⟩ := hstep_t
                -- Step 2: `if s_t.owed_len > 0#usize then prune_owed Mem s_t s1.now else ok s_t = ok s_p`
                have hstep_p : ∃ s_p es_p q_p,
                    (if s_t.owed_len > 0#usize then discovery.Link.prune_owed Mem s_t s1.now else ok s_t) = ok s_p ∧
                    Machines.Rfc.Runs (fun x => x = q_t) (_root_.Link.Calls.Step c) es_p q_p ∧
                    (∀ e ∈ es_p, LinkLayerNdRecv.SilentAt c s1.now.val e) ∧
                    s_p.now = s1.now ∧
                    StateInv c s_p q_p := by
                  by_cases hpos : s_t.owed_len > 0#usize
                  · obtain ⟨s_p, es_p, q_p, prune_post⟩ :=
                      LinkLayerNdCore.prune_owed_spec inv_t
                    have hpr := prune_post.run
                    have hrun_p := prune_post.runs
                    have hsil_p := prune_post.silent
                    have hnow_p := prune_post.now_eq
                    have inv_p := prune_post.inv
                    exact ⟨s_p, es_p, q_p, by rw [ite_eq_left hpos, ← hs_t_now]; exact hpr,
                      hrun_p, fun e he => hs_t_now ▸ hsil_p e he, hnow_p.trans hs_t_now, inv_p⟩
                  · exact ⟨s_t, [], q_t, by rw [ite_eq_right hpos], .nil rfl, by simp, hs_t_now, inv_t⟩
                obtain ⟨s_p, es_p, q_p, hpr_ok, hrun_p, hsil_p, hs_p_now, inv_p⟩ := hstep_p
                -- Step 3: `reclaim_unready_owed Mem s_p s1.now`
                obtain ⟨admitted, rec_post_ex⟩ :=
                  reclaim_unready_owed_spec inv_p
                obtain ⟨s2, es_r, q2, rec_post⟩ := rec_post_ex
                have hrec_ok := rec_post.run
                have hrun_r := rec_post.runs
                have hsil_r := rec_post.silent
                have hs2_eq := rec_post.frame
                have inv2 := rec_post.inv
                have hadm_t := rec_post.admitted_true
                have hadm_f := rec_post.admitted_false
                have hrec_ok' : discovery.Link.reclaim_unready_owed Mem s_p s1.now = ok (admitted, s2) :=
                  hs_p_now ▸ hrec_ok
                have hs2_now : s2.now = s1.now := (by rw [hs2_eq] : s2.now = s_p.now).trans hs_p_now
                have hrun_pre := LinkLayerState.runs_append hrun_t (LinkLayerState.runs_append hrun_p hrun_r)
                have hsil_pre : ∀ e ∈ es_t ++ (es_p ++ es_r), LinkLayerNdRecv.SilentAt c s1.now.val e := by
                  intro e he
                  rcases List.mem_append.mp he with ht | hpr_e
                  · exact hsil_t e ht
                  · rcases List.mem_append.mp hpr_e with hp | hr
                    · exact hsil_p e hp
                    · exact hs_p_now ▸ hsil_r e hr
                have hbel_pre := flatMap_silent_below hsil_pre
                have hab_pre := flatMap_silent_above hsil_pre
                have hup_pre := flatMap_silent_up hsil_pre
                have hdn_pre := flatMap_silent_down hsil_pre
                have htm_pre : ∀ e ∈ es_t ++ (es_p ++ es_r), (_root_.Link.Calls.rfc c).time e = none ∨
                    (_root_.Link.Calls.rfc c).time e = some s1.now.val := fun e he => (hsil_pre e he).time_eq
                have hcl_pre : CleanAt c s1 q1 s1.now.val → CleanAt c s2 q2 s1.now.val := fun hclean => by
                  obtain ⟨hnm', hnod'⟩ := runs_silent_preserves_not_overdue hrun_pre hsil_pre
                    hclean.1 hclean.2.1 (owedNsMatched_of_stateInv inv1)
                  exact hs2_now ▸ cleanAt_of_not_overdue inv2 hnm' (hs2_now.symm ▸ hnod')
                rw [htim_ok, Std.bind_ok, hpr_ok, Std.bind_ok, hrec_ok', bind_ok_pair] at hE
                cases hadm : admitted with
                | false =>
                  obtain ⟨hs2_eq_p, -, -, -, hready_or_nd⟩ := hadm_f hadm
                  simp only [hadm, Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hE
                  have howes_arp : Machines.Calls.OwesPrepare linkTakes s now :=
                    owes_of_prepare_prefix_ready inv now htim_ok hpr_ok
                      (hready_or_nd.elim Or.inl (fun ⟨len, hdue, hlen, hpos⟩ =>
                        Or.inr (Or.inr (Or.inl ⟨len, hs_p_now ▸ hdue, hs_p_now ▸ hlen, hpos⟩))))
                  have hctrl_arp : (_root_.Link.Calls.rfc c).controlOnly [] (.frame b) :=
                    Or.inl ⟨f, hrec_f, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag, hf_arp]⟩
                  refine ⟨.Done, s2, [.tick now1.val] ++ (es_t ++ (es_p ++ es_r)), q2,
                    { run := hE0.trans hE.symm
                      cases := Or.inl rfl
                      runs := LinkLayerState.runs_append hrun_tick hrun_pre
                      above_nil := by rw [List.flatMap_append, hab_pre]; rfl
                      down_nil := by rw [List.flatMap_append, hdn_pre]; rfl
                      time_ok := fun e he => by
                          rcases List.mem_append.mp he with h1 | h2
                          · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                          · exact hnow1_val ▸ htm_pre e h2
                      inv := inv2
                      now_eq := by rw [hs2_now]; exact hnow1_val
                      clean := fun hclean => hnow1_val ▸ hcl_pre (hnow1_val.symm ▸ hclean1 hclean)
                      below_eq := Or.inr ⟨rfl, howes_arp, hctrl_arp,
                          by rw [List.flatMap_append, hbel_pre]; rfl,
                          by rw [List.flatMap_append, hup_pre]; rfl⟩ }⟩
                | true =>
                  simp only [hadm, ↓reduceIte] at hE
                  have hlt8 : s2.owed_len.val < 8 := hadm_t hadm
                  obtain ⟨s', es_a, q', arp_post⟩ :=
                    LinkLayerArp.arp_spec inv2 b f sub hrec_f hrecog hftag hf_arp hlt8
                  have harp_ok := arp_post.run
                  have hrun_a := arp_post.runs
                  have hbel_a := arp_post.below_out
                  have hab_a := arp_post.above_out
                  have hup_a := arp_post.up_out
                  have hdn_a := arp_post.down_out
                  have htm_a := arp_post.time_ok
                  have inv' := arp_post.inv
                  rw [hs2_now] at harp_ok
                  rw [harp_ok, Std.bind_ok] at hE
                  have hno_nd_a := hno_nd_of_arp f _ hrec_f hf_arp q2 q' es_a hrun_a hbel_a
                  have hs'_now : s'.now.val = max s.now.val (min now.val (U64.max - 1)) := by
                    rw [← inv'.clock_eq, runs_clock_const hrun_a (by simpa [hs2_now] using htm_a) (by rw [inv2.clock_eq, hs2_now]), hnow1_val]
                  refine ⟨.Done, s', [.tick now1.val] ++ ((es_t ++ (es_p ++ es_r)) ++ es_a), q',
                    { run := hE0.trans hE.symm
                      cases := Or.inl rfl
                      runs := LinkLayerState.runs_append hrun_tick (LinkLayerState.runs_append hrun_pre hrun_a)
                      above_nil := by rw [List.flatMap_append, List.flatMap_append, hab_pre, hab_a]; rfl
                      down_nil := by rw [List.flatMap_append, List.flatMap_append, hdn_pre, hdn_a]; rfl
                      time_ok := fun e he => by
                          rcases List.mem_append.mp he with h1 | h2
                          · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                          · rcases List.mem_append.mp h2 with hp | ha
                            · exact hnow1_val ▸ htm_pre e hp
                            · exact hnow1_val ▸ (by simpa [hs2_now] using htm_a e ha)
                      inv := inv'
                      now_eq := hs'_now
                      clean := ?_
                      below_eq := Or.inl ⟨by rw [List.flatMap_append, List.flatMap_append, hbel_pre, hbel_a]; rfl,
                          by rw [List.flatMap_append, List.flatMap_append, hup_pre, hup_a]; rfl⟩ }⟩
                  intro hclean
                  have hcl2 := hcl_pre (hnow1_val.symm ▸ hclean1 hclean)
                  obtain ⟨hnm', hnod'⟩ := runs_no_nd_preserves_not_overdue hrun_a hab_a hup_a hdn_a
                    (by simpa [hs2_now] using htm_a) hno_nd_a hcl2.1 hcl2.2.1 (owedNsMatched_of_stateInv inv2)
                  have := cleanAt_of_not_overdue inv' hnm' (by rw [hs'_now, ← hnow1_val]; exact hnod')
                  rwa [hs'_now] at this
              · rw [harpf_ok, Std.bind_ok] at hE
                have hno_nd_2 := hno_nd_of_arp f _ hrec_f hf_arp q1 q' es2 hrun2 hbel2
                have hs'_now : s'.now.val = max s.now.val (min now.val (U64.max - 1)) := by
                  rw [← inv'.clock_eq, runs_clock_const hrun2 htm2 rfl, hnow1_val]
                refine ⟨.Done, s', [.tick now1.val] ++ es2, q',
                  { run := hE0.trans hE.symm
                    cases := Or.inl rfl
                    runs := LinkLayerState.runs_append hrun_tick hrun2
                    above_nil := by rw [List.flatMap_append, hab2]; rfl
                    down_nil := by rw [List.flatMap_append, hdn2]; rfl
                    time_ok := fun e he => by
                        rcases List.mem_append.mp he with h1 | h2
                        · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                        · exact hnow1_val ▸ htm2 e h2
                    inv := inv'
                    now_eq := hs'_now
                    clean := ?_
                    below_eq := Or.inl ⟨by rw [List.flatMap_append, hbel2]; rfl, by rw [List.flatMap_append, hup2]; rfl⟩ }⟩
                intro hclean
                have hcl1 := hclean1 hclean
                obtain ⟨hnm', hnod'⟩ := runs_no_nd_preserves_not_overdue hrun2 hab2 hup2 hdn2 htm2 hno_nd_2
                  hcl1.1 (by rw [hnow1_val]; exact hcl1.2.1) (owedNsMatched_of_stateInv inv1)
                have := cleanAt_of_not_overdue inv' hnm' (by rw [hs'_now, ← hnow1_val]; exact hnod')
                rwa [hs'_now] at this
            · simp only [hkarp, ↓reduceIte] at hE
              have hne4_v : kind.val ≠ _root_.Link.Eth.etherTypeIPv4 := fun h => hk4 (UScalar.eq_of_val_eq (by rw [h, ipv4_val]))
              have hne6_v : kind.val ≠ _root_.Link.Eth.etherTypeIPv6 := fun h => hk6 (UScalar.eq_of_val_eq (by rw [h, ipv6_val]))
              have hnearp_v : kind.val ≠ _root_.Link.Eth.etherTypeArp := fun h => hkarp (UScalar.eq_of_val_eq (by rw [h, arp_val]))
              have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 :=
                LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                  { station := ⟨hrec_f, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag, hf_typed, hnearp_v],
                        handsUp_typed_other hf_typed hne4_v hne6_v, rfl⟩
                    missed := rfl
                    next := (by cases q1; rfl)
                    ip_not_nd := fun _ _ _ h => by
                        cases h; refine ⟨fun ⟨_, ⟨_, _, _, _, d, hfd, _⟩⟩ => by rw [hf_typed] at hfd; exact hne6_v (_root_.Link.Eth.Payload.typed.inj hfd).1, Or.inl inv1.ipv6_enabled⟩
                    medium := Or.inr inv1.bareIp_false }⟩
              refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1,
                { run := hE0.trans hE.symm
                  cases := Or.inl rfl
                  runs := .snoc hrun_tick hstep_ip
                  above_nil := rfl
                  down_nil := rfl
                  time_ok := fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl
                  inv := inv1
                  now_eq := hnow1_val
                  clean := hclean1
                  below_eq := Or.inl ⟨rfl, rfl⟩ }⟩

#print axioms prepare_prefix_spec
#print axioms owes_of_prepare_prefix_ready
#print axioms prepare_none_of_prefix_readback
#print axioms arrive_dispatch_top_spec

end LinkLayerNdBridge
