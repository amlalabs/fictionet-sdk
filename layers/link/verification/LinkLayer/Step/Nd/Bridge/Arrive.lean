import LinkLayer.Effect.Prepare
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.Discovery.ArpKeptRx
import LinkLayer.Lemmas.NoHangs.SilentArp
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Frame
import LinkLayer.Lemmas.Arp.Receive
import LinkLayer.Lemmas.Eth.ArriveDecode
import LinkLayer.Lemmas.Nd.Bridge.Arrive.Dispatch
import LinkLayer.Lemmas.Nd.Bridge.Arrive.Prepare
import LinkLayer.Lemmas.Nd.Bridge.Arrive.HeldBack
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
import LinkLayer.Lemmas.WakeProgress.Burst
import LinkLayer.Effect.Constants

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

This file: `arrive_dispatch_top_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerEthArrive LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

/-- Bridge for `LinkLayerTop.TopDeps.arrive_dispatch_spec` with exact refused-control readback. -/
theorem arrive_dispatch_top_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (now : U64) (below : fictionet_interface_frames.Wire (Slice U8))
    (fits : below.bytes.length ≤ s.receive_limit.val) :
    ∃ a s' es q', ArriveDispatchTopSpecPost c s q now below a s' es q' := by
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
  obtain ⟨lng, hlong, -⟩ := LinkEffect.longest_frame_ok Mem s1 inv.device_mtu_bounds.2
  have hlng := LinkEffect.longest_frame_envelope Mem s1 hlong
  have hlim : ¬ Slice.len below.bytes > s.receive_limit := Nat.not_lt.mpr fits
  have hadv : Link.advance Mem { s with medium := .Ethernet } (callNow now) = ok s1 := by
    rw [hs_eth, advance_spec, callNow_callNow]
  obtain ⟨dec_out, hdisp, hreceives, hbounds⟩ :=
    arrive_decoded s s1 now (callNow now) below (call_time_eq now) inv.medium hadv hlim hlong hlng
  obtain ⟨E, hE0⟩ : ∃ E, linkTakes.arrive s now below = E := ⟨_, rfl⟩
  rw [hE0] at hdisp
  -- Helper: any run of ARP events (`below = [.frame b]` where `f.payload = .typed etherTypeArp _`) contains no `.nd` event!
  have hno_nd_of_arp : ∀ (f : _root_.Link.Eth.Frame) (d_arp : _root_.Link.Bytes)
      (hrec : _root_.Link.Eth.Receives b (.ok f))
      (hpay : f.payload = .typed _root_.Link.Eth.etherTypeArp d_arp)
      (qa qb : _root_.Link.Calls.State) (xs : List _root_.Link.Calls.Ev),
      Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) xs qb →
      xs.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] →
      ∀ e ∈ xs, ∀ b' f' t' ip icmp out d declined router, e ≠ .nd b' f' t' ip icmp out d declined router := by
    intro f d_arp hrec hpay qa qb xs hr hbel e he b' f' t' ip icmp out d declined router hnd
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
    have hE : ok (.Done, s1) = E := by cases hdisp; rfl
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
        arp_record := ArriveArpRecord.of_rows inv inv1 rfl (.refl _) (fun _ member => member)
        now_eq := hnow1_val
        clean := hclean1
        below_eq := Or.inl ⟨rfl, rfl⟩ }⟩
  | Ok frame =>
    let f : _root_.Link.Eth.Frame :=
      { dst := macOf frame.destination, src := macOf frame.source
        tag := frame.tag.map fun v => _root_.Link.Eth.tciOf (v.val / 256) (v.val % 256)
        payload := match frame.payload with
          | .Typed n sp => .typed n.val (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire)
          | .Llc sp => .llc (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) }
    have hrec_f : _root_.Link.Eth.Receives b (.ok f) := hreceives
    by_cases htagged : frame.tag.isSome = true
    · -- A tagged frame: not this station's (RFC 894, RFC 826, RFC 2464 section 3)
      have hE : ok (.Done, s1) = E := by
        cases hdisp with
        | typed untagged => rw [untagged] at htagged; cases htagged
        | _ => rfl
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
          arp_record := ArriveArpRecord.of_rows inv inv1 rfl (.refl _) (fun _ member => member)
          now_eq := hnow1_val
          clean := hclean1
          below_eq := Or.inl ⟨rfl, rfl⟩ }⟩
    have hftag : f.tag = none := by cases h : frame.tag <;> simp_all [f]
    obtain ⟨cast, cast_post⟩ := LinkLayerEthArrive.cast_of_spec frame.destination
    have hcast_ok := cast_post.run
    have hcast_eq := cast_post.read_cast
    have hbr_iff := cast_post.broadcast_iff
    have hmc_iff := cast_post.multicast_iff
    have huni_iff := cast_post.unicast_iff
    by_cases hdrop_uni : (!isGroupCast cast) && decide (frame.destination.val ≠ s1.address.val)
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hdrop_uni
      have hcast_uni : cast = .Unicast := by cases hcg : cast <;> simp [hcg, isGroupCast] at hdrop_uni ⊢
      have hE : ok (.Done, s1) = E := by
        cases hdisp with
        | typed _ casting mine =>
          rw [hcast_ok, ok.injEq] at casting
          subst casting
          exact absurd (by rw [mine hcast_uni]) hdrop_uni.2
        | _ => rfl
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
            arp_record := ArriveArpRecord.of_rows inv inv1 rfl (.refl _) (fun _ member => member)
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
            arp_record := ArriveArpRecord.of_rows inv inv1 rfl (.refl _) (fun _ member => member)
            now_eq := hnow1_val
            clean := hclean1
            below_eq := Or.inl ⟨rfl, rfl⟩ }⟩
    · have hnot_other : ∀ {r}, cast_of frame.destination = ok .Unicast → frame.destination ≠ s1.address → r = E := by
        intro r unicast away
        rw [hcast_ok, ok.injEq] at unicast
        subst unicast
        have differ : frame.destination.val ≠ s1.address.val := fun h => away (Std.Array.ext _ _ h)
        exact (hdrop_uni (by simp [isGroupCast, differ])).elim
      have hrecog : c.station.recog.Recognizes f.dst := by
        apply (recognizes_iff_of_stateInv inv1 frame.destination).mpr
        cases hg : _root_.Link.Eth.isGroup (macOf frame.destination) with
        | true => exact Or.inl rfl
        | false => right; by_contra hne; apply hdrop_uni; simp [huni_iff.mpr hg, isGroupCast, hne]
      cases hpl : frame.payload with
      | Llc sp =>
        have hE : ok (.Done, s1) = E := by
          cases hdisp with
          | typed _ _ _ typed => rw [hpl] at typed; cases typed
          | _ => rfl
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
              arp_record := ArriveArpRecord.of_rows inv inv1 rfl (.refl _) (fun _ member => member)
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
              arp_record := ArriveArpRecord.of_rows inv inv1 rfl (.refl _) (fun _ member => member)
              now_eq := hnow1_val
              clean := hclean1
              below_eq := Or.inl ⟨rfl, rfl⟩ }⟩
      | Typed kind span =>
        have hE : (do
            let sub ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) below.bytes
              { start := span.start, «end» := span.end }
            Link.client Mem s1 frame.source kind cast sub) = E := by
          cases hdisp with
          | tagged tag => exact absurd tag htagged
          | other _ unicast away => exact hnot_other unicast away
          | llc _ _ _ llc => rw [hpl] at llc; cases llc
          | typed _ casting _ typed =>
            rw [hcast_ok, ok.injEq] at casting
            subst casting
            rw [hpl] at typed
            cases typed
            rfl
        obtain ⟨hb1_le, hb2_le⟩ := hbounds frame kind span rfl hpl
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
              arp_record := ArriveArpRecord.of_rows inv inv1 rfl (.refl _) (fun _ member => member)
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
          have hne6 : kind ≠ IPV6 := fun h => by have := hk4.symm.trans h; simp [LinkEffect.ipv4_eq, LinkEffect.ipv6_eq] at this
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
              arp_record := ArriveArpRecord.of_rows inv inv1 rfl (.refl _) (fun _ member => member)
              now_eq := hnow1_val
              clean := hclean1
              below_eq := Or.inl ⟨rfl, rfl⟩
              typed := .inl ⟨f, _, _, hrec_f, hf_typed⟩ }⟩
        · by_cases hk6 : kind = IPV6
          · rw [ho6 hk6] at hE
            have hdis_f : Link.ipv6_disabled Mem s1 = ok false :=
              LinkEffect.ipv6_disabled_false Mem s1 (Nat.le_trans inv1.mtu_bounds.1 inv1.mtu_bounds.2)
            simp only [hk6, ↓reduceIte, hdis_f, Std.bind_ok, Bool.false_eq_true] at hE
            have hf_v6 : f.payload = .typed _root_.Link.Eth.etherTypeIPv6 (sub.val.map _root_.Link.ofWire) := by rw [hf_typed, hk6, ipv6_val]
            obtain ⟨env_opt, henv_ok, henv_spec⟩ := LinkLayerReceive.envelope_spec sub
            have physical := hE
            have rowsOfDone {out : ArrayLink} (done : ok (.Done, out) = E) :
                out.neighbours = s.neighbours := by
              obtain ⟨⟨consumed, reached⟩, read, returned⟩ := Library.bind_ok_inv (physical.trans done.symm)
              have rows := (discovery_step_kept read).unchanged.1
              let dropped : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
                  fictionet_interface_frames.Device := .Done
              cases consumed
              · have end_ : ok (.Up (.Packet (.Ipv6 sub (isGroupCast cast))), reached) =
                    ok (dropped, out) := returned
                have impossible := (Library.ok_pair_inj end_).1
                unfold dropped at impossible
                cases impossible
              · have end_ : ok (dropped, reached) = ok (dropped, out) := returned
                exact (congrArg (·.neighbours) (Library.ok_pair_inj end_).2).symm.trans rows
            have noArpNd {es : List _root_.Link.Calls.Ev} {q' : _root_.Link.Calls.State}
                (runs : Machines.Rfc.Runs (· = q) (_root_.Link.Calls.Step c) es q')
                (heard : ∀ event ∈ es.flatMap (_root_.Link.Calls.rfc c).below, event = .frame b) :
                ∀ raw frame at_ checks packet, .station (.arp raw frame at_ checks packet) ∉ es := by
              intro raw frame at_ checks packet member
              induction runs with
              | nil _ => cases member
              | @snoc prefix_ _ _ ev _ step ih =>
                rcases List.mem_append.mp member with earlier | last
                · exact ih (fun event inside => heard event (by
                    rw [List.flatMap_append]; exact List.mem_append_left _ inside)) earlier
                · have frameIn : _root_.Link.Calls.Below.frame raw ∈
                      ((prefix_ ++ [ev]).flatMap (_root_.Link.Calls.rfc c).below) :=
                    List.mem_flatMap_of_mem (List.mem_append_right _ last) (List.mem_cons_self ..)
                  cases heard _ frameIn
                  cases List.mem_singleton.mp last
                  obtain ⟨_, _, ⟨seen, _, _, arp, _⟩, _⟩ := step
                  cases seen.ok_unique hrec_f
                  simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hf_v6] at arp
                  exact (by decide : _root_.Link.Eth.etherTypeIPv6 ≠ _root_.Link.Eth.etherTypeArp) arp.2.1
            have ndRecord {out : ArrayLink} {es : List _root_.Link.Calls.Ev} {q' : _root_.Link.Calls.State}
                (state : StateInv c out q')
                (runs : Machines.Rfc.Runs (· = q) (_root_.Link.Calls.Step c) es q')
                (done : ok (.Done, out) = E)
                (heard : ∀ event ∈ es.flatMap (_root_.Link.Calls.rfc c).below, event = .frame b) :
                ArriveArpRecord c s q out q' := by
              obtain ⟨pairs, requests⟩ := LinkNoHangs.runs_arp_record_without_receive runs (noArpNd runs heard)
              exact ArriveArpRecord.of_rows inv state (rowsOfDone done) pairs requests
            unfold discovery.Link.discovery at hE
            rw [hdis_f, Std.bind_ok] at hE
            simp only [Bool.false_eq_true, ↓reduceIte] at hE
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
                  arp_record := ArriveArpRecord.of_rows inv inv1 rfl (.refl _) (fun _ member => member)
                  now_eq := hnow1_val
                  clean := hclean1
                  below_eq := Or.inl ⟨rfl, rfl⟩
                  typed := .inl ⟨f, _, _, hrec_f, hf_typed⟩ }⟩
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
                have done : ok (.Done, s_out) = E :=
                  (hE.symm.trans <| (show ∀ {α β : Type} {r : Result α} {a : α} {f : α → Result β}, r = ok a → (r >>= f) = f a from
                    fun h => by rw [h, bind_tc_ok]) hdisp').symm
                refine ⟨.Done, s_out, [.tick now1.val] ++ (es_t ++ es_d), q_out,
                  { run := hE0.trans done.symm
                    cases := Or.inl rfl
                    runs := hrun_all
                    above_nil := by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_above hsil_t, hab_d]; rfl
                    down_nil := by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_down hsil_t, hdn_d]; rfl
                    time_ok := fun e he => by
                        rcases List.mem_append.mp he with h1 | h2
                        · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                        · exact hnow1_val ▸ htm_all e h2
                    inv := inv_out
                    arp_record := ndRecord inv_out hrun_all done (by
                      intro event member
                      rw [List.flatMap_append, List.flatMap_append, flatMap_silent_below hsil_t, hbel_d] at member
                      exact List.mem_singleton.mp member)
                    now_eq := hs_out_now
                    clean := ?_
                    typed := .inl ⟨f, _, _, hrec_f, hf_typed⟩
                    below_eq := Or.inl ⟨by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_below hsil_t, hbel_d]; rfl,
                        by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_up hsil_t, hup_d]; rfl⟩ }⟩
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
                rcases hbel_or with hbel_d | ⟨hbel_nil, hpr_st, hs'_full⟩
                · have done : ok (.Done, s_out) = E :=
                    (hE.symm.trans <| (show ∀ {α β : Type} {r : Result α} {a : α} {f : α → Result β}, r = ok a → (r >>= f) = f a from
                      fun h => by rw [h, bind_tc_ok]) hdisp').symm
                  refine ⟨.Done, s_out, [.tick now1.val] ++ (es_t ++ es_d), q_out,
                    { run := hE0.trans done.symm
                      cases := Or.inl rfl
                      runs := hrun_all
                      above_nil := by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_above hsil_t, hab_d]; rfl
                      down_nil := by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_down hsil_t, hdn_d]; rfl
                      time_ok := fun e he => by
                          rcases List.mem_append.mp he with h1 | h2
                          · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                          · exact hnow1_val ▸ htm_all e h2
                      inv := inv_out
                      arp_record := ndRecord inv_out hrun_all done (by
                        intro event member
                        rw [List.flatMap_append, List.flatMap_append, flatMap_silent_below hsil_t, hbel_d] at member
                        exact List.mem_singleton.mp member)
                      now_eq := hs_out_now
                      clean := hcl_out
                      typed := .inl ⟨f, _, _, hrec_f, hf_typed⟩
                      below_eq := Or.inl ⟨by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_below hsil_t, hbel_d]; rfl,
                          by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_up hsil_t, hup_d]; rfl⟩ }⟩
                · have hst_pos : st.owed_len > 0#usize := by change 0 < st.owed_len.val; omega
                  have hpr_if : (if st.owed_len > 0#usize then discovery.Link.prune_owed Mem st s1.now else ok st) = ok s_out := by
                    rw [ite_eq_left hst_pos]
                    change discovery.Link.prune_owed Mem st now1 = ok s_out
                    rw [← hst_now]; exact hpr_st
                  have howes_ns : Machines.Calls.OwesPrepare linkTakes s now ∨
                      Machines.Calls.HeldBack linkTakes s now := by
                    rcases owes_of_prepare_prefix_ready inv now htim_ok' hpr_if (Or.inl (by omega)) with h | _
                    · exact Or.inl h
                    · -- The owed queue is full and its front frame was deferred at the
                      -- link's time: `prepare` answers none, and after `unblocked` it offers
                      -- that frame.
                      exact Or.inr (heldBack_of_settle
                        { advance := advance_spec s now, timers := LinkEffect.timers_of_ite Mem htim_ok',
                          prune := LinkEffect.prune_of_ite Mem hpr_if } (by omega) inv_out.owed_start_lt)
                  have done : ok (.Done, s_out) = E :=
                    (hE.symm.trans <| (show ∀ {α β : Type} {r : Result α} {a : α} {f : α → Result β}, r = ok a → (r >>= f) = f a from
                      fun h => by rw [h, bind_tc_ok]) hdisp').symm
                  refine ⟨.Done, s_out, [.tick now1.val] ++ (es_t ++ es_d), q_out,
                    { run := hE0.trans done.symm
                      cases := Or.inl rfl
                      runs := hrun_all
                      above_nil := by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_above hsil_t, hab_d]; rfl
                      down_nil := by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_down hsil_t, hdn_d]; rfl
                      time_ok := fun e he => by
                          rcases List.mem_append.mp he with h1 | h2
                          · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                          · exact hnow1_val ▸ htm_all e h2
                      inv := inv_out
                      arp_record := ndRecord inv_out hrun_all done (by
                        intro event member
                        rw [List.flatMap_append, List.flatMap_append, flatMap_silent_below hsil_t, hbel_nil] at member
                        cases member)
                      now_eq := hs_out_now
                      clean := hcl_out
                      typed := .inl ⟨f, _, _, hrec_f, hf_typed⟩
                      below_eq := Or.inr ⟨rfl, howes_ns, by omega, hctrl_nd,
                          by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_below hsil_t, hbel_nil]; rfl,
                          by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_up hsil_t, hup_d]; rfl⟩ }⟩
          · rw [ho_none hk4 hk6] at hE
            by_cases hkarp : kind = ARP
            · simp only [hkarp, ↓reduceIte] at hE
              have hf_arp : f.payload = .typed _root_.Link.Eth.etherTypeArp (sub.val.map _root_.Link.ofWire) := by rw [hf_typed, hkarp, arp_val]
              rcases LinkLayerArp.arp_frame_spec_kept inv1 b f sub hrec_f hrecog hftag hf_arp with
                ⟨hfull, harpf_eq⟩ | ⟨_, s', es2, q', harpf_ok, hrun2, hbel2, hab2, hup2, hdn2, htm2, inv', table2, requests2⟩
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
                -- Step 2: `prune_owed Mem s_t s1.now = ok s_p`
                obtain ⟨s_p, es_p, q_p, prune_post⟩ := LinkLayerNdCore.prune_owed_spec inv_t
                have hpr_raw := prune_post.run
                have hrun_p := prune_post.runs
                have hsil_p : ∀ e ∈ es_p, LinkLayerNdRecv.SilentAt c s1.now.val e :=
                  fun e he => hs_t_now ▸ prune_post.silent e he
                have hs_p_now : s_p.now = s1.now := prune_post.now_eq.trans hs_t_now
                have inv_p := prune_post.inv
                have hpr_ok : discovery.Link.prune_owed Mem s_t s1.now = ok s_p := by
                  rw [← hs_t_now]; exact hpr_raw
                have hrun_pre := LinkLayerState.runs_append hrun_t hrun_p
                have hsil_pre : ∀ e ∈ es_t ++ es_p, LinkLayerNdRecv.SilentAt c s1.now.val e :=
                  fun e he => (List.mem_append.mp he).elim (hsil_t e) (hsil_p e)
                have rows_t : s_t.neighbours = s.neighbours := by
                  split at htim_ok
                  · exact (timers_step_kept htim_ok).unchanged.1
                  · obtain rfl := Library.ok_inj htim_ok
                    rfl
                have rows_p : s_p.neighbours = s.neighbours :=
                  (prune_owed_step_kept hpr_raw).unchanged.1.trans rows_t
                obtain ⟨_, asked_pre, table_pre⟩ := LinkNoHangs.runs_arp_record hrun_pre hsil_pre
                have priorArp : ArriveArpRecord c s q s_p q_p :=
                  ArriveArpRecord.of_rows inv inv_p rows_p table_pre (fun _ member => asked_pre.symm ▸ member)
                have hbel_pre := flatMap_silent_below hsil_pre
                have hab_pre := flatMap_silent_above hsil_pre
                have hup_pre := flatMap_silent_up hsil_pre
                have hdn_pre := flatMap_silent_down hsil_pre
                have htm_pre : ∀ e ∈ es_t ++ es_p, (_root_.Link.Calls.rfc c).time e = none ∨
                    (_root_.Link.Calls.rfc c).time e = some s1.now.val := fun e he => (hsil_pre e he).time_eq
                have hcl_pre : CleanAt c s1 q1 s1.now.val → CleanAt c s_p q_p s1.now.val := fun hclean => by
                  obtain ⟨hnm', hnod'⟩ := runs_silent_preserves_not_overdue hrun_pre hsil_pre
                    hclean.1 hclean.2.1 (owedNsMatched_of_stateInv inv1)
                  exact hs_p_now ▸ cleanAt_of_not_overdue inv_p hnm' (hs_p_now.symm ▸ hnod')
                rw [htim_ok, Std.bind_ok, hpr_ok, Std.bind_ok] at hE
                by_cases hsp_full : s_p.owed_len = 8#usize
                · rw [ite_eq_left hsp_full, Std.bind_ok] at hE
                  have hst_pos : s_t.owed_len > 0#usize := by
                    by_contra hnot
                    have hst0 : s_t.owed_len.val = 0 := by
                      have : ¬ (0 < s_t.owed_len.val) := hnot; omega
                    rw [LinkEffect.prune_owed_eq] at hpr_raw
                    have hle_t : ∃ s_a q_a, (if s_t.now ≥ s_t.due then discovery.Link.timers Mem s_t s_t.now else ok s_t) = ok s_a ∧
                        s_a.owed_len.val ≤ s_t.owed_len.val ∧ StateInv c s_a q_a := by
                      by_cases hd : s_t.due ≤ s_t.now
                      · obtain ⟨s_a, _, q_a, tp⟩ := LinkLayerNdCore.timers_spec inv_t hd
                        exact ⟨s_a, q_a, by rw [ite_eq_left hd]; exact tp.run,
                          (LinkLayerWakeProgress.linkBurst_timers_le inv_t hd tp.run).2.2.1, tp.inv⟩
                      · exact ⟨s_t, q_t, by rw [ite_eq_right hd], le_refl _, inv_t⟩
                    obtain ⟨s_a, q_a, hsa, hsa_ol, inv_a⟩ := hle_t
                    obtain ⟨s_b, _, _, ep⟩ := LinkLayerNdCore.expire_anycast_owed_spec inv_a
                    rw [hsa, Std.bind_ok] at hpr_raw
                    have hsa_now : s_a.now = s_t.now := by
                      by_cases hd : s_t.due ≤ s_t.now
                      · rw [ite_eq_left hd] at hsa
                        obtain ⟨s_a', _, _, tp⟩ := LinkLayerNdCore.timers_spec inv_t hd
                        rw [tp.run, ok.injEq] at hsa; subst hsa; exact tp.now_eq
                      · rw [ite_eq_right hd, ok.injEq] at hsa; subst hsa; rfl
                    rw [← hsa_now, ep.run, ok.injEq] at hpr_raw
                    have hsp_ol : s_p.owed_len.val = s_b.owed_len.val := by rw [← hpr_raw]
                    have hsp8 : s_p.owed_len.val = 8 := by rw [hsp_full]; rfl
                    have := ep.owed_len_le
                    omega
                  have hpr_if : (if s_t.owed_len > 0#usize then discovery.Link.prune_owed Mem s_t s1.now else ok s_t) = ok s_p := by
                    rw [ite_eq_left hst_pos]; exact hpr_ok
                  have howes_arp : Machines.Calls.OwesPrepare linkTakes s now ∨
                      Machines.Calls.HeldBack linkTakes s now := by
                    rcases owes_of_prepare_prefix_ready inv now htim_ok hpr_if (Or.inl (by rw [hsp_full]; decide)) with h | _
                    · exact Or.inl h
                    · -- The owed queue is full and its front frame was deferred at the
                      -- link's time: `prepare` answers none, and after `unblocked` it offers
                      -- that frame.
                      exact Or.inr (heldBack_of_settle
                        { advance := advance_spec s now, timers := LinkEffect.timers_of_ite Mem htim_ok,
                          prune := LinkEffect.prune_of_ite Mem hpr_if } (by rw [hsp_full]; decide)
                        inv_p.owed_start_lt)
                  have hctrl_arp : (_root_.Link.Calls.rfc c).controlOnly [] (.frame b) :=
                    Or.inl ⟨f, hrec_f, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag, hf_arp]⟩
                  refine ⟨.Done, s_p, [.tick now1.val] ++ (es_t ++ es_p), q_p,
                    { run := hE0.trans hE.symm
                      cases := Or.inl rfl
                      runs := LinkLayerState.runs_append hrun_tick hrun_pre
                      above_nil := by rw [List.flatMap_append, hab_pre]; rfl
                      down_nil := by rw [List.flatMap_append, hdn_pre]; rfl
                      time_ok := fun e he => by
                          rcases List.mem_append.mp he with h1 | h2
                          · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                          · exact hnow1_val ▸ htm_pre e h2
                      inv := inv_p
                      arp_record := priorArp
                      now_eq := by rw [hs_p_now]; exact hnow1_val
                      clean := fun hclean => hnow1_val ▸ hcl_pre (hnow1_val.symm ▸ hclean1 hclean)
                      typed := .inl ⟨f, _, _, hrec_f, hf_typed⟩
                      below_eq := Or.inr ⟨rfl, howes_arp, by rw [hsp_full]; decide, hctrl_arp,
                          by rw [List.flatMap_append, hbel_pre]; rfl,
                          by rw [List.flatMap_append, hup_pre]; rfl⟩ }⟩
                · rw [ite_eq_right hsp_full] at hE
                  have hlt8 : s_p.owed_len.val < 8 := by
                    have hne : s_p.owed_len.val ≠ 8 := fun e => hsp_full (UScalar.eq_of_val_eq e)
                    have := inv_p.owed_len_le; omega
                  obtain ⟨s', received, _, forgot, q', _, arp_post, _, table, _, _⟩ :=
                    LinkLayerArp.arp_spec_kept inv_p b f sub hrec_f hrecog hftag hf_arp hlt8
                  let es_a := received ++ forgot
                  have harp_ok := arp_post.run
                  have hrun_a := arp_post.runs
                  have hbel_a := arp_post.below_out
                  have hab_a := arp_post.above_out
                  have hup_a := arp_post.up_out
                  have hdn_a := arp_post.down_out
                  have htm_a := arp_post.time_ok
                  have inv' := arp_post.inv
                  rw [hs_p_now] at harp_ok
                  rw [harp_ok, Std.bind_ok] at hE
                  have hno_nd_a := hno_nd_of_arp f _ hrec_f hf_arp q_p q' es_a hrun_a hbel_a
                  have hs'_now : s'.now.val = max s.now.val (min now.val (U64.max - 1)) := by
                    rw [← inv'.clock_eq, runs_clock_const hrun_a (by simpa [hs_p_now] using htm_a) (by rw [inv_p.clock_eq, hs_p_now]), hnow1_val]
                  refine ⟨.Done, s', [.tick now1.val] ++ ((es_t ++ es_p) ++ es_a), q',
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
                            · exact hnow1_val ▸ (by simpa [hs_p_now] using htm_a e ha)
                      inv := inv'
                      arp_record := ⟨fun _ _ entry member _ => table entry member,
                        fun requests => arp_post.requests_recorded (priorArp.requests requests)⟩
                      now_eq := hs'_now
                      clean := ?_
                      typed := .inl ⟨f, _, _, hrec_f, hf_typed⟩
                      below_eq := Or.inl ⟨by rw [List.flatMap_append, List.flatMap_append, hbel_pre, hbel_a]; rfl,
                          by rw [List.flatMap_append, List.flatMap_append, hup_pre, hup_a]; rfl⟩ }⟩
                  intro hclean
                  have hcl2 := hcl_pre (hnow1_val.symm ▸ hclean1 hclean)
                  obtain ⟨hnm', hnod'⟩ := runs_no_nd_preserves_not_overdue hrun_a hab_a hup_a hdn_a
                    (by simpa [hs_p_now] using htm_a) hno_nd_a hcl2.1 hcl2.2.1 (owedNsMatched_of_stateInv inv_p)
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
                    arp_record := ⟨fun _ _ entry member _ => table2 entry member, requests2⟩
                    now_eq := hs'_now
                    clean := ?_
                    typed := .inl ⟨f, _, _, hrec_f, hf_typed⟩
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
                  arp_record := ArriveArpRecord.of_rows inv inv1 rfl (.refl _) (fun _ member => member)
                  now_eq := hnow1_val
                  clean := hclean1
                  below_eq := Or.inl ⟨rfl, rfl⟩ }⟩

end LinkLayerNdBridge
