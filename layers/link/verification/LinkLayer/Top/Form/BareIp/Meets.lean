import LinkLayer.Effect.Discovery.Resolving
import LinkLayer.Top.Form.LogsOwn
import LinkLayer.Top.Form.BareIp.Rel
import TcpProtoSpec.Decide
import LinkLayer.Top.Form.FirstSolicit

/-! # The bare IP link meets the link's form

`bareIpLog_meets_rfc`: `MeetsRfc` for `BareIpLogRel ahead c₀` over `linkConfigRfc c₀`, clause by clause. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerProgress LinkLayerBareIp LinkDriven

open LinkReceiveLimit (AtLimit Unlimited)

set_option autoImplicit false

namespace LinkLayerForm

variable {ahead : Prop}

private theorem bareConfig_refused_up {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l es : List LinkConfigEv} {h : LinkCrossed} {cs : LinkConfigState}
    (now : U64) (body : BareIpConfigRelBody (ahead := ahead) c₀ s (l ++ es) h cs)
    (why : fictionet_interface_packets.Taken) :
    ∃ s'' es', linkTakes.refused s now why = ok s'' ∧
      BareIpLogRel ahead c₀ s'' (l ++ es ++ es') (h ++ [.above (.refusal why)]) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
        ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
      ∀ e ∈ es', ¬ e.IsSetting := by
  have hst : _root_.Link.Calls.Step (effectiveConfig c₀ cs) cs.state (.station .taken) cs.state :=
    LinkStep.station_iff.mpr ⟨cs.state.arp, cs.state.nd.missedDeadline,
      { station := rfl, missed := rfl, next := by cases cs.state; rfl,
        ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inl rfl }⟩
  have body' := body.extend_normal (LinkLayerProgress.runs_single_step hst) body.inv body.used_le
    (xs := [.above (.refusal why)])
    (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
    (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
  exact ⟨s, [.normal (.station .taken)], rfl, ⟨cs, body'⟩,
    fun e he => by simp at he; subst he; simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
    bareConfig_onTime body'.runs body'.inv _ _, by simp⟩

abbrev BareConfigArriveGoal (ahead : Prop) (c₀ : _root_.Link.Calls.Config)
    (s : ArrayLink) (l : List LinkConfigEv) (h : LinkCrossed) (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8)) : Prop :=
  ∃ a s', linkTakes.arrive s now below = ok (a, s') ∧
    Machines.Calls.Hands (fun _ _ => True) below a ∧
    ((∃ es, (a ≠ .Held → BareIpLogRel ahead c₀ s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a)) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (a = .Held → Machines.Calls.HeldThen linkTakes (linkConfigRfc c₀)
        (fun _ _ => True) (BareIpLogRel ahead c₀) s' (l ++ es) (h ++ [.below below]) now) ∧
      (∀ x, a = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
        BareIpLogRel ahead c₀ s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
          ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
        ∀ e ∈ es', ¬ e.IsSetting) ∧
      ∀ e ∈ es, ¬ e.IsSetting) ∨
     (a = .Done ∧ Machines.Calls.OwesPrepare linkTakes s now ∧
      (linkConfigRfc c₀).controlOnly l (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
      ∃ es, BareIpLogRel ahead c₀ s' (l ++ es) (h ++ [.offered below]) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      ∀ e ∈ es, ¬ e.IsSetting))

theorem bareIpConfig_arrive {c₀ : _root_.Link.Calls.Config} {s l h} (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8)) (hrel : BareIpLogRel ahead c₀ s l h)
    (fits : below.bytes.length ≤ s.receive_limit.val) :
    BareConfigArriveGoal ahead c₀ s l h now below := by
  obtain ⟨cs, body⟩ := hrel
  have inv := body.inv
  have harr_eq : linkTakes.arrive s now below =
      (do let a ← arrive_ip below.bytes (decide (s.device_mtu < nd.MIN_LINK_MTU)); ok (a, s)) := by
    change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem s now below = _
    have hm := inv.medium
    have hlim : ¬ Slice.len below.bytes > s.receive_limit := Nat.not_lt.mpr fits
    have hs_ip : { s with medium := .Ip } = s := by cases s; simp only at hm; subst hm; rfl
    rw [LinkEffect.arrive_ip_eq Mem s now (callNow now) below (LinkLayerState.call_time_eq now) hm hlim, hs_ip]
  let raw := below.bytes.val.map _root_.Link.ofWire
  have mkDone : ∀ (hstep : _root_.Link.Calls.Step (effectiveConfig c₀ cs) cs.state (.bareIpIn raw none) cs.state)
      (hrun_eq : linkTakes.arrive s now below = ok (.Done, s)),
      BareConfigArriveGoal ahead c₀ s l h now below := by
    intro hstep hrun_eq
    have body' := body.extend_normal (LinkLayerProgress.runs_single_step hstep) inv body.used_le
      (xs := [.below below])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
      (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    exact ⟨.Done, s, hrun_eq, trivial, Or.inl ⟨[.normal (.bareIpIn raw none)], fun _ => ⟨_, body'⟩,
      fun e he => by simp at he; subst he; simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
      bareConfig_onTime body'.runs body'.inv _ _, (fun hc => by cases hc), (fun _ hc => by cases hc), by simp⟩⟩
  unfold arrive_ip at harr_eq
  cases hbytes : below.bytes.val with
  | nil =>
    have hemp : core.slice.Slice.is_empty below.bytes = ok true := by simp [core.slice.Slice.is_empty, Slice.length, hbytes]
    rw [hemp, Std.bind_ok, ite_eq_left rfl, Std.bind_ok] at harr_eq
    exact mkDone ⟨inv.bareIp_true, rfl, by simp [raw, hbytes]⟩ harr_eq
  | cons b0 rest =>
    have hne : core.slice.Slice.is_empty below.bytes = ok false := by simp [core.slice.Slice.is_empty, Slice.length, hbytes]
    have hidx0 : Slice.index_usize below.bytes 0#usize = ok b0 := by simp [Slice.index_usize, Slice.getElem?_Usize_eq, hbytes]
    obtain ⟨v, hshr, hvv⟩ := LinkStationSend.ok_of_spec (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
    have hv_val : v.val = b0.val / 16 := by simpa [Nat.shiftRight_eq_div_pow] using hvv.1
    rw [hne, Std.bind_ok, ite_eq_right (show ¬ (false = true) by decide), hidx0, Std.bind_ok, hshr, Std.bind_ok] at harr_eq
    have hb0_of : (_root_.Link.ofWire b0).toNat = b0.val := by simp [_root_.Link.ofWire]
    by_cases hv4 : b0.val / 16 = 4
    · split at harr_eq
      · simp only [input_of, IPV4, Std.bind_ok, ↓reduceIte] at harr_eq
        have hst : _root_.Link.Calls.Step (effectiveConfig c₀ cs) cs.state (.bareIpIn raw (some (.ipv4 raw .unicast))) cs.state :=
          ⟨inv.bareIp_true, rfl, by simp [raw, hbytes, hb0_of, hv4]⟩
        have body' := body.extend_normal (LinkLayerProgress.runs_single_step hst) inv body.used_le
          (xs := .below below :: Machines.Calls.answer (.Up (.Packet (.Ipv4 below.bytes .Unicast))))
          (by simp [Machines.Calls.answer, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
          (by simp [Machines.Calls.answer, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.answer, Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
          (by simp [Machines.Calls.answer, Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        exact ⟨.Up (.Packet (.Ipv4 below.bytes .Unicast)), s, harr_eq, trivial,
          Or.inl ⟨[.normal (.bareIpIn raw (some (.ipv4 raw .unicast)))], fun _ => ⟨_, body'⟩,
            fun e he => by simp at he; subst he; simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
            bareConfig_onTime body'.runs body'.inv _ _, (fun hc => by cases hc),
            (fun _ hx why _ => by cases hx; exact bareConfig_refused_up now body' why), by simp⟩⟩
      · change 6 = b0.val / 16 at hv_val; omega
      · rename_i hne4 _; exact absurd (UScalar.eq_of_val_eq (by rw [hv_val, hv4]; rfl)) hne4
    · by_cases hv6 : b0.val / 16 = 6
      · split at harr_eq
        · change 4 = b0.val / 16 at hv_val; omega
        · by_cases hdis : s.device_mtu.val < 1280
          · have hdis_b : decide (s.device_mtu < nd.MIN_LINK_MTU) = true :=
              decide_eq_true (by change s.device_mtu.val < nd.MIN_LINK_MTU.val; simp [nd.MIN_LINK_MTU]; exact hdis)
            rw [hdis_b] at harr_eq; simp only [↓reduceIte, Std.bind_ok] at harr_eq
            have hqdis : cs.state.nd.ipv6Disabled = true := by rw [inv.nd_ipv6_disabled]; exact decide_eq_true hdis
            exact mkDone ⟨inv.bareIp_true, rfl, by simp [raw, hbytes, hb0_of, hv6, hqdis]⟩ harr_eq
          · have hdis_b : decide (s.device_mtu < nd.MIN_LINK_MTU) = false :=
              decide_eq_false (fun hlt => hdis (by have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [nd.MIN_LINK_MTU] at this; exact this))
            rw [hdis_b] at harr_eq
            simp only [Bool.false_eq_true, ↓reduceIte, input_of, IPV4, IPV6, Std.bind_ok,
              show ¬ (0x86dd#u16 = 0x0800#u16) by decide, not_true_eq_false, decide_false] at harr_eq
            have hqdis : cs.state.nd.ipv6Disabled = false := by rw [inv.nd_ipv6_disabled]; exact decide_eq_false hdis
            have hst : _root_.Link.Calls.Step (effectiveConfig c₀ cs) cs.state (.bareIpIn raw (some (.ipv6 raw false))) cs.state :=
              ⟨inv.bareIp_true, rfl, by simp [raw, hbytes, hb0_of, hv6, hqdis]⟩
            have body' := body.extend_normal (LinkLayerProgress.runs_single_step hst) inv body.used_le
              (xs := .below below :: Machines.Calls.answer (.Up (.Packet (.Ipv6 below.bytes false))))
              (by simp [Machines.Calls.answer, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
              (by simp [Machines.Calls.answer, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.answer, Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
              (by simp [Machines.Calls.answer, Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
            exact ⟨.Up (.Packet (.Ipv6 below.bytes false)), s, harr_eq, trivial,
              Or.inl ⟨[.normal (.bareIpIn raw (some (.ipv6 raw false)))], fun _ => ⟨_, body'⟩,
                fun e he => by simp at he; subst he; simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
                bareConfig_onTime body'.runs body'.inv _ _, (fun hc => by cases hc),
                (fun _ hx why _ => by cases hx; exact bareConfig_refused_up now body' why), by simp⟩⟩
        · rename_i _ hne6; exact absurd (UScalar.eq_of_val_eq (by rw [hv_val, hv6]; rfl)) hne6
      · split at harr_eq
        · exact absurd (by change 4 = b0.val / 16 at hv_val; omega) hv4
        · exact absurd (by change 6 = b0.val / 16 at hv_val; omega) hv6
        · rw [Std.bind_ok] at harr_eq
          exact mkDone ⟨inv.bareIp_true, rfl, by simp [raw, hbytes, hb0_of, hv4, hv6]⟩ harr_eq

theorem bareIpConfig_pull {c₀ : _root_.Link.Calls.Config} {s l h} (now : U64)
    (hrel : BareIpLogRel ahead c₀ s l h) :
    ∃ p s' es, linkTakes.pull s now = ok (p, s') ∧
      BareIpLogRel ahead c₀ s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ x, p = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
        BareIpLogRel ahead c₀ s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
          ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
        ∀ e ∈ es', ¬ e.IsSetting) ∧
      ∀ e ∈ es, ¬ e.IsSetting := by
  obtain ⟨cs, body⟩ := hrel
  have inv := body.inv
  change ∃ p s' es, Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = ok (p, s') ∧ _
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
  by_cases hfast : (s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hfast)]
    exact ⟨.Nothing, s, [], rfl, ⟨cs, by simpa [Machines.Calls.pulled] using body⟩,
      (fun _ hc => by cases hc), bareConfig_onTime (es := []) (by simpa using body.runs) inv _ _,
      (fun _ hc => by cases hc), by simp⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hfast)]
    unfold Link.pull_owed
    obtain ⟨hadv, -, hstep_t, inv1⟩ := bare_log_tick inv now
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    let time : Nat := max cs.state.arp.clock (min now.val (U64.max - 1))
    let q1 : _root_.Link.Calls.State := cs.state.at time
    change BareIpInv (ahead := ahead) (effectiveConfig c₀ cs) s1 q1 at inv1
    have htm : (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s1 := by
      split_ifs; exact bare_timers_noop inv1; rfl
    have arp : (if s1.now ≥ s1.arp_due then Link.fail_due_arp Mem s1 s1.now else ok s1) = ok s1 := by
      split_ifs
      · exact fail_due_arp_idle s1 s1.now (fun n member => (inv1.nb_idle n member).1)
      · rfl
    rw [hadv, Std.bind_ok, htm, Std.bind_ok, arp, Std.bind_ok]
    have hclk_eq := body.log_clock_eq_max now
    by_cases h0 : s1.owed_up_len = 0#usize
    · rw [ite_eq_left h0]
      have body1 := body.extend_normal (LinkLayerProgress.runs_single_step hstep_t) inv1 body.used_le (xs := [])
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      exact ⟨.Nothing, s1, [.normal (.tick time)], rfl, ⟨_, body1⟩,
        fun e he => by rw [hclk_eq]; simp at he; subst he; simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, time],
        bareConfig_onTime body1.runs body1.inv _ _, (fun _ hc => by cases hc), by simp⟩
    · rw [ite_eq_right h0]
      have hpos : 0 < s1.owed_up_len.val := by have : s1.owed_up_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e); omega
      obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s1.owed_up.to_slice s1.owed_up_start
          (by simpa [Slice.length, Array.val_to_slice, s1.owed_up.property] using inv1.owed_up_start_lt))
      obtain ⟨st1, hst1, hst1v⟩ := LinkLayerState.after_spec s1.owed_up_start 32#usize inv1.owed_up_start_lt (by scalar_tac)
      have hst1_mod : st1.val = (s1.owed_up_start.val + 1) % 32 := hst1v
      obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := s1.owed_up_len) (y := 1#usize) (by scalar_tac))
      have hlen1_val : len1.val + 1 = s1.owed_up_len.val := by have : (1#usize).val = 1 := rfl; omega
      have hring_cons : ringElems s1.owed_up.val s1.owed_up_start.val s1.owed_up_len.val 32 =
          item :: ringElems s1.owed_up.val st1.val len1.val 32 := by
        have hitem_getD : s1.owed_up.val.getD (s1.owed_up_start.val % 32) default = item := by
          rw [Nat.mod_eq_of_lt inv1.owed_up_start_lt, LinkStationSend.getD_eq _ _ _ (by rw [s1.owed_up.property]; exact inv1.owed_up_start_lt)]
          simp only [Array.val_to_slice] at hitemv; exact hitemv.symm
        unfold ringElems
        rw [show s1.owed_up_len.val = len1.val + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, hitem_getD, List.cons.injEq, true_and]
        apply List.map_congr_left; intro j _; simp only [Function.comp_def, hst1_mod]; congr 1; omega
      let s2 : ArrayLink := { s1 with owed_up_start := st1, owed_up_len := len1 }
      let q2 : _root_.Link.Calls.State :=
        { q1 with nd := { q1.nd with owedUp := (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 32).map readOwedUp } }
      have hstep_up : _root_.Link.Calls.Step (effectiveConfig c₀ cs) q1 (.up (readOwedUp item) none) q2 :=
        ⟨[], (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 32).map readOwedUp,
          by rw [inv1.owed_up_eq, hring_cons]; rfl, by simp [inv1.bareIp_true, q2]⟩
      have inv2 : BareIpInv (ahead := ahead) (effectiveConfig c₀ cs) s2 q2 :=
        (LinkBareIpFrame.inv_frame inv1 [.owedUpStart, .owedUpLen] [.ndOwedUp]
          (by frame_same [hst1_mod]) (by frame_same)
          (by
            bare_frame_rest
            case owedUpStartLt => change st1.val < 32; rw [hst1_mod]; exact Nat.mod_lt _ (by decide)
            case owedUpLenLe => change len1.val ≤ s1.upward_notices.val; have := inv1.owed_up_len_le; omega))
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
        | Unreachable hop => simp [toIp, queuedNotice, readOwedUp, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkAddressOf, LinkLayerNdWire.to_be_bytes16_eq]
        | Unreachable4 hop => simp [toIp, queuedNotice, readOwedUp, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkAddressOf, LinkLayerArp.to_be_bytes4_eq]
      have hrun_es := LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hstep_up)
      have body2 := body.extend_normal hrun_es inv2 body.used_le (xs := Machines.Calls.pulled (.Up toIp))
        (by simp [Machines.Calls.pulled, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.pulled, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.pulled, Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hread_eq])
        (by simp [Machines.Calls.pulled, Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      refine ⟨.Up toIp, s2, [.normal (.tick time), .normal (.up (readOwedUp item) none)], hexec, ⟨_, body2⟩,
        fun e he => by
          rw [hclk_eq]; simp at he; rcases he with rfl | rfl
          · simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, time]
          · simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
        bareConfig_onTime body2.runs body2.inv _ _, fun x hx why _ => ?_, by simp⟩
      cases hx
      obtain ⟨s'', es', refused, rel, at_time, on_time, normal⟩ := bareConfig_refused_up now body2 why
      exact ⟨s'', es', refused, by
        simpa only [Machines.Calls.pulled, List.append_assoc, List.cons_append, List.nil_append,
          List.map_cons, List.map_nil] using rel, at_time, on_time, normal⟩

theorem bareIpConfig_header {c₀ : _root_.Link.Calls.Config} {s l h}
    (rq : fictionet_interface_packets.Frame U32) (hrel : BareIpLogRel ahead c₀ s l h) :
    ∃ o prepared, linkLayer.header s rq = ok (o, prepared) ∧ BareIpLogRel ahead c₀ prepared l h ∧
      linkLayer.header prepared rq = ok (o, prepared) ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧ hd.least.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          _root_.Link.Calls.linkSized rq (out.length - hd.len.val) →
          ∃ s' out' es, linkLayer.wrap prepared now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            (Machines.Calls.pad hd.least.val out'.val).length ≤ max 60 (14 + c₀.station.deviceMtu) ∧
            BareIpLogRel ahead c₀ s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) l es
              ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
            ∀ e ∈ es, ¬ e.IsSetting) ∧
        ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool), ∃ g,
            Machines.Calls.headerRefusal linkLayer prepared hd.len selected f = ok g ∧ ∀ now : U64, ∃ es,
          BareIpLogRel ahead c₀ prepared (l ++ es) (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) l es
            ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
          ∀ e ∈ es, ¬ e.IsSetting) ∧
      (o = .Later → ∀ (now : U64) s', linkLayer.want prepared now rq = ok s' →
        ((∃ s₀, linkLayer.prepare s₀ now = ok (none, s)) ∨ ∃ waiting, linkLayer.header s' rq = ok (.Later, waiting)) →
        Machines.Calls.Busy linkTakes s' now ∧ ∀ s'', linkLayer.prepare s' now = ok (none, s'') →
          ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
      (∀ f, o = .Never f → ∀ now : U64, ∃ es,
        BareIpLogRel ahead c₀ prepared (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        ∀ e ∈ es, ¬ e.IsSetting) := by
  obtain ⟨cs, body⟩ := hrel
  have inv := body.inv
  by_cases hdis : LinkEffect.v6DisabledHop s rq.next_hop
  · have hhdr := (LinkEffect.header_effect Mem s rq _).mpr (.disabledV6 hdis)
    have hact := LinkLayerArp.header_bare_state s rq inv.medium _ ((LinkEffect.header_effect Mem s rq _).mp hhdr)
    refine ⟨.Never .LocalNetwork, s, hact, ⟨cs, body⟩, hact, (fun _ hc => by cases hc), (fun hc => by cases hc), ?_⟩
    intro f hf now; cases hf
    obtain ⟨⟨a, hnh⟩, hlt⟩ := hdis
    have hlt_nat : s.device_mtu.val < 1280 := by have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [nd.MIN_LINK_MTU] at this; omega
    have hqdis : cs.state.nd.ipv6Disabled = true := by rw [inv.nd_ipv6_disabled]; exact decide_eq_true hlt_nat
    have href : _root_.Link.Calls.SendRefusable (effectiveConfig c₀ cs) cs.state (_root_.Link.Calls.linkAddressOf rq.next_hop) rq.bytes.val .localNetwork :=
      Or.inr (Or.inr (Or.inl ⟨rfl, by simp [_root_.Link.Calls.linkAddressOf, hnh, a.property], hqdis⟩))
    let ev := _root_.Link.Calls.Ev.sendRefused (_root_.Link.Calls.linkAddressOf rq.next_hop) rq.bytes.val .localNetwork
    have body' := body.extend_normal (LinkLayerProgress.runs_single_step (show _root_.Link.Calls.Step _ cs.state ev cs.state from ⟨href, rfl⟩))
      inv body.used_le (xs := [.above (.request rq), .up (.never .LocalNetwork)])
      (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkSendRefusalOf])
      (by simp [Machines.Calls.downs, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    exact ⟨[.normal ev], ⟨_, body'⟩,
      fun e he => by simp at he; subst he; simp [linkConfigRfc, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
      bareConfig_onTime body'.runs body'.inv _ _, by simp [ev]⟩
  · have mtu : LinkEffect.sendMtu s rq.next_hop = s.device_mtu := by cases hnh : rq.next_hop <;> simp [LinkEffect.sendMtu, inv.s_mtu]
    by_cases hbig : rq.bytes > s.device_mtu
    · have hhdr := (LinkEffect.header_effect Mem s rq _).mpr (.tooLarge hdis (by rw [mtu]; exact hbig))
      have hact := LinkLayerArp.header_bare_state s rq inv.medium _ ((LinkEffect.header_effect Mem s rq _).mp hhdr)
      refine ⟨.Never (.TooLarge (LinkEffect.sendMtu s rq.next_hop)), s, hact, ⟨cs, body⟩, hact,
        (fun _ hc => by cases hc), (fun hc => by cases hc), ?_⟩
      intro f hf now; cases hf
      have href : _root_.Link.Calls.SendRefusable (effectiveConfig c₀ cs) cs.state (_root_.Link.Calls.linkAddressOf rq.next_hop) rq.bytes.val .tooLarge := by
        left; refine ⟨rfl, ?_⟩
        cases hnh : rq.next_hop with
        | V4 b => left; exact ⟨by simp [_root_.Link.Calls.linkAddressOf, b.property], by rw [inv.device_mtu_eq.1]; exact hbig⟩
        | V6 b => right; exact ⟨by simp [_root_.Link.Calls.linkAddressOf, b.property], by rw [inv.vars_mtu]; exact hbig⟩
      let ev := _root_.Link.Calls.Ev.sendRefused (_root_.Link.Calls.linkAddressOf rq.next_hop) rq.bytes.val .tooLarge
      have body' := body.extend_normal (LinkLayerProgress.runs_single_step (show _root_.Link.Calls.Step _ cs.state ev cs.state from ⟨href, rfl⟩))
        inv body.used_le (xs := [.above (.request rq), .up (.never (.TooLarge (LinkEffect.sendMtu s rq.next_hop)))])
        (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkSendRefusalOf])
        (by simp [Machines.Calls.downs, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      exact ⟨[.normal ev], ⟨_, body'⟩,
        fun e he => by simp at he; subst he; simp [linkConfigRfc, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
        bareConfig_onTime body'.runs body'.inv _ _, by simp [ev]⟩
    · have hhdr := (LinkEffect.header_effect Mem s rq _).mpr (.bare hdis (by rw [mtu]; exact hbig) inv.medium)
      have hact := LinkLayerArp.header_bare_state s rq inv.medium _ ((LinkEffect.header_effect Mem s rq _).mp hhdr)
      have hle_mtu : rq.bytes.val ≤ s.device_mtu.val := by have : ¬ (s.device_mtu.val < rq.bytes.val) := hbig; omega
      refine ⟨.Now { len := 0#usize, requested := (), least := 0#usize }, s, hact, ⟨cs, body⟩, hact,
        ?_, (fun hc => by cases hc), (fun _ hc => by cases hc)⟩
      intro hd hhd; cases hhd
      refine ⟨by simp, by simp, ?_, ?_⟩
      · intro now out _ hsz
        have hlen_out : out.val.length = rq.bytes.val := by simpa [_root_.Link.Calls.linkSized, Slice.length] using hsz
        have hwrap : linkLayer.wrap s now rq out = ok (s, out) := by
          change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = _
          unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
          have hm := inv.medium
          have hs_ip : { s with medium := .Ip } = s := by cases s; simp only at hm; subst hm; rfl
          simp [hm, hs_ip]
        let f : _root_.StackBoundary.Frame :=
          ⟨_root_.Link.Calls.linkAddressOf rq.next_hop, out.val.map _root_.Link.ofWire, rq.tos.val⟩
        have hst : _root_.Link.Calls.Step (effectiveConfig c₀ cs) cs.state (.bareIpOut f) cs.state := by
          refine ⟨inv.bareIp_true, rfl, ?_⟩
          cases hnh : rq.next_hop with
          | V4 b => left; exact ⟨by simp [f, _root_.Link.Calls.linkAddressOf, hnh, b.property], by rw [inv.device_mtu_eq.1]; simp [f, hlen_out]; omega⟩
          | V6 b =>
            have hnot_lt : ¬ (s.device_mtu.val < 1280) := fun hlt =>
              hdis ⟨⟨b, hnh⟩, by change s.device_mtu.val < nd.MIN_LINK_MTU.val; simp [nd.MIN_LINK_MTU]; exact hlt⟩
            have hqdis : cs.state.nd.ipv6Disabled = false := by rw [inv.nd_ipv6_disabled]; exact decide_eq_false hnot_lt
            right; exact ⟨by simp [f, _root_.Link.Calls.linkAddressOf, hnh, b.property], hqdis, by simp [f, inv.vars_mtu, hlen_out]; omega⟩
        have hpad0 : Machines.Calls.pad 0 out.val = out.val := by simp [Machines.Calls.pad]
        have body' := body.extend_normal (LinkLayerProgress.runs_single_step hst) inv body.used_le
          (xs := [.above (.unit rq (out.val.drop 0)), .down (.unit () (Machines.Calls.pad 0 out.val))])
          (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, f])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, f, hpad0])
        exact ⟨s, out, [.normal (.bareIpOut f)], hwrap, rfl, rfl,
          by have hm := inv.device_mtu_eq.2; simp [effectiveConfig, withBroadcasts, withStation] at hm; simp [Machines.Calls.pad, hlen_out]; omega,
          ⟨_, body'⟩,
          fun e he => by simp at he; subst he; simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          bareConfig_onTime body'.runs body'.inv _ _, by simp⟩
      · intro f selected
        refine ⟨f, by cases selected <;> rfl, fun now => ?_⟩
        let ev := _root_.Link.Calls.Ev.deviceRefusedSend (_root_.Link.Calls.linkAddressOf rq.next_hop) rq.bytes.val (_root_.Link.Calls.linkSendRefusalOf f)
        have body' := body.extend_normal (LinkLayerProgress.runs_single_step (show _root_.Link.Calls.Step _ cs.state ev cs.state from rfl))
          inv body.used_le (xs := [.above (.request rq), .down (.request ()), .unsent f, .up (.never f)])
          (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
          (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
        exact ⟨[.normal ev], ⟨_, body'⟩,
          fun e he => by simp at he; subst he; simp [linkConfigRfc, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          bareConfig_onTime body'.runs body'.inv _ _, by simp [ev]⟩

theorem bareIpConfig_call {c₀ : _root_.Link.Calls.Config} {s l h} (now : U64)
    (call : fictionet_interface_packets.LinkCall) (hrel : BareIpLogRel ahead c₀ s l h) :
    ∃ x s' es, linkApi.call s now call = ok (x, s') ∧
      BareIpLogRel ahead c₀ s' (l ++ es) (h ++ [.above (.call call), .up (.answer x)]) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ e ∈ es, ∃ ev, e = LinkConfigEv.normal ev) ∧
      ∀ e ∈ es, e.IsSetting → e.IsCall call := by
  obtain ⟨cs, body⟩ := hrel
  have inv := body.inv
  obtain ⟨hadv, -, hstep_t, inv1⟩ := bare_log_tick inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  let time : Nat := max cs.state.arp.clock (min now.val (U64.max - 1))
  let q1 : _root_.Link.Calls.State := cs.state.at time
  change BareIpInv (ahead := ahead) (effectiveConfig c₀ cs) s1 q1 at inv1
  have hclk_eq := body.log_clock_eq_max now
  change ∃ x s' es, Link.call Mem s now call = ok (x, s') ∧ _
  unfold Link.call
  rw [hadv, Std.bind_ok]
  cases call with
  | Address4 rq =>
    dsimp only
    obtain ⟨s', q', ha4, hst, inv', hnb', -⟩ := bareIp_address4_spec_unused inv1 rq
    rw [ha4, Std.bind_ok]
    have hrun_es := LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)
    have body' := body.extend_normal hrun_es inv' (by rw [hnb']; exact body.used_le)
      (xs := [.above (.call (.Address4 rq)), .up (.answer .Done)])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by cases rq <;> simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, readAddress4Request, bytes4, _root_.Link.Calls.linkBytes4])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    exact ⟨.Done, s', [.normal (.tick time), .normal (.address4 (readAddress4Request rq))], rfl, ⟨_, body'⟩,
      fun e he => by rw [hclk_eq]; simp at he; rcases he with rfl | rfl <;> simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, time],
      bareConfig_onTime body'.runs body'.inv _ _, by simp, linkConfigKept_logs_call body.kept body'.kept (by simp)⟩
  | Address rq =>
    dsimp only
    obtain ⟨s', own', reps, q', hrq, hst, inv', hnb', -⟩ := bareIp_request_at_self_spec inv1 rq
    rw [hrq, Std.bind_ok]
    have hrun_es := LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)
    have body' := body.extend_normal hrun_es inv' (by rw [hnb']; exact body.used_le)
      (xs := [.above (.call (.Address rq)), .up (.answer .Done)])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by cases rq <;> simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, readAddressRequest, bytes16, _root_.Link.Calls.linkBytes16])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    exact ⟨.Done, s', [.normal (.tick time), .normal (.request time (readAddressRequest rq) own' reps)], rfl, ⟨_, body'⟩,
      fun e he => by rw [hclk_eq]; simp at he; rcases he with rfl | rfl <;> simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, time],
      bareConfig_onTime body'.runs body'.inv _ _, by simp, linkConfigKept_logs_call body.kept body'.kept (by simp)⟩
  | Confirm cf =>
    dsimp only
    have hcf : discovery.Link.confirm6 Mem s1 s1.now cf = ok s1 := by
      obtain ⟨pl, place_post⟩ := LinkLayerNdCore.place_spec s1.nd cf.neighbor
      have hpl8 : pl = 8#usize := by
        apply UScalar.eq_of_val_eq; by_contra hne
        have hlt : pl.val < 8 := by have := place_post.idx_le; have : (8#usize).val = 8 := rfl; omega
        obtain ⟨hnz, nb, hnb_get, hnb_addr⟩ := place_post.found hlt
        rw [← hnb_addr] at hnz; exact hnz (inv1.cache_empty nb (List.mem_of_getElem? hnb_get))
      have hpl := place_post.run; rw [hpl8] at hpl
      have hentry : nd.Nd.entry Mem s1.nd cf.neighbor = ok none := by
        unfold nd.Nd.entry; rw [hpl, Std.bind_ok, bare_cache_ref, Std.bind_ok]
        have hlen8 : s1.nd.cache.to_slice.len = 8#usize :=
          UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s1.nd.cache.property])
        simp [hlen8]
      unfold discovery.Link.confirm6 Link.ipv6_disabled; rw [Std.bind_ok]
      by_cases hdis : s1.device_mtu < nd.MIN_LINK_MTU
      · simp [hdis]
      · simp only [hdis, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hentry, Std.bind_ok, LinkEffect.nud_step_none_confirm, Std.bind_ok]
        change discovery.Link.apply6 Mem s1 s1.now cf.neighbor none nd.NO_ACTIONS discovery.Confirmed.Yes = ok s1
        unfold discovery.Link.apply6
        simp only [LinkEffect.no_actions_eq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hpl,
          LinkLayerNdCore.cache_len_eq, show ¬ (8#usize < 8#usize) by decide]
    rw [hcf, Std.bind_ok]
    have hmiss : _root_.Link.Calls.missedAt (effectiveConfig c₀ cs) q1.nd time false := by
      simp [_root_.Link.Calls.missedAt, inv1.nd_not_missed, bare_not_overdue inv1 time]
    have hq1_at : q1.at time = q1 := LinkLayerNdWire.state_at_self rfl
    let q1' : _root_.Link.Calls.State := { q1 with nd := { q1.nd with
      failedUntil := fun x => if x = ip6Of cf.neighbor then none else q1.nd.failedUntil x } }
    have inv1' : BareIpInv (ahead := ahead) (effectiveConfig c₀ cs) s1 q1' := { inv1 with }
    have hst : _root_.Link.Calls.Step (effectiveConfig c₀ cs) q1 (.confirm time (readConfirm cf)) q1' := by
      refine ⟨Nat.le_refl _, false, hmiss, Or.inl ⟨ip6Of cf.neighbor, LinkLayerState.ip6Of_toList cf.neighbor, ?_⟩⟩
      have hcache := inv1.nd_cache_none (ip6Of cf.neighbor)
      have hnud_none : _root_.Link.Nd.Host.nudStep (q1.nd.cache (ip6Of cf.neighbor))
          (_root_.Link.Nd.Host.Confirm.event (readConfirm cf)) = (none, []) := by rw [hcache]; rfl
      have hact_nil : ∀ (n : _root_.Link.Calls.NdState) (a : _root_.Link.Nd.Ip6), n.act a [] = n := by
        intro n a; unfold _root_.Link.Calls.NdState.act
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil, List.append_nil, _root_.Link.Calls.pushOwedUp_nil]
      simp only [hnud_none, Option.any_none, hact_nil, hq1_at]
      have hset : { q1.nd.setObservedEntry time (ip6Of cf.neighbor) none false with missedDeadline := false } =
          { q1.nd with failedUntil := fun x => if x = ip6Of cf.neighbor then none else q1.nd.failedUntil x } := by
        have hm := inv1.nd_not_missed; have hns := inv1.nd_owedNs_nil
        unfold _root_.Link.Calls.NdState.setObservedEntry _root_.Link.Calls.NdState.setEntry
        simp only [hcache, Option.map_none, ne_eq, not_true_eq_false, decide_false, Bool.or_self,
          Bool.false_eq_true, and_false, ↓reduceIte, hns, List.filter_nil]
        cases hnd : q1.nd; simp only [hnd] at hcache hm hns; subst hm hns
        congr 1; funext x; split_ifs with hx
        · subst hx; exact hcache.symm
        · rfl
      rw [hset]
    have hrun_es := LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)
    have body' := body.extend_normal hrun_es inv1' body.used_le
      (xs := [.above (.call (.Confirm cf)), .up (.answer .Done)])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, readConfirm, bytes16, _root_.Link.Calls.linkBytes16])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    exact ⟨.Done, s1, [.normal (.tick time), .normal (.confirm time (readConfirm cf))], rfl, ⟨_, body'⟩,
      fun e he => by rw [hclk_eq]; simp at he; rcases he with rfl | rfl <;> simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, time],
      bareConfig_onTime body'.runs body'.inv _ _, by simp, linkConfigKept_logs_call body.kept body'.kept (by simp)⟩
  | Report addr =>
    dsimp only; unfold discovery.Link.report
    obtain ⟨pl, own_place_post⟩ := LinkLayerNdCore.own_place_spec s1.nd addr inv1.own_len_le
    rw [own_place_post.run, Std.bind_ok]
    by_cases heq : pl = s1.nd.own_len
    · rw [ite_eq_left heq, Std.bind_ok]
      have hrep_none : q1.reportOf (ip6Of addr).toList = none := by
        unfold _root_.Link.Calls.State.reportOf; rw [inv1.dups_nil, inv1.own_eq, List.any_map]
        split_ifs with h
        · exfalso; rw [List.any_eq_true] at h; obtain ⟨o, ho, hpred⟩ := h
          simp only [Function.comp_def, Bool.and_true, beq_iff_eq] at hpred
          rw [LinkLayerState.ip6Of_toList, LinkLayerState.ip6Of_toList] at hpred
          have ho_addr : o.address = addr := bytes16_inj hpred
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ho
          have hj_lt : j < s1.nd.own_len.val := by rw [List.length_take, s1.nd.own.property] at hj; omega
          have h1 := List.getElem?_eq_getElem hj; rw [List.getElem?_take_of_lt hj_lt, hget] at h1
          exact own_place_post.before j (by rw [heq]; exact hj_lt) (by simp [h1, ho_addr])
        · rfl
      have hst : _root_.Link.Calls.Step (effectiveConfig c₀ cs) q1 (.queryReport (ip6Of addr).toList none) q1 := ⟨hrep_none.symm, rfl⟩
      have hrun_es := LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)
      have body' := body.extend_normal hrun_es inv1 body.used_le
        (xs := [.above (.call (.Report addr)), .up (.answer .Unreported)])
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkBytes16, LinkLayerState.ip6Of_toList, bytes16])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      exact ⟨.Unreported, s1, [.normal (.tick time), .normal (.queryReport (ip6Of addr).toList none)], rfl, ⟨_, body'⟩,
        fun e he => by rw [hclk_eq]; simp at he; rcases he with rfl | rfl <;> simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, time],
        bareConfig_onTime body'.runs body'.inv _ _, by simp, linkConfigKept_logs_call body.kept body'.kept (by simp)⟩
    · rw [ite_eq_right heq]
      have hplt_v : pl.val < s1.nd.own_len.val := by have : pl.val ≠ s1.nd.own_len.val := fun e => heq (UScalar.eq_of_val_eq e); have := own_place_post.le; omega
      obtain ⟨op, hop_get, hop_addr⟩ := own_place_post.found hplt_v
      have hpl4 : pl.val < 4 := by have := inv1.own_len_le; omega
      obtain ⟨o0, ho0, ho0v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s1.nd.own.to_slice pl (by simp [Slice.length, Array.val_to_slice, s1.nd.own.property]; exact hpl4))
      have ho0_eq : o0 = op := by
        have h1 := List.getElem?_eq_getElem (show pl.val < s1.nd.own.val.length by rw [s1.nd.own.property]; exact hpl4)
        rw [hop_get] at h1; simp only [Array.val_to_slice] at ho0v; rw [ho0v]; exact Option.some.inj h1.symm
      subst ho0_eq
      rw [bare_own_ref, Std.bind_ok, ho0, Std.bind_ok, (inv1.own_assigned pl.val hplt_v o0 hop_get).assigned, Std.bind_ok]
      have hrep_some : q1.reportOf (ip6Of addr).toList = some (.assigned (ip6Of addr).toList) := by
        unfold _root_.Link.Calls.State.reportOf; rw [inv1.own_eq, List.any_map]
        rw [ite_eq_left (List.any_eq_true.mpr ⟨o0, List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hplt_v]; exact hop_get), by simp [hop_addr]⟩)]
      have hst : _root_.Link.Calls.Step (effectiveConfig c₀ cs) q1 (.queryReport (ip6Of addr).toList (some (.assigned (ip6Of addr).toList))) q1 := ⟨hrep_some.symm, rfl⟩
      have hrun_es := LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)
      have body' := body.extend_normal hrun_es inv1 body.used_le
        (xs := [.above (.call (.Report addr)), .up (.answer (.Reported (.Assigned addr)))])
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkBytes16, LinkLayerState.ip6Of_toList, bytes16])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkAddressReportOf, _root_.Link.Calls.linkBytes16, LinkLayerState.ip6Of_toList, bytes16])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      exact ⟨.Reported (.Assigned addr), s1, [.normal (.tick time), .normal (.queryReport (ip6Of addr).toList (some (.assigned (ip6Of addr).toList)))], rfl, ⟨_, body'⟩,
        fun e he => by rw [hclk_eq]; simp at he; rcases he with rfl | rfl <;> simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, time],
        bareConfig_onTime body'.runs body'.inv _ _, by simp, linkConfigKept_logs_call body.kept body'.kept (by simp)⟩
  | Parameters =>
    dsimp only; unfold discovery.Link.parameters
    rw [default_router_eq _ (by rw [inv1.router_next_zero]; decide), Std.bind_ok]
    let p : fictionet_interface_packets.LinkParameters := ⟨s1.nd.link_mtu, s1.nd.cur_hop_limit, selectedRouter s1.nd⟩
    have hsel : selectedRouter s1.nd = 0#u128 := selectedRouter_eq_zero inv1.routers_empty
    have hp_eq : _root_.Link.Calls.linkParametersOf p = q1.nd.vars.parameters none := by
      simp [p, _root_.Link.Calls.linkParametersOf, _root_.Link.Nd.Host.Variables.parameters,
        inv1.s_mtu, inv1.s_hop, inv1.vars_mtu, inv1.vars_hop, hsel]
    have hst : _root_.Link.Calls.Step (effectiveConfig c₀ cs) q1 (.queryParameters (q1.nd.vars.parameters none)) q1 :=
      ⟨⟨none, inv1.nd_routers_none, rfl⟩, rfl⟩
    have hrun_es := LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)
    have body' := body.extend_normal hrun_es inv1 body.used_le
      (xs := [.above (.call .Parameters), .up (.answer (.Parameters p))])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, hp_eq])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    exact ⟨.Parameters p, s1, [.normal (.tick time), .normal (.queryParameters (q1.nd.vars.parameters none))],
      by simp only [Std.bind_ok]; rfl, ⟨_, body'⟩,
      fun e he => by rw [hclk_eq]; simp at he; rcases he with rfl | rfl <;> simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, time],
      bareConfig_onTime body'.runs body'.inv _ _, by simp, linkConfigKept_logs_call body.kept body'.kept (by simp)⟩

/-- `MeetsRfc.want` for `BareIpLogRel ahead c₀`: the state as it is, no event. -/
theorem bareIpConfig_want {c₀ : _root_.Link.Calls.Config} {s l h} (now : U64)
    (rq : fictionet_interface_packets.Frame U32) (hrel : BareIpLogRel ahead c₀ s l h) :
    ∃ s' es, linkLayer.want s now rq = ok s' ∧
      BareIpLogRel ahead c₀ s' (l ++ es) h ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      ∀ e ∈ es, ¬ e.IsSetting := by
  obtain ⟨cs, body⟩ := hrel
  have hw : linkLayer.want s now rq = ok s := by
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
    have hm := body.inv.medium
    have hs_ip : { s with medium := .Ip } = s := by cases s; simp only at hm; subst hm; rfl
    simp [hm, hs_ip]
  exact ⟨s, [], hw, ⟨cs, by simpa using body⟩,
    (fun _ hc => by cases hc), bareConfig_onTime (es := []) (by simpa using body.runs) body.inv _ _, by simp⟩

/-- `MeetsRfc.prepare` for `BareIpLogRel ahead c₀`: a bare IP link owes no output; the call logs its tick. -/
theorem bareIpConfig_prepare {c₀ : _root_.Link.Calls.Config} {s l h} (now : U64)
    (hrel : BareIpLogRel ahead c₀ s l h) :
    ∃ o s' es, linkLayer.prepare s now = ok (o, s') ∧
      BareIpLogRel ahead c₀ s' (l ++ es) h ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', linkLayer.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            BareIpLogRel ahead c₀ s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
              ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
            ∀ e ∈ es', ¬ e.IsSetting) ∧
        (∀ f : fictionet_interface_datagrams.SendRefusal,
          ∃ s'' es', linkLayer.unsent s' now f = ok s'' ∧
            BareIpLogRel ahead c₀ s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
              ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
            ∀ e ∈ es', ¬ e.IsSetting) ∧
        (∃ s'' es', linkLayer.deferred s' now = ok s'' ∧
          Machines.Calls.DeferredThen (linkConfigRfc c₀) _root_.Link.Calls.linkReading
            (BareIpLogRel ahead c₀) s'' (l ++ es) es' h hd.requested now ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
            ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
          ∀ e ∈ es', ¬ e.IsSetting)) ∧
      (o = none →
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now + 1) ((linkConfigRfc c₀).clock l now) ∧
        ((∃ s'', linkTakes.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, linkLayer.wake s' = ok w → (linkConfigRfc c₀).clock l now < w.val →
            ¬ (linkConfigRfc c₀).Due (l ++ es) ((linkConfigRfc c₀).clock l now)) ∧
          ∀ w : U64, linkLayer.wake s' = ok w → w.val = U64.max →
            (linkConfigRfc c₀).Recoverable (l ++ es) ((linkConfigRfc c₀).latest (l ++ es)) →
            (linkConfigRfc c₀).Finished (l ++ es))) ∧
      ∀ e ∈ es, ¬ e.IsSetting := by
  obtain ⟨cs, body⟩ := hrel
  obtain ⟨hadv, -, hstep_t, inv1⟩ := bare_log_tick body.inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  let time : Nat := max cs.state.arp.clock (min now.val (U64.max - 1))
  let q1 : _root_.Link.Calls.State := cs.state.at time
  change BareIpInv (ahead := ahead) (effectiveConfig c₀ cs) s1 q1 at inv1
  have hclk_eq := body.log_clock_eq_max now
  have body1 := body.extend_normal (LinkLayerProgress.runs_single_step hstep_t) inv1 body.used_le (xs := [])
    (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
  refine ⟨none, s1, [.normal (.tick time)], bare_prepare_none body.inv now,
    ⟨_, by rw [List.append_nil] at body1; exact body1⟩,
    fun e he => by rw [hclk_eq]; simp at he; subst he; simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, time],
    (fun _ hc => by cases hc), (fun _ => ⟨bareConfig_onTime body1.runs body1.inv _ _, fun _ =>
      ⟨fun _ _ _ => linkConfig_not_due body1.runs (fun ⟨_, ⟨_, on, _⟩, _⟩ => by
        rw [inv1.nd_enabled_none] at on
        cases on), ?_⟩⟩),
    by simp⟩
  intro w hw hw_max _
  rw [bare_wake_eq inv1, ok.injEq] at hw
  have hup0 : s1.owed_up_len = 0#usize := by
    by_contra hne
    have hpos : s1.owed_up_len > 0#usize := by have : s1.owed_up_len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq e); scalar_tac
    rw [ite_eq_left hpos] at hw; subst hw; have := u64_max_nat; simp at hw_max; omega
  exact ⟨{ cs with state := q1 }, body1.runs, (bare_done_iff inv1).mpr (by rw [inv1.owed_up_eq, hup0]; simp [ringElems])⟩

/-- What each call of a bare IP link gives and logs. -/
theorem bareIpLog_logsOwn (c₀ : _root_.Link.Calls.Config) :
    LogsOwn c₀ _root_.Link.Calls.linkReading (BareIpLogRel ahead c₀) where
  kept := fun ⟨_, body⟩ => body.kept
  arrive := fun now b rel fits => by
    obtain ⟨a, s', ran, hands, ⟨es, after, at_, on, -, rest⟩ | ⟨done, owes, left⟩⟩ := bareIpConfig_arrive now b rel fits
    · exact ⟨a, s', ran, hands, .inl ⟨es, after, at_, on, rest⟩⟩
    · exact ⟨a, s', ran, hands, .inr ⟨done, .inl owes, left⟩⟩
  call := bareIpConfig_call
  pull := bareIpConfig_pull
  header := bareIpConfig_header
  want := bareIpConfig_want
  prepare := bareIpConfig_prepare
  unblocked := fun {s l h} hrel => by
    obtain ⟨cs, body⟩ := hrel
    refine ⟨s, (LinkEffect.unblocked_eq Mem s).trans ?_, ⟨cs, body⟩⟩
    have hd := body.inv.deferred_never
    cases s; simp only at hd; subst hd; rfl
  wake := fun {s l h} ⟨cs, body⟩ => by
    refine ⟨if s.owed_up_len > 0#usize then 0#u64 else core.num.U64.MAX, bare_wake_eq body.inv, ?_⟩
    intro _ t hnot
    exact absurd ((bareConfig_finishes body.inv t).recoverable body.runs) hnot
  progress := by
    refine ⟨fun s => s.owed_up_len.val, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s l h now s' ⟨_, body⟩ hpull
      exact False.elim (bare_pull_idle body.inv now hpull)
    · intro s l h now s' ⟨_, body⟩ hpull
      have same := (bare_pull_idle body.inv now hpull).2
      change s'.owed_up_len.val ≤ s.owed_up_len.val; rw [same]
    · intro s l h now s' ⟨_, body⟩ hprep
      rw [bare_prepare_none body.inv now, ok.injEq, Prod.mk.injEq] at hprep; rw [← hprep.2]
    · intro s l h now s' s'' w ⟨_, body⟩ hprep hpull hwake hw_ne _
      rw [bare_prepare_none body.inv now, ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨-, rfl⟩ := hprep
      obtain ⟨-, -, -, inv1⟩ := bare_log_tick body.inv now
      rw [bare_wake_eq inv1, ok.injEq] at hwake
      have hpos : s.owed_up_len > 0#usize := by
        by_contra hle; rw [ite_eq_right hle] at hwake; subst hwake; exact hw_ne u64_max_val
      have empty := (bare_pull_idle inv1 now hpull).1
      rw [show s.owed_up_len = 0#usize from empty] at hpos
      exact False.elim ((by decide : ¬ 0#usize > 0#usize) hpos)
    · intro s l h now hd s' _ _ _ ⟨_, body⟩ hprep
      rw [bare_prepare_none body.inv now, ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
    · intro s l h now hd s' _ _ ⟨_, body⟩ hprep
      rw [bare_prepare_none body.inv now, ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1

open Machines.Calls in
/-- Resolution-token read preserves `BareIpLogRel ahead c₀`. -/
theorem BareIpLogRel.resolving_v6 {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpLogRel ahead c₀ s l h) (request : fictionet_interface_packets.Frame U32) :
    ∃ token,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem s request =
        ok (token, s) ∧
      BareIpLogRel ahead c₀ s l (h ++ token.toList.map fun t => Ev.resolving t.val) := by
  obtain ⟨token, run, _⟩ := LinkEffect.resolving_v6_read s request
  refine ⟨token, run, ?_⟩
  cases token with
  | none => simpa using rel
  | some t =>
    obtain ⟨cs, body⟩ := rel
    refine ⟨cs, { body with kept := ?_ }⟩
    have prior := body.kept
    refine ⟨prior.allowed, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow] using prior.below
    · simpa [tookAbove_append, tookAbove] using prior.above
    · simpa using prior.up
    · simpa using prior.down

/-- Bare IP meets the rules, whatever its receive limit. -/
theorem bareIpLog_meets_rfc (c₀ : _root_.Link.Calls.Config) (limit : Usize) :
    Machines.Calls.MeetsRfc linkTakes linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (max 60 (14 + c₀.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (AtLimit limit (BareIpLogRel ahead c₀))
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c₀.station.deviceMtu))
      (arrivalEvidence := some fun frame => frame.bytes.length ≤ limit.val) :=
  (bareIpLog_logsOwn c₀).meets limit

/-- A bare IP link meets the rules, and logs only events of the link's own form after `l₀`. -/
theorem bareIpLog_normal_meets_rfc_for_bundle {c₀ : _root_.Link.Calls.Config}
    (deviceMtu : U32) (hmtu : c₀.deviceMtu = deviceMtu.val) (l₀ : List LinkConfigEv) :
    Machines.Calls.MeetsRfc linkTakes linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) (fun _ _ => True)
      (fun s l h => Unlimited (BareIpLogRel ahead c₀) s l h ∧
        (l₀ <+: l → ∀ e ∈ l.drop l₀.length, ∃ ev, e = LinkConfigEv.normal ev))
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) :=
  (bareIpLog_logsOwn c₀).meets_since deviceMtu (fun rel => rel.outgoing_mtus.2.2.1.symm.trans (rel.outgoing_mtus.2.1.trans hmtu)) l₀

open Machines.Calls in
theorem BareIpConfigRel.resolving_v6 {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) (request : fictionet_interface_packets.Frame U32) :
    ∃ token,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem s request =
        ok (token, s) ∧
      BareIpConfigRel c₀ s l (h ++ token.toList.map fun t => Ev.resolving t.val) :=
  BareIpLogRel.resolving_v6 rel request

theorem bareIpConfig_logsOwn (c₀ : _root_.Link.Calls.Config) :
    LogsOwn c₀ _root_.Link.Calls.linkReading (BareIpConfigRel c₀) :=
  bareIpLog_logsOwn c₀

theorem bareIpConfig_meets_rfc (c₀ : _root_.Link.Calls.Config) (limit : Usize) :
    Machines.Calls.MeetsRfc linkTakes linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (max 60 (14 + c₀.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (AtLimit limit (BareIpConfigRel c₀))
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c₀.station.deviceMtu))
      (arrivalEvidence := some fun frame => frame.bytes.length ≤ limit.val) :=
  bareIpLog_meets_rfc c₀ limit
theorem bareIpConfig_normal_meets_rfc_for_bundle {c₀ : _root_.Link.Calls.Config}
    (deviceMtu : U32) (hmtu : c₀.deviceMtu = deviceMtu.val) (l₀ : List LinkConfigEv) :
    Machines.Calls.MeetsRfc linkTakes linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) (fun _ _ => True)
      (fun s l h => Unlimited (BareIpConfigRel c₀) s l h ∧
        (l₀ <+: l → ∀ e ∈ l.drop l₀.length, ∃ ev, e = LinkConfigEv.normal ev))
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) :=
  bareIpLog_normal_meets_rfc_for_bundle deviceMtu hmtu l₀

#print axioms bareIpConfig_arrive
#print axioms bareIpConfig_pull
#print axioms bareIpConfig_header
#print axioms bareIpConfig_call
#print axioms bareIpConfig_want
#print axioms bareIpConfig_prepare
#print axioms bareIpLog_meets_rfc
#print axioms bareIpLog_normal_meets_rfc_for_bundle

end LinkLayerForm
