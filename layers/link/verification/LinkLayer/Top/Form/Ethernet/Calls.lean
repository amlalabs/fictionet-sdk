import LinkLayer.Lemmas.ResCap.Prepare
import LinkLayer.Top.Form.Agree
import LinkLayer.Effect.Discovery.ArpKeptNd
import LinkLayer.Lemmas.NoHangs.SilentArp
import LinkLayer.Top.Form.EventSetting
import LinkLayer.Top.Form.Ethernet.Recover
import LinkLayer.Top.Nd.Bridge

/-! # `pull`, `want`, `arrive` and `call` on Ethernet with IPv6 -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerForm

theorem linkConfigRel_refused_tail_with_arp_record {c₀ : _root_.Link.Calls.Config}
    {s' : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed} {cs : LinkConfigState}
    (body_r : LinkConfigRelBody c₀ s' l h cs) (now : U64)
    (why : fictionet_interface_packets.Taken) :
    ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
      LinkConfigRel c₀ s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es' ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es'
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ e ∈ es', ¬ e.IsSetting) ∧
      (LinkArpTableHeld c₀ s' l → LinkArpTableHeld c₀ s'' (l ++ es')) ∧
      (LinkArpRequestsRecorded c₀ s' l → LinkArpRequestsRecorded c₀ s'' (l ++ es')) := by
  obtain ⟨href, hst_t, hbt, hat', hut, hdt, htt, -⟩ := refused_spec body_r.inv now why
  have hrun_t : Machines.Rfc.Runs (fun z => z = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) [.station .taken] cs.state :=
    runs_single hst_t
  have hkept'' : Machines.Calls.Kept (linkConfigRfc c₀) linkReading
      (l ++ [.normal (.station .taken)]) (h ++ [.above (.refusal why)]) := by
    simpa using linkConfigKept_extend_normal body_r.runs hrun_t body_r.kept
      (by simp [Machines.Calls.tookBelow, hbt])
      (by simp [Machines.Calls.tookAbove, hat', linkReading])
      (by simp [Machines.Calls.ups, hut])
      (by simp [Machines.Calls.downs, hdt])
  have hon' : Machines.Calls.OnTime (linkConfigRfc c₀) l [.normal (.station .taken)]
      ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) := by
    rw [linkConfig_clock_eq_max body_r.runs body_r.inv now]
    simpa using linkConfig_onTime_of_cleanAt body_r.runs hrun_t body_r.inv body_r.inv
      body_r.quiet (le_max_left _ _) (by rw [body_r.inv.clock_eq]; exact le_max_left _ _) id
  have hat_ok : (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) [.normal (.station .taken)] := by
    simpa using linkConfig_at_of_normal_time_eq (c₀ := c₀) (cs := cs)
      (t := (linkConfigRfc c₀).clock l now) (es := [.station .taken]) (by simp [htt])
  exact ⟨s', [.normal (.station .taken)], href,
    ⟨cs,
      { body_r with
        runs := by simpa using linkConfigRuns_append_normal body_r.runs hrun_t
        kept := hkept''
        typed := body_r.typed.event }⟩,
    hat_ok, hon', by simp,
    fun pairs => ⟨cs, by simpa using linkConfigRuns_append_normal body_r.runs hrun_t, pairs.read body_r.runs⟩,
    fun requests => ⟨cs, by simpa using linkConfigRuns_append_normal body_r.runs hrun_t, requests.read body_r.runs⟩⟩

/-- Pulling an actual notice or finding none keeps the ARP record before the callback. -/
theorem linkConfigRel_pull_with_arp_record {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (hrel : LinkConfigRel c₀ s l h) :
    ∃ p s' es, linkTakes.pull s now = ok (p, s') ∧
      LinkConfigRel c₀ s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ x, p = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
        LinkConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
          ((linkConfigRfc c₀).clock (l ++ es) now)
          ((linkConfigRfc c₀).clock (l ++ es) now) ∧
        (∀ e ∈ es', ¬ e.IsSetting) ∧
        (LinkArpTableHeld c₀ s' (l ++ es) → LinkArpTableHeld c₀ s'' (l ++ es ++ es')) ∧
        (LinkArpRequestsRecorded c₀ s' (l ++ es) → LinkArpRequestsRecorded c₀ s'' (l ++ es ++ es'))) ∧
      (∀ e ∈ es, ¬ e.IsSetting) ∧
      (s.now.val < U64.max → LinkArpTableHeld c₀ s l → LinkArpTableHeld c₀ s' (l ++ es)) ∧
      (LinkArpRequestsRecorded c₀ s l → LinkArpRequestsRecorded c₀ s' (l ++ es)) := by
  obtain ⟨cs, body⟩ := hrel
  by_cases hfast : (s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)
  · refine ⟨.Nothing, s, [], ?_, ⟨cs, by simpa [Machines.Calls.pulled] using body⟩,
      by simp [Machines.Rfc.At], (fun hrec => by simpa using hrec), (fun _ hc => by cases hc), by simp,
      fun _ held => by simpa only [List.append_nil] using held, fun requests => by
        simpa only [List.append_nil] using requests⟩
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    rw [ite_eq_left_of_eq_true _ _ (eq_true hfast)]
  · let deps := LinkLayerNdBridge.topDeps (effectiveConfig c₀ cs)
    obtain ⟨p, s', es, q', post⟩ := pull_owed_spec deps body.inv body.solicit_at now
    have hpull : linkTakes.pull s now = ok (p, s') := by
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      rw [ite_eq_right_of_eq_false _ _ (eq_false hfast)]
      exact post.run
    have hclk_q' : q'.arp.clock = max s.now.val (min now.val (U64.max - 1)) := by
      rw [post.inv.clock_eq, post.now_eq]
    obtain ⟨es_all, _, fpost⟩ :=
      finish_linkConfigRel body post.runs (xs := Machines.Calls.pulled p)
        (by rcases post.cases with rfl | ⟨x, rfl⟩ <;>
          simpa [Machines.Calls.pulled, Machines.Calls.tookBelow] using post.below_nil)
        (by rcases post.cases with rfl | ⟨x, rfl⟩ <;>
          simpa [Machines.Calls.pulled, Machines.Calls.tookAbove] using post.above_nil)
        (by rcases post.cases with rfl | ⟨x, rfl⟩
            · rw [post.up_out]; exact .nil
            · rw [post.up_out]; exact .cons rfl .nil)
        (by rcases post.cases with rfl | ⟨x, rfl⟩ <;> (rw [post.down_nil]; exact .nil))
        post.time_ok post.inv post.solicit_at
        (LinkLayerWakeProgress.pull_preserves_resolution_capacity body.inv body.cap_fresh.1 hpull)
        hclk_q' post.clean
    refine ⟨p, s', es_all.map LinkConfigEv.normal, hpull, fpost.rel, fpost.at_time, fpost.on_time, ?_,
      linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept)
        (linkEvents_map_normal _) (linkUncalled_pulled p), ?_, ?_⟩
    · intro x hp_up why _
      subst hp_up
      obtain ⟨s'', es', href, hrel'', hat'', hon'', normal, pairs, requests⟩ :=
        linkConfigRel_refused_tail_with_arp_record fpost.body now why
      exact ⟨s'', es', href, by simpa [Machines.Calls.pulled, List.append_assoc] using hrel'',
        hat'', hon'', normal, pairs, requests⟩
    · intro early prior
      refine ⟨_, fpost.body.runs, fun entry member => ?_⟩
      have previous := post.arp_table_sublist.subset (fpost.table_sublist.subset member)
      have keep : s'.keep_ms.val = s.keep_ms.val :=
        fpost.inv.station_timeout.symm.trans body.inv.station_timeout
      have fresh := fpost.table_fresh entry member
      rw [fpost.inv.clock_eq, fpost.inv.station_timeout, keep] at fresh
      have within : s'.now.val < U64.max := by
        rw [post.now_eq]
        have below := Nat.min_le_right now.val (U64.max - 1)
        exact Nat.max_lt.mpr ⟨early, by omega⟩
      exact post.arp_pairs entry (body.inv.arp_entry_held_at previous
        (prior.read body.runs entry previous) fresh within)
    · intro prior
      refine ⟨_, fpost.body.runs, fun row member at_ asked => ?_⟩
      rw [fpost.asked_eq]
      exact post.arp_requests (prior.read body.runs) row member at_ asked

/-- `MeetsRfc.pull` (including `refused`, `At`, and `OnTime`) for `LinkConfigRel c₀`. -/
theorem linkConfigRel_pull_spec {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (hrel : LinkConfigRel c₀ s l h) :
    ∃ p s' es, linkTakes.pull s now = ok (p, s') ∧
      LinkConfigRel c₀ s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ x, p = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
        LinkConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
          ((linkConfigRfc c₀).clock (l ++ es) now)
          ((linkConfigRfc c₀).clock (l ++ es) now) ∧
        ∀ e ∈ es', ¬ e.IsSetting) ∧
      ∀ e ∈ es, ¬ e.IsSetting := by
  obtain ⟨p, s', es, run, rel, at_, onTime, refused, normal, _, _⟩ := linkConfigRel_pull_with_arp_record now hrel
  refine ⟨p, s', es, run, rel, at_, onTime, ?_, normal⟩
  intro x up why follows
  obtain ⟨s'', es', ran, after, at', on', plain, _, _⟩ := refused x up why follows
  exact ⟨s'', es', ran, after, at', on', plain⟩

/-- Each native lookup keeps the record supported by its actual returned ARP rows. -/
theorem linkConfigRel_want_with_arp_record {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (rq : fictionet_interface_packets.Frame U32)
    (hrel : LinkConfigRel c₀ s l h) :
    ∃ s' es, linkLayer.want s now rq = ok s' ∧
      LinkConfigRel c₀ s' (l ++ es) h ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ e ∈ es, ¬ e.IsSetting) ∧
      (s.now.val < U64.max →
        LinkArpTableHeld c₀ s l → LinkArpTableHeld c₀ s' (l ++ es)) ∧
      (LinkArpRequestsRecorded c₀ s l → LinkArpRequestsRecorded c₀ s' (l ++ es)) := by
  obtain ⟨cs, body⟩ := hrel
  let c := effectiveConfig c₀ cs
  let deps := LinkLayerNdBridge.topDeps c
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hcap1 : ResolutionCapacity s1 := body.cap_fresh.1.frame rfl rfl (le_refl _)
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  obtain ⟨m_tick, hm_tick⟩ := _root_.Link.Calls.exists_missedAt c cs.state.nd now1.val
  let q1 : _root_.Link.Calls.State :=
    { cs.state.at now1.val with nd := { cs.state.nd with missedDeadline := m_tick } }
  have hstep1 : _root_.Link.Calls.Step c cs.state (.tick now1.val) q1 :=
    ⟨by rw [body.inv.clock_eq]; exact hle, m_tick, hm_tick, rfl⟩
  have hrun1 : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c) [.tick now1.val] q1 :=
    runs_single hstep1
  have inv1 : StateInv c s1 q1 :=
    (body.inv.tick now1 hle).with_missedDeadline m_tick (fun hm => hm_tick.mpr (Or.inl hm))
  have hsol1 : SolicitAtInv s1 := solicitAtInv_tick body.solicit_at now1
  have hclean1 : LinkLayerTop.CleanAt c s cs.state (max s.now.val (min now.val (U64.max - 1))) →
      LinkLayerTop.CleanAt c s1 q1 now1.val := by
    intro hcl
    rw [← hnow1_val] at hcl
    have hcl_t := cleanAt_tick body.inv hle hcl
    have hm_f : m_tick = false := by
      cases hm : m_tick with
      | false => rfl
      | true =>
        exfalso; rcases hm_tick.mp hm with h1 | h2
        · rw [hcl.1] at h1; cases h1
        · exact hcl.2.1 h2
    exact cleanAt_of_nd_eq hcl_t (le_refl _)
      (by change { cs.state.nd with missedDeadline := false } = cs.state.nd; exact nd_with_missed_false hcl.1)
      hm_f rfl rfl
  have hs_m : { s with medium := Medium.Ethernet, now := now1 } = s1 := by
    have hm := body.inv.medium; cases s; simp only [s1] at *; rw [hm]
  cases hhop : rq.next_hop with
  | V4 a =>
    let addr := core.num.U32.from_be_bytes a
    obtain ⟨s2, post⟩ := resolve4_spec inv1 addr
    have hwant : linkLayer.want s now rq = ok s2 := by
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      rw [body.inv.medium]
      simp only [Std.bind_ok, LinkLayerState.advance_spec, hhop, lift]
      change (if false = true then _ else Link.resolve4 Mem { s with medium := Medium.Ethernet, now := now1 } now1 addr) = ok s2
      simp only [Bool.false_eq_true, ↓reduceIte, hs_m]; exact post.run
    have hsol2 : SolicitAtInv s2 := by rw [post.frame]; exact hsol1
    obtain ⟨forgot, record, forgetRun, silent, recordInv, recordFrame, recordedSublist, kept, _, _, _⟩ :=
      post.inv.forget_entries (fun entry => ArpEntryHasRow s1 entry ∧ ¬ ArpEntryHasRow s2 entry)
        (fun _ _ displaced => displaced.2)
    have silentBelow : forgot.flatMap (_root_.Link.Calls.rfc c).below = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (silent e he).below_nil
    have silentAbove : forgot.flatMap (_root_.Link.Calls.rfc c).above = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (silent e he).above_nil
    have silentUp : forgot.flatMap (_root_.Link.Calls.rfc c).up = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (silent e he).up_nil
    have silentDown : forgot.flatMap (_root_.Link.Calls.rfc c).down = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (silent e he).down_nil
    obtain ⟨es_all, _, fpost⟩ :=
      finish_linkConfigRel (now := now) body (LinkLayerState.runs_append hrun1 forgetRun) (xs := [])
        (by rw [List.flatMap_append, silentBelow]; simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by rw [List.flatMap_append, silentAbove]; simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by rw [List.flatMap_append, silentUp]; simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by rw [List.flatMap_append, silentDown]; simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by
          intro event member
          rcases List.mem_append.mp member with tick | dropped
          · obtain rfl := List.mem_singleton.mp tick
            simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]
          · exact .inl (silent event dropped).time_eq)
        recordInv hsol2 (LinkLayerResCap.resolve4_preserves_resolution_capacity hcap1 post.run)
        (by rw [recordFrame]; exact hnow1_val)
        (fun hcl => by rw [recordFrame, ← hnow1_val, post.frame]; exact hclean1 hcl)
    refine ⟨s2, es_all.map LinkConfigEv.normal, hwant, by simpa using fpost.rel, fpost.at_time, fpost.on_time,
      linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp) (by simp), ?_⟩
    constructor
    · intro early held
      have nowLt : now1.val < U64.max := by
        rw [hnow1_val]
        have below := Nat.min_le_right now.val (U64.max - 1)
        exact Nat.max_lt.mpr ⟨early, by omega⟩
      have nowEq : s2.now = now1 := congrArg (·.now) post.frame
      have keepEq : s2.keep_ms = s.keep_ms := congrArg (·.keep_ms) post.frame
      refine ⟨_, fpost.body.runs, fun entry there => ?_⟩
      have surviving := fpost.table_sublist.subset there
      have prior := recordedSublist.subset surviving
      have fresh := fpost.table_fresh entry there
      rw [fpost.inv.clock_eq, nowEq, fpost.inv.station_timeout, keepEq] at fresh
      have before : ArpEntryHasRow s1 entry :=
        body.inv.arp_entry_held_at prior (held.read body.runs entry prior) fresh nowLt
      by_contra missing
      exact kept entry surviving ⟨before, missing⟩
    · intro prior
      refine ⟨_, fpost.body.runs, fun row member at_ asked => ?_⟩
      have before : ArpRequestsRecorded s1 q1 := prior.read body.runs
      have same : record.arp.asked = q1.arp.asked := by rw [recordFrame]
      rw [fpost.asked_eq, same]
      exact post.requests_recorded before row member at_ asked
  | V6 a =>
    let addr := core.num.U128.from_be_bytes a
    obtain ⟨s2, es2, q2, post⟩ := deps.resolve6_spec inv1 addr
    have hsol2 : SolicitAtInv s2 := (resolve6_now_solicit post.run).2 hsol1
    have hwant : linkLayer.want s now rq = ok s2 := by
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      rw [body.inv.medium]
      simp only [Std.bind_ok, LinkLayerState.advance_spec, hhop, lift]
      change (if false = true then _ else discovery.Link.resolve6 Mem { s with medium := Medium.Ethernet, now := now1 } now1 addr) = ok s2
      simp only [Bool.false_eq_true, ↓reduceIte, hs_m]; exact post.run
    let es := [.tick now1.val] ++ es2
    have hrun_es : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c) es q2 :=
      runs_append hrun1 post.runs
    have htime_es : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1))) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · simpa [s1, hnow1_val] using post.time_ok e he'
    have hb2 : es2.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below = [] := post.below_nil
    have ha2 : es2.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above = [] := post.above_nil
    have hu2 : es2.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up = [] := post.up_nil
    have hd2 : es2.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down = [] := post.down_nil
    obtain ⟨es_all, _, fpost⟩ :=
      finish_linkConfigRel body hrun_es (now := now) (xs := [])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hb2]; rfl)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, ha2]; rfl)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hu2, Machines.Calls.ups, List.filterMap]; exact .nil)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hd2, Machines.Calls.downs, List.filterMap]; exact .nil)
        htime_es post.inv hsol2 (LinkLayerResCap.resolve6_preserves_resolution_capacity inv1 hcap1 post.run)
        (by rw [post.inv.clock_eq, post.now_eq, hnow1_val])
        (fun hcl => by rw [← hnow1_val]; exact post.clean (hclean1 hcl))
    refine ⟨s2, es_all.map LinkConfigEv.normal, hwant, by simpa using fpost.rel, fpost.at_time, fpost.on_time,
      linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp) (by simp), ?_⟩
    have silent : ∀ event ∈ es2, LinkSilentAt c s1.now.val event := fun event member =>
      ⟨List.flatMap_eq_nil_iff.mp hb2 event member, List.flatMap_eq_nil_iff.mp ha2 event member,
        List.flatMap_eq_nil_iff.mp hu2 event member, List.flatMap_eq_nil_iff.mp hd2 event member,
        post.time_ok event member⟩
    obtain ⟨_, asked, table⟩ := LinkNoHangs.runs_arp_record post.runs silent
    have rows := (resolve6_step_kept post.run).unchanged.1
    have within (early : s.now.val < U64.max) : s2.now.val < U64.max := by
      rw [post.now_eq]
      change now1.val < U64.max
      rw [hnow1_val]
      have below := Nat.min_le_right now.val (U64.max - 1)
      exact Nat.max_lt.mpr ⟨early, by omega⟩
    refine ⟨fun early => (fpost.arp_record_of_unchanged_rows body rows table asked (within early)).1, ?_⟩
    intro prior
    refine ⟨_, fpost.body.runs, fun row member at_ request => ?_⟩
    rw [fpost.asked_eq, asked]
    exact (prior.read body.runs).same (congrArg (·.val) rows) row member at_ request


theorem linkConfigRel_want_with_arp_table {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (rq : fictionet_interface_packets.Frame U32)
    (hrel : LinkConfigRel c₀ s l h) :
    ∃ s' es, linkLayer.want s now rq = ok s' ∧
      LinkConfigRel c₀ s' (l ++ es) h ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ e ∈ es, ¬ e.IsSetting) ∧
      ((∃ destination, rq.next_hop = .V4 destination) → s.now.val < U64.max →
        LinkArpTableHeld c₀ s l → LinkArpTableHeld c₀ s' (l ++ es)) := by
  obtain ⟨s', es, run, rel, at_, onTime, ordinary, table, _⟩ :=
    linkConfigRel_want_with_arp_record now rq hrel
  exact ⟨s', es, run, rel, at_, onTime, ordinary, fun _ => table⟩

/-- `MeetsRfc.want` (IPv4 and IPv6 resolution triggers) for `LinkConfigRel c₀`. -/
theorem linkConfigRel_want_spec {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (rq : fictionet_interface_packets.Frame U32)
    (hrel : LinkConfigRel c₀ s l h) :
    ∃ s' es, linkLayer.want s now rq = ok s' ∧
      LinkConfigRel c₀ s' (l ++ es) h ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      ∀ e ∈ es, ¬ e.IsSetting := by
  obtain ⟨out, events, ran, after, at_, time, ordinary, _⟩ := linkConfigRel_want_with_arp_table now rq hrel
  exact ⟨out, events, ran, after, at_, time, ordinary⟩

/-- The taken or held-back frame, with both ARP facts on that exact Link run. -/
theorem linkConfigRel_arrive_with_arp_record {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (below : fictionet_interface_frames.Wire (Slice U8))
    (hrel : LinkConfigRel c₀ s l h)
    (fits : below.bytes.length ≤ s.receive_limit.val) :
    ∃ a s', linkTakes.arrive s now below = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => True) below a ∧
      ((∃ es, LinkConfigRel c₀ s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        (a = .Held → Machines.Calls.HeldThen linkTakes (linkConfigRfc c₀)
          (fun _ _ => True) (LinkConfigRel c₀) s' (l ++ es) (h ++ [.below below]) now) ∧
        (∀ x, a = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
          LinkConfigRel c₀ s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
            ((linkConfigRfc c₀).clock (l ++ es) now)
            ((linkConfigRfc c₀).clock (l ++ es) now) ∧
          (∀ e ∈ es', ¬ e.IsSetting) ∧
          (LinkArpRecord c₀ s' (l ++ es) → LinkArpRecord c₀ s'' (l ++ es ++ es'))) ∧
        (∀ e ∈ es, ¬ e.IsSetting) ∧
        (s'.now.val < U64.max → LinkArpRecord c₀ s l → LinkArpRecord c₀ s' (l ++ es))) ∨
       (a = .Done ∧ (Machines.Calls.OwesPrepare linkTakes s now ∨ Machines.Calls.HeldBack linkTakes s now) ∧
        0 < s'.owed_len.val ∧
        (linkConfigRfc c₀).controlOnly l (linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        ∃ es, LinkConfigRel c₀ s' (l ++ es) (h ++ [.offered below]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) l es
            ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
          (∀ e ∈ es, ¬ e.IsSetting) ∧
          (s'.now.val < U64.max → LinkArpRecord c₀ s l → LinkArpRecord c₀ s' (l ++ es)))) := by
  obtain ⟨cs, body⟩ := hrel
  let deps := LinkLayerNdBridge.topDeps (effectiveConfig c₀ cs)
  obtain ⟨a, s', es, q', post⟩ := deps.arrive_dispatch_spec body.inv now below fits
  have hsol' : SolicitAtInv s' := arrive_preserves_solicitAtInv post.run body.inv.medium body.solicit_at
  have hcap' : ResolutionCapacity s' :=
    LinkLayerResCap.arrive_preserves_resolution_capacity body.inv body.cap_fresh.1 post.run
  have hhands : Machines.Calls.Hands (fun _ _ => True) below a := by cases a <;> trivial
  have hclk_q' : q'.arp.clock = max s.now.val (min now.val (U64.max - 1)) := by
    rw [post.inv.clock_eq, post.now_eq]
  have carries {xs : LinkCrossed} {all : List _root_.Link.Calls.Ev} {q_fin : _root_.Link.Calls.State}
      (finished : FinishLinkConfigPost c₀ s s' l cs now h xs q' all q_fin)
      (bound : s'.now.val < U64.max) (record : LinkArpRecord c₀ s l) :
      LinkArpRecord c₀ s' (l ++ all.map .normal) := by
    have sameClock : q'.arp.clock = q_fin.arp.clock := post.inv.clock_eq.trans finished.inv.clock_eq.symm
    have contains : LinkArpTableHeld c₀ s' (l ++ all.map .normal) := by
      refine ⟨_, finished.body.runs, fun entry member => ?_⟩
      exact post.arp_record.table (record.1.read body.runs) bound entry
        (finished.table_sublist.subset member) (sameClock.symm ▸ finished.table_fresh entry member)
    have requests : ArpRequestsRecorded s' q' := post.arp_record.requests (record.2.read body.runs)
    exact ⟨contains, ⟨_, finished.body.runs, fun row member at_ stamp => by
      rw [finished.asked_eq]
      exact requests row member at_ stamp⟩⟩
  refine ⟨a, s', post.run, hhands, ?_⟩
  rcases post.below_eq with ⟨hb, hu⟩ | ⟨rfl, howes, waits, hctrl, hb, hu⟩
  · left
    obtain ⟨es_all, _, fpost⟩ :=
      finish_linkConfigRel body post.runs (xs := .below below :: Machines.Calls.answer a)
        (by rcases post.cases with rfl | ⟨x, rfl⟩ <;>
          simpa [Machines.Calls.answer, Machines.Calls.tookBelow, linkReading] using hb)
        (by rcases post.cases with rfl | ⟨x, rfl⟩ <;>
          simpa [Machines.Calls.answer, Machines.Calls.tookAbove] using post.above_nil)
        (by rcases post.cases with rfl | ⟨x, rfl⟩
            · rw [hu]; exact .nil
            · rw [hu]; exact .cons rfl .nil)
        (by rcases post.cases with rfl | ⟨x, rfl⟩ <;> (rw [post.down_nil]; exact .nil))
        post.time_ok post.inv hsol' hcap' hclk_q' post.clean (heard := .inr post.typedFrame)
    refine ⟨es_all.map LinkConfigEv.normal, fpost.rel, fpost.at_time, fpost.on_time, ?_, ?_, linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp) (linkUncalled_arrived below a), carries fpost⟩
    · intro hheld; rcases post.cases with h | ⟨_, h⟩ <;> rw [h] at hheld <;> cases hheld
    · intro x ha_up why _
      subst ha_up
      obtain ⟨s'', es', href, hrel'', hat'', hon'', hnormal'', table, requests⟩ :=
        linkConfigRel_refused_tail_with_arp_record fpost.body now why
      exact ⟨s'', es', href, by simpa [List.append_assoc] using hrel'', hat'', hon'', hnormal'', fun record => ⟨table record.1, requests record.2⟩⟩
  · right
    obtain ⟨es_all, _, fpost⟩ :=
      finish_linkConfigRel body post.runs (xs := [.offered below])
        (by simpa [Machines.Calls.tookBelow] using hb)
        (by simpa [Machines.Calls.tookAbove] using post.above_nil)
        (by rw [hu]; exact .nil)
        (by rw [post.down_nil]; exact .nil)
        post.time_ok post.inv hsol' hcap' hclk_q' post.clean
    exact ⟨rfl, howes, waits, hctrl, es_all.map LinkConfigEv.normal, fpost.rel, fpost.at_time, fpost.on_time, linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp) (by simp), carries fpost⟩

/-- `MeetsRfc.arrive` (frame intake, held-back control drop, and `refused`) for `LinkConfigRel c₀`. -/
theorem linkConfigRel_arrive_spec {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (below : fictionet_interface_frames.Wire (Slice U8))
    (hrel : LinkConfigRel c₀ s l h)
    (fits : below.bytes.length ≤ s.receive_limit.val) :
    ∃ a s', linkTakes.arrive s now below = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => True) below a ∧
      ((∃ es, LinkConfigRel c₀ s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        (a = .Held → Machines.Calls.HeldThen linkTakes (linkConfigRfc c₀)
          (fun _ _ => True) (LinkConfigRel c₀) s' (l ++ es) (h ++ [.below below]) now) ∧
        (∀ x, a = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
          LinkConfigRel c₀ s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
            ((linkConfigRfc c₀).clock (l ++ es) now)
            ((linkConfigRfc c₀).clock (l ++ es) now) ∧
          ∀ e ∈ es', ¬ e.IsSetting) ∧
        ∀ e ∈ es, ¬ e.IsSetting) ∨
       (a = .Done ∧ (Machines.Calls.OwesPrepare linkTakes s now ∨ Machines.Calls.HeldBack linkTakes s now) ∧
        0 < s'.owed_len.val ∧
        (linkConfigRfc c₀).controlOnly l (linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        ∃ es, LinkConfigRel c₀ s' (l ++ es) (h ++ [.offered below]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) l es
            ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
          ∀ e ∈ es, ¬ e.IsSetting)) := by
  obtain ⟨answer, returned, run, hands, took | left⟩ := linkConfigRel_arrive_with_arp_record now below hrel fits
  · obtain ⟨events, rel, at_, time, held, refuses, ordinary, _⟩ := took
    exact ⟨answer, returned, run, hands, .inl ⟨events, rel, at_, time, held, fun x up why any => by
      obtain ⟨next, tail, ran, there, timed, on, normal, _⟩ := refuses x up why any
      exact ⟨next, tail, ran, there, timed, on, normal⟩, ordinary⟩⟩
  · obtain ⟨answerEq, waiting, positive, permitted, events, rel, at_, time, ordinary, _⟩ := left
    exact ⟨answer, returned, run, hands, .inr ⟨answerEq, waiting, positive, permitted,
      events, rel, at_, time, ordinary⟩⟩

private theorem linkConfig_clock_after_tick_and_es {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {cs : LinkConfigState}
    {now now1 : U64} {es2 : List _root_.Link.Calls.Ev} {q2 : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (inv : StateInv (effectiveConfig c₀ cs) s cs.state)
    (hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)))
    (hrun_es : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) ([.tick now1.val] ++ es2) q2)
    (htime_es : ∀ e ∈ [.tick now1.val] ++ es2,
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = none ∨
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e =
        some (max s.now.val (min now.val (U64.max - 1)))) :
    q2.arp.clock = max s.now.val (min now.val (U64.max - 1)) := by
  have h1 := linkConfigRuns_clock_eq_latest (linkConfigRuns_append_normal hrun hrun_es)
  have hat := linkConfig_at_of_normal_time_eq (c₀ := c₀) (cs := cs) htime_es
  have hlat := Machines.Calls.latest_le_of_at (r := linkConfigRfc c₀) hat
  rw [Machines.Calls.latest_append, ← linkConfigRuns_clock_eq_latest hrun, inv.clock_eq] at h1
  have hge : max s.now.val (min now.val (U64.max - 1)) ≤
      (linkConfigRfc c₀).latest (([_root_.Link.Calls.Ev.tick now1.val] ++ es2).map LinkConfigEv.normal) := by
    simp only [List.map_append, List.map_cons, List.map_nil, Machines.Calls.latest_append]
    have ht : (linkConfigRfc c₀).latest [.normal (.tick now1.val)] =
        max s.now.val (min now.val (U64.max - 1)) := by
      simp [Machines.Rfc.latest, linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, hnow1_val]
    rw [ht]; exact le_max_left _ _
  rcases hlat with h2 | h2
  · dsimp only at h1; omega
  · simp at h2

/-- `MeetsRfc.call` (all 5 `LinkCall` constructors) for `LinkConfigRel c₀`. -/
theorem linkConfigRel_call_spec {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (call : fictionet_interface_packets.LinkCall)
    (_hadm : linkApi.admits s call) (hrel : LinkConfigRel c₀ s l h) :
    ∃ x s' es, linkApi.call s now call = ok (x, s') ∧
      LinkConfigRel c₀ s' (l ++ es) (h ++ [.above (.call call), .up (.answer x)]) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ e ∈ es, ∃ ev, e = LinkConfigEv.normal ev) ∧
      ∀ e ∈ es, e.IsSetting → e.IsCall call := by
  obtain ⟨cs, body⟩ := hrel
  let c := effectiveConfig c₀ cs
  let deps := LinkLayerNdBridge.topDeps c
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  obtain ⟨m_tick, hm_tick⟩ := _root_.Link.Calls.exists_missedAt c cs.state.nd now1.val
  let q1 : _root_.Link.Calls.State :=
    { cs.state.at now1.val with nd := { cs.state.nd with missedDeadline := m_tick } }
  have hstep1 : _root_.Link.Calls.Step c cs.state (.tick now1.val) q1 :=
    ⟨by rw [body.inv.clock_eq]; exact hle, m_tick, hm_tick, rfl⟩
  have hrun1 : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c) [.tick now1.val] q1 :=
    runs_single hstep1
  have inv1 : StateInv c s1 q1 :=
    (body.inv.tick now1 hle).with_missedDeadline m_tick (fun hm => hm_tick.mpr (Or.inl hm))
  have hsol1 : SolicitAtInv s1 := solicitAtInv_tick body.solicit_at now1
  have hclean1 : LinkLayerTop.CleanAt c s cs.state (max s.now.val (min now.val (U64.max - 1))) →
      LinkLayerTop.CleanAt c s1 q1 now1.val := by
    intro hcl
    rw [← hnow1_val] at hcl
    have hcl_t := cleanAt_tick body.inv hle hcl
    have hm_f : m_tick = false := by
      cases hm : m_tick with
      | false => rfl
      | true =>
        exfalso; rcases hm_tick.mp hm with h1 | h2
        · rw [hcl.1] at h1; cases h1
        · exact hcl.2.1 h2
    exact cleanAt_of_nd_eq hcl_t (le_refl _)
      (by change { cs.state.nd with missedDeadline := false } = cs.state.nd; exact nd_with_missed_false hcl.1)
      hm_f rfl rfl
  cases call with
  | Address4 rq =>
    obtain ⟨s2, q2, post⟩ := address4_spec_with_frame inv1 rq
    have hcall : linkApi.call s now (.Address4 rq) = ok (.Done, s2) := by
      change fictionet_layer_link.Link.call Mem s now (.Address4 rq) = _
      unfold fictionet_layer_link.Link.call
      rw [LinkLayerState.advance_spec, Std.bind_ok]
      change (do let s2' ← fictionet_layer_link.Link.address4 Mem s1 rq; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [post.run, bind_tc_ok]
    obtain ⟨hq2_nd, -, hq2_clock⟩ := address4_step_keeps post.step
    let es : List _root_.Link.Calls.Ev := [.tick now1.val, .address4 (readAddress4Request rq)]
    have hrun_es : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c) es q2 :=
      .snoc hrun1 post.step
    have hsol2 : SolicitAtInv s2 :=
      solicitAtInv_of_rsFields (congrArg rsFields (by rw [post.frame])) hsol1
    obtain ⟨es_all, _, fpost⟩ :=
      finish_linkConfigRel body hrun_es (now := now)
        (xs := [.above (.call (.Address4 rq)), .up (.answer .Done)])
        (by simp [es, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [es, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkCall])
        (by simp [es, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkAnswer])
        (by simp [es, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by intro e he; rcases List.mem_cons.mp he with rfl | he'
            · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
            · simp at he'; subst he'; exact Or.inl rfl)
        post.inv hsol2
        (LinkLayerWakeProgress.call_preserves_resolution_capacity body.inv body.cap_fresh.1
          (show fictionet_layer_link.Link.call Mem s now (.Address4 rq) = ok (.Done, s2) from hcall))
        (by rw [hq2_clock]; exact hnow1_val)
        (fun hcl => by
          have hcl1 := hclean1 hcl
          rw [← hnow1_val]
          exact cleanAt_of_nd_eq hcl1 (by rw [hq2_clock])
            (by rw [hq2_nd]; exact nd_with_missed_false hcl1.1)
            (by rw [hq2_nd]; exact hcl1.1) (by rw [post.frame])
            (address4_owedNds inv1.addrs4_len inv1.owed_start_lt inv1.owed_len_le post.run))
    exact ⟨.Done, s2, es_all.map LinkConfigEv.normal, hcall, fpost.rel, fpost.at_time, fpost.on_time, by simp, linkConfigKept_logs_call (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp)⟩
  | Address rq =>
    obtain ⟨s2, es2, q2, post⟩ := deps.request_spec inv1 rq
    have hsol2 : SolicitAtInv s2 := request_preserves_solicitAtInv post.run hsol1
    have hcall : linkApi.call s now (.Address rq) = ok (.Done, s2) := by
      change fictionet_layer_link.Link.call Mem s now (.Address rq) = _
      unfold fictionet_layer_link.Link.call
      rw [LinkLayerState.advance_spec, Std.bind_ok]
      change (do let s2' ← discovery.Link.request Mem s1 s1.now rq; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [post.run, bind_tc_ok]
    let es := [.tick now1.val] ++ es2
    have hrun_es : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c) es q2 :=
      runs_append hrun1 post.runs
    have htime_es : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1))) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · simpa [s1, hnow1_val] using post.time_ok e he'
    have hclk_q2 := linkConfig_clock_after_tick_and_es body.runs body.inv hnow1_val hrun_es htime_es
    have hb2 : es2.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below = [] := post.below_nil
    have ha2 : es2.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above =
        [_root_.Link.Calls.Above.request (readAddressRequest rq)] := post.above_eq
    have hu2 : es2.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up =
        [_root_.Link.Calls.Up.answerDone] := post.up_eq
    have hd2 : es2.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down = [] := post.down_nil
    obtain ⟨es_all, _, fpost⟩ :=
      finish_linkConfigRel body hrun_es (now := now)
        (xs := [.above (.call (.Address rq)), .up (.answer .Done)])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hb2]; rfl)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, ha2]; rfl)
        (by rw [show es = [.tick now1.val] ++ es2 from rfl, List.flatMap_append, hu2]
            simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkAnswer])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hd2, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown]; exact .nil)
        htime_es post.inv hsol2
        (LinkLayerWakeProgress.call_preserves_resolution_capacity body.inv body.cap_fresh.1
          (show fictionet_layer_link.Link.call Mem s now (.Address rq) = ok (.Done, s2) from hcall))
        hclk_q2 (fun hcl => by rw [← hnow1_val]; exact post.clean (hclean1 hcl))
    exact ⟨.Done, s2, es_all.map LinkConfigEv.normal, hcall, fpost.rel, fpost.at_time, fpost.on_time, by simp, linkConfigKept_logs_call (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp)⟩
  | Confirm cf =>
    obtain ⟨s2, es2, q2, post⟩ := deps.confirm6_spec inv1 cf
    have hsol2 : SolicitAtInv s2 := solicitAtInv_of_rsFields (confirm6_rs_eq post.run) hsol1
    have hcall : linkApi.call s now (.Confirm cf) = ok (.Done, s2) := by
      change fictionet_layer_link.Link.call Mem s now (.Confirm cf) = _
      unfold fictionet_layer_link.Link.call
      rw [LinkLayerState.advance_spec, Std.bind_ok]
      change (do let s2' ← discovery.Link.confirm6 Mem s1 s1.now cf; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [post.run, bind_tc_ok]
    let es := [.tick now1.val] ++ es2
    have hrun_es : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c) es q2 :=
      runs_append hrun1 post.runs
    have htime_es : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1))) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · simpa [s1, hnow1_val] using post.time_ok e he'
    have hclk_q2 := linkConfig_clock_after_tick_and_es body.runs body.inv hnow1_val hrun_es htime_es
    have hb2 : es2.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below = [] := post.below_nil
    have ha2 : es2.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above =
        [_root_.Link.Calls.Above.confirm (readConfirm cf)] := post.above_eq
    have hu2 : es2.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up =
        [_root_.Link.Calls.Up.answerDone] := post.up_eq
    have hd2 : es2.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down = [] := post.down_nil
    obtain ⟨es_all, _, fpost⟩ :=
      finish_linkConfigRel body hrun_es (now := now)
        (xs := [.above (.call (.Confirm cf)), .up (.answer .Done)])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hb2]; rfl)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, ha2]; rfl)
        (by rw [show es = [.tick now1.val] ++ es2 from rfl, List.flatMap_append, hu2]
            simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkAnswer])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hd2, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown]; exact .nil)
        htime_es post.inv hsol2
        (LinkLayerWakeProgress.call_preserves_resolution_capacity body.inv body.cap_fresh.1
          (show fictionet_layer_link.Link.call Mem s now (.Confirm cf) = ok (.Done, s2) from hcall))
        hclk_q2 (fun hcl => by rw [← hnow1_val]; exact post.clean (hclean1 hcl))
    exact ⟨.Done, s2, es_all.map LinkConfigEv.normal, hcall, fpost.rel, fpost.at_time, fpost.on_time, by simp, linkConfigKept_logs_call (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp)⟩
  | Report addr =>
    obtain ⟨rep, hrep, hrep_eq⟩ := LinkLayerNdCore.report_spec inv1 addr
    have hstep2 : _root_.Link.Calls.Step c q1 (.queryReport (bytes16 addr) (rep.map readAddressReport)) q1 :=
      ⟨hrep_eq, rfl⟩
    let es : List _root_.Link.Calls.Ev := [.tick now1.val, .queryReport (bytes16 addr) (rep.map readAddressReport)]
    have hrun_es : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c) es q1 :=
      .snoc hrun1 hstep2
    have htime_es : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1))) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · simp at he'; subst he'; exact Or.inl rfl
    cases hrep_c : rep with
    | none =>
      have hcall : linkApi.call s now (.Report addr) = ok (.Unreported, s1) := by
        change fictionet_layer_link.Link.call Mem s now (.Report addr) = _
        unfold fictionet_layer_link.Link.call
        rw [LinkLayerState.advance_spec, Std.bind_ok]
        change (do let o ← discovery.Link.report Mem s1 addr; match o with | none => ok (fictionet_interface_packets.LinkAnswer.Unreported, s1) | some r => ok (fictionet_interface_packets.LinkAnswer.Reported r, s1)) = _
        rw [hrep, bind_tc_ok, hrep_c]
      obtain ⟨es_all, _, fpost⟩ :=
        finish_linkConfigRel body hrun_es (now := now)
          (xs := [.above (.call (.Report addr)), .up (.answer .Unreported)])
          (by simp [es, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [es, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkCall])
          (by simp [es, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hrep_c, linkReading, readLinkAnswer])
          (by simp [es, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          htime_es inv1 hsol1
          (LinkLayerWakeProgress.call_preserves_resolution_capacity body.inv body.cap_fresh.1
            (show fictionet_layer_link.Link.call Mem s now (.Report addr) = ok (.Unreported, s1) from hcall))
          hnow1_val (fun hcl => by rw [← hnow1_val]; exact hclean1 hcl)
      exact ⟨.Unreported, s1, es_all.map LinkConfigEv.normal, hcall, fpost.rel, fpost.at_time, fpost.on_time, by simp, linkConfigKept_logs_call (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp)⟩
    | some r =>
      have hcall : linkApi.call s now (.Report addr) = ok (.Reported r, s1) := by
        change fictionet_layer_link.Link.call Mem s now (.Report addr) = _
        unfold fictionet_layer_link.Link.call
        rw [LinkLayerState.advance_spec, Std.bind_ok]
        change (do let o ← discovery.Link.report Mem s1 addr; match o with | none => ok (fictionet_interface_packets.LinkAnswer.Unreported, s1) | some r => ok (fictionet_interface_packets.LinkAnswer.Reported r, s1)) = _
        rw [hrep, bind_tc_ok, hrep_c]
      obtain ⟨es_all, _, fpost⟩ :=
        finish_linkConfigRel body hrun_es (now := now)
          (xs := [.above (.call (.Report addr)), .up (.answer (.Reported r))])
          (by simp [es, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [es, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkCall])
          (by simp [es, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hrep_c, linkReading, readLinkAnswer])
          (by simp [es, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          htime_es inv1 hsol1
          (LinkLayerWakeProgress.call_preserves_resolution_capacity body.inv body.cap_fresh.1
            (show fictionet_layer_link.Link.call Mem s now (.Report addr) = ok (.Reported r, s1) from hcall))
          hnow1_val (fun hcl => by rw [← hnow1_val]; exact hclean1 hcl)
      exact ⟨.Reported r, s1, es_all.map LinkConfigEv.normal, hcall, fpost.rel, fpost.at_time, fpost.on_time, by simp, linkConfigKept_logs_call (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp)⟩
  | Parameters =>
    obtain ⟨p, hp, hp_eq⟩ := LinkLayerNdCore.parameters_spec inv1
    have hstep2 : _root_.Link.Calls.Step c q1 (.queryParameters (readParameters p)) q1 :=
      ⟨⟨_, LinkLayerNdCore.selectedRouter_default inv1, hp_eq⟩, rfl⟩
    let es : List _root_.Link.Calls.Ev := [.tick now1.val, .queryParameters (readParameters p)]
    have hrun_es : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c) es q1 :=
      .snoc hrun1 hstep2
    have hcall : linkApi.call s now .Parameters = ok (.Parameters p, s1) := by
      change fictionet_layer_link.Link.call Mem s now .Parameters = _
      unfold fictionet_layer_link.Link.call
      rw [LinkLayerState.advance_spec, Std.bind_ok]
      change (do let lp ← discovery.Link.parameters Mem s1; ok (fictionet_interface_packets.LinkAnswer.Parameters lp, s1)) = _
      rw [hp, bind_tc_ok]
    obtain ⟨es_all, _, fpost⟩ :=
      finish_linkConfigRel body hrun_es (now := now)
        (xs := [.above (.call .Parameters), .up (.answer (.Parameters p))])
        (by simp [es, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [es, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkCall])
        (by simp [es, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkAnswer])
        (by simp [es, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by intro e he; rcases List.mem_cons.mp he with rfl | he'
            · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
            · simp at he'; subst he'; exact Or.inl rfl)
        inv1 hsol1
        (LinkLayerWakeProgress.call_preserves_resolution_capacity body.inv body.cap_fresh.1
          (show fictionet_layer_link.Link.call Mem s now .Parameters = ok (.Parameters p, s1) from hcall))
        hnow1_val (fun hcl => by rw [← hnow1_val]; exact hclean1 hcl)
    exact ⟨.Parameters p, s1, es_all.map LinkConfigEv.normal, hcall, fpost.rel, fpost.at_time, fpost.on_time, by simp, linkConfigKept_logs_call (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp)⟩

end LinkLayerForm
