import LinkLayer.Lemmas.ResCap.Prepare
import LinkLayer.Top.Form.Leaves
import LinkLayer.Effect.Discovery.ArpKeptNd
import LinkLayer.Lemmas.NoHangs.SilentArp
import LinkLayer.Top.Form.EventSetting
import LinkLayer.Top.Deps.CallRun
import LinkLayer.Top.Form.Ethernet.Recover
import LinkLayer.Top.Nd.Bridge

/-! # `pull`, `want`, `arrive` and `call` on Ethernet with IPv6 -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

theorem linkConfigRel_refused_tail_with_arp_record {c₀ : _root_.Link.Calls.Config}
    {s' : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} {cs : LinkConfigState}
    (body_r : LinkConfigRelBody c₀ s' l h cs) (now : U64)
    (why : fictionet_interface_packets.Taken) :
    ∃ s'' es', lm.takes.refused s' now why = ok s'' ∧
      LinkConfigRel c₀ s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es' ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es'
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ e ∈ es', ¬ e.IsSetting) ∧
      (LinkArpTableHeld c₀ s' l → LinkArpTableHeld c₀ s'' (l ++ es')) ∧
      (LinkArpRequestsRecorded c₀ s' l → LinkArpRequestsRecorded c₀ s'' (l ++ es')) ∧
      LinkPlacesForHeard c₀ l es' := by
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
        plain := body_r.plain.event }⟩,
    hat_ok, hon', by simp,
    fun pairs => ⟨cs, by simpa using linkConfigRuns_append_normal body_r.runs hrun_t, pairs.read body_r.runs⟩,
    fun requests => ⟨cs, by simpa using linkConfigRuns_append_normal body_r.runs hrun_t, requests.read body_r.runs⟩,
    ⟨[.station .taken], rfl, .inl (by simp [KeepsPlaces])⟩⟩

/-- Pulling an actual notice or finding none keeps the ARP record before the callback. -/
theorem linkConfigRel_pull_with_arp_record {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (hrel : LinkConfigRel c₀ s l h) :
    ∃ p s' es, lm.takes.pull s now = ok (p, s') ∧
      LinkConfigRel c₀ s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ x, p = .Up x → ∀ why, True → ∃ s'' es', lm.takes.refused s' now why = ok s'' ∧
        LinkConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
          ((linkConfigRfc c₀).clock (l ++ es) now)
          ((linkConfigRfc c₀).clock (l ++ es) now) ∧
        (∀ e ∈ es', ¬ e.IsSetting) ∧
        (LinkArpTableHeld c₀ s' (l ++ es) → LinkArpTableHeld c₀ s'' (l ++ es ++ es')) ∧
        (LinkArpRequestsRecorded c₀ s' (l ++ es) → LinkArpRequestsRecorded c₀ s'' (l ++ es ++ es')) ∧
        LinkPlacesForHeard c₀ (l ++ es) es') ∧
      (∀ e ∈ es, ¬ e.IsSetting) ∧
      (s.now.val < U64.max → LinkArpTableHeld c₀ s l → LinkArpTableHeld c₀ s' (l ++ es)) ∧
      (LinkArpRequestsRecorded c₀ s l → LinkArpRequestsRecorded c₀ s' (l ++ es)) ∧ LinkPlacesForHeard c₀ l es := by
  obtain ⟨cs, body⟩ := hrel
  by_cases hfast : (s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)
  · refine ⟨.Nothing, s, [], ?_, ⟨cs, by simpa [Machines.Calls.pulled] using body⟩,
      by simp [Machines.Rfc.At], (fun hrec => by simpa using hrec), (fun _ hc => by cases hc), by simp,
      fun _ held => by simpa only [List.append_nil] using held, fun requests => by
        simpa only [List.append_nil] using requests, ⟨[], rfl, .inl (by simp)⟩⟩
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull lm.mem s now = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    rw [ite_eq_left_of_eq_true _ _ (eq_true hfast)]
  · let deps := LinkLayerNdBridge.topDeps (lm := lm) (effectiveConfig c₀ cs)
    obtain ⟨p, s', es, q', post⟩ := pull_owed_spec deps body.inv body.solicit_at now
    have hpull : lm.takes.pull s now = ok (p, s') := by
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull lm.mem s now = _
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
        hclk_q' post.clean post.puts
    refine ⟨p, s', es_all.map LinkConfigEv.normal, hpull, fpost.rel, fpost.at_time, fpost.on_time, ?_,
      linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept)
        (linkEvents_map_normal _) (linkUncalled_pulled p), ?_, ?_, fpost.places body (.inl post.keeps)⟩
    · intro x hp_up why _
      subst hp_up
      obtain ⟨s'', es', href, hrel'', hat'', hon'', normal, pairs, requests, places⟩ :=
        linkConfigRel_refused_tail_with_arp_record fpost.body now why
      exact ⟨s'', es', href, by simpa [Machines.Calls.pulled, List.append_assoc] using hrel'',
        hat'', hon'', normal, pairs, requests, places⟩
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
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (hrel : LinkConfigRel c₀ s l h) :
    ∃ p s' es, lm.takes.pull s now = ok (p, s') ∧
      LinkConfigRel c₀ s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ x, p = .Up x → ∀ why, True → ∃ s'' es', lm.takes.refused s' now why = ok s'' ∧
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
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (rq : fictionet_interface_packets.Frame U32)
    (hrel : LinkConfigRel c₀ s l h) :
    ∃ s' es, lm.layer.want s now rq = ok s' ∧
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
  let deps := LinkLayerNdBridge.topDeps (lm := lm) c
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : lm.State := { s with now := now1 }
  have hcap1 : ResolutionCapacity s1 := body.cap_fresh.1.frame rfl rfl (le_refl _)
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  obtain ⟨q1, es1, start⟩ := call_start body.inv hle
  have hsol1 : SolicitAtInv s1 := solicitAtInv_tick body.solicit_at now1
  cases hhop : rq.next_hop with
  | V4 a =>
    let addr := core.num.U32.from_be_bytes a
    obtain ⟨s2, es_r4, q2, post⟩ := resolve4_spec start.inv addr
    have hwant : lm.layer.want s now rq = ok s2 := want_v4 body.inv.medium rfl hhop post.run
    have hsol2 : SolicitAtInv s2 := by rw [post.frame]; exact hsol1
    obtain ⟨forgot, record, forgetRun, silent, recordInv, recordFrame, recordedSublist, kept, _, _, _⟩ :=
      post.inv.forget_entries (fun entry => ArpEntryHasRow s1 entry ∧ ¬ ArpEntryHasRow s2 entry)
        (fun _ _ displaced => displaced.2)
    have hruns2 := runs_append post.runs forgetRun
    have silentBelow : (es_r4 ++ forgot).flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (List.mem_append.mp he).elim
        (fun h => (post.silent e h).below_nil) (fun h => (silent e h).below_nil)
    have silentAbove : (es_r4 ++ forgot).flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (List.mem_append.mp he).elim
        (fun h => (post.silent e h).above_nil) (fun h => (silent e h).above_nil)
    have silentUp : (es_r4 ++ forgot).flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (List.mem_append.mp he).elim
        (fun h => (post.silent e h).up_nil) (fun h => (silent e h).up_nil)
    have silentDown : (es_r4 ++ forgot).flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (List.mem_append.mp he).elim
        (fun h => (post.silent e h).down_nil) (fun h => (silent e h).down_nil)
    have hclean2 : LinkLayerTop.CleanAt (effectiveConfig c₀ cs) s1 q1 now1.val →
        LinkLayerTop.CleanAt (effectiveConfig c₀ cs) s2 record now1.val := fun hcl => by
      have hnd := post.nd_stable hcl.1 hcl.settled.2.1
      exact cleanAt_of_not_overdue recordInv (by rw [post.frame]) (by rw [recordFrame, hnd]; exact hcl.1)
        (by rw [recordFrame, hnd]; exact hcl.2.1)
    obtain ⟨es_all, _, fpost⟩ :=
      finish_linkConfigCall (now := now) body start hnow1_val hruns2 (xs := [])
        (by simpa [Machines.Calls.tookBelow] using silentBelow)
        (by simpa [Machines.Calls.tookAbove] using silentAbove)
        (by rw [silentUp]; exact .nil)
        (by rw [silentDown]; exact .nil)
        (fun e he => (List.mem_append.mp he).elim
          (fun h => (post.silent e h).time_eq) (fun h => .inl (silent e h).time_eq))
        recordInv hsol2 (LinkLayerResCap.resolve4_preserves_resolution_capacity hcap1 start.inv.notice_places.room post.run)
        hclean2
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
      have prior := post.table_sublist.subset (recordedSublist.subset surviving)
      have prior0 : entry ∈ cs.state.arp.table := by rw [start.arp] at prior; exact prior
      have fresh := fpost.table_fresh entry there
      rw [fpost.inv.clock_eq, nowEq, fpost.inv.station_timeout, keepEq] at fresh
      have before : ArpEntryHasRow s1 entry :=
        body.inv.arp_entry_held_at prior0 (held.read body.runs entry prior0) fresh nowLt
      by_contra missing
      exact kept entry surviving ⟨before, missing⟩
    · intro prior
      refine ⟨_, fpost.body.runs, fun row member at_ asked => ?_⟩
      have before : ArpRequestsRecorded s1 q1 := by
        simpa [ArpRequestsRecorded, s1, start.arp] using prior.read body.runs
      have same : record.arp.asked = q2.arp.asked := by rw [recordFrame]
      rw [fpost.asked_eq, same]
      exact post.requests_recorded before row member at_ asked
  | V6 a =>
    let addr := core.num.U128.from_be_bytes a
    obtain ⟨s2, es2, q2, post⟩ := deps.resolve6_spec start.inv addr
    have hsol2 : SolicitAtInv s2 := (resolve6_now_solicit post.run).2 hsol1
    have hwant : lm.layer.want s now rq = ok s2 := want_v6 body.inv.medium rfl hhop post.run
    have hb2 : es2.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below = [] := post.below_nil
    have ha2 : es2.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above = [] := post.above_nil
    have hu2 : es2.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up = [] := post.up_nil
    have hd2 : es2.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down = [] := post.down_nil
    obtain ⟨es_all, _, fpost⟩ :=
      finish_linkConfigCall body start hnow1_val post.runs (now := now) (xs := [])
        (by simpa [Machines.Calls.tookBelow] using hb2)
        (by simpa [Machines.Calls.tookAbove] using ha2)
        (by rw [hu2]; exact .nil)
        (by rw [hd2]; exact .nil)
        post.time_ok post.inv hsol2 (LinkLayerResCap.resolve6_preserves_resolution_capacity start.inv hcap1 post.run)
        post.clean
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
    refine ⟨fun early => (fpost.arp_record_of_unchanged_rows body rows (by rw [start.arp] at table; exact table)
      (by rw [asked, start.arp]) (within early)).1, ?_⟩
    intro prior
    refine ⟨_, fpost.body.runs, fun row member at_ request => ?_⟩
    rw [fpost.asked_eq, asked, start.arp]
    exact (prior.read body.runs).same (congrArg (·.val) rows) row member at_ request


theorem linkConfigRel_want_with_arp_table {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (rq : fictionet_interface_packets.Frame U32)
    (hrel : LinkConfigRel c₀ s l h) :
    ∃ s' es, lm.layer.want s now rq = ok s' ∧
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
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (rq : fictionet_interface_packets.Frame U32)
    (hrel : LinkConfigRel c₀ s l h) :
    ∃ s' es, lm.layer.want s now rq = ok s' ∧
      LinkConfigRel c₀ s' (l ++ es) h ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      ∀ e ∈ es, ¬ e.IsSetting := by
  obtain ⟨out, events, ran, after, at_, time, ordinary, _⟩ := linkConfigRel_want_with_arp_table now rq hrel
  exact ⟨out, events, ran, after, at_, time, ordinary⟩

/-- The taken or held-back frame, with both ARP facts and the place given up on that exact Link run. -/
theorem linkConfigRel_arrive_with_arp_record {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (below : fictionet_interface_frames.Wire (Slice U8))
    (hrel : LinkConfigRel c₀ s l h)
    (fits : below.bytes.length ≤ s.receive_limit.val) :
    ∃ a s', lm.takes.arrive s now below = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => True) below a ∧
      ((∃ es, LinkConfigRel c₀ s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        (a = .Held → Machines.Calls.HeldThen lm.takes (linkConfigRfc c₀)
          (fun _ _ => True) (LinkConfigRel c₀) s' (l ++ es) (h ++ [.below below]) now) ∧
        (∀ x, a = .Up x → ∀ why, True → ∃ s'' es', lm.takes.refused s' now why = ok s'' ∧
          LinkConfigRel c₀ s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
            ((linkConfigRfc c₀).clock (l ++ es) now)
            ((linkConfigRfc c₀).clock (l ++ es) now) ∧
          (∀ e ∈ es', ¬ e.IsSetting) ∧
          (LinkArpRecord c₀ s' (l ++ es) → LinkArpRecord c₀ s'' (l ++ es ++ es')) ∧
          LinkPlacesForHeard c₀ (l ++ es) es') ∧
        (∀ e ∈ es, ¬ e.IsSetting) ∧
        (s'.now.val < U64.max → LinkArpRecord c₀ s l → LinkArpRecord c₀ s' (l ++ es)) ∧
        LinkPlacesForHeard c₀ l es) ∨
       (a = .Done ∧ (Machines.Calls.OwesPrepare lm.takes s now ∨ Machines.Calls.HeldBack lm.takes s now) ∧
        (linkConfigRfc c₀).controlOnly l (linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        ∃ es, LinkLeaves c₀ (l ++ es) (linkReading.below (Machines.Calls.downs h) (.record below)) ∧
          LinkConfigRel c₀ s' (l ++ es) (h ++ [.offered below]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) l es
            ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
          (∀ e ∈ es, ¬ e.IsSetting) ∧
          (s'.now.val < U64.max → LinkArpRecord c₀ s l → LinkArpRecord c₀ s' (l ++ es)) ∧
          LinkPlacesForHeard c₀ l es)) := by
  obtain ⟨cs, body⟩ := hrel
  let deps := LinkLayerNdBridge.topDeps (lm := lm) (effectiveConfig c₀ cs)
  obtain ⟨a, s', es, q', post⟩ := deps.arrive_dispatch_spec body.inv now below fits
  have hsol' : SolicitAtInv s' := arrive_preserves_solicitAtInv post.run body.inv.medium body.solicit_at
  have hcap' : ResolutionCapacity s' :=
    LinkLayerResCap.arrive_preserves_resolution_capacity body.inv body.cap_fresh.1 post.run
  have hhands : Machines.Calls.Hands (fun _ _ => True) below a := by cases a <;> trivial
  have hclk_q' : q'.arp.clock = max s.now.val (min now.val (U64.max - 1)) := by
    rw [post.inv.clock_eq, post.now_eq]
  have carries {xs : LinkCrossed} {all : List _root_.Link.Calls.Ev} {q_fin : _root_.Link.Calls.State}
      (finished : FinishLinkConfigPost c₀ s s' l cs now h xs q' es all q_fin)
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
  rcases post.below_eq with ⟨hb, hu⟩ | ⟨rfl, howes, full, asks, hctrl, hb, hu⟩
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
        post.time_ok post.inv hsol' hcap' hclk_q' post.clean post.puts (plain := .inr post.plainFrame)
    refine ⟨es_all.map LinkConfigEv.normal, fpost.rel, fpost.at_time, fpost.on_time, ?_, ?_, linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp) (linkUncalled_arrived below a), carries fpost,
      fpost.places body post.places⟩
    · intro hheld; rcases post.cases with h | ⟨_, h⟩ <;> rw [h] at hheld <;> cases hheld
    · intro x ha_up why _
      subst ha_up
      obtain ⟨s'', es', href, hrel'', hat'', hon'', hnormal'', table, requests, places⟩ :=
        linkConfigRel_refused_tail_with_arp_record fpost.body now why
      exact ⟨s'', es', href, by simpa [List.append_assoc] using hrel'', hat'', hon'', hnormal'', fun record => ⟨table record.1, requests record.2⟩, places⟩
  · right
    obtain ⟨es_all, _, fpost⟩ :=
      finish_linkConfigRel body post.runs (xs := [.offered below])
        (by simpa [Machines.Calls.tookBelow] using hb)
        (by simpa [Machines.Calls.tookAbove] using post.above_nil)
        (by rw [hu]; exact .nil)
        (by rw [post.down_nil]; exact .nil)
        post.time_ok post.inv hsol' hcap' hclk_q' post.clean post.puts
    exact ⟨rfl, howes, hctrl, es_all.map LinkConfigEv.normal,
      .of_runs fpost.body.runs (fun off => absurd off (by simp [fpost.inv.ipv6_enabled]))
        (full ▸ LinkLayerAsks.noPlaceFor fpost.inv (LinkLayerAsks.asks_same asks post.inv fpost.inv)), fpost.rel, fpost.at_time, fpost.on_time, linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp) (by simp), carries fpost,
      fpost.places body post.places⟩

/-- `MeetsRfc.arrive` (frame intake, held-back control drop, and `refused`) for `LinkConfigRel c₀`. -/
theorem linkConfigRel_arrive_spec {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (below : fictionet_interface_frames.Wire (Slice U8))
    (hrel : LinkConfigRel c₀ s l h)
    (fits : below.bytes.length ≤ s.receive_limit.val) :
    ∃ a s', lm.takes.arrive s now below = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => True) below a ∧
      ((∃ es, LinkConfigRel c₀ s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        (a = .Held → Machines.Calls.HeldThen lm.takes (linkConfigRfc c₀)
          (fun _ _ => True) (LinkConfigRel c₀) s' (l ++ es) (h ++ [.below below]) now) ∧
        (∀ x, a = .Up x → ∀ why, True → ∃ s'' es', lm.takes.refused s' now why = ok s'' ∧
          LinkConfigRel c₀ s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
            ((linkConfigRfc c₀).clock (l ++ es) now)
            ((linkConfigRfc c₀).clock (l ++ es) now) ∧
          ∀ e ∈ es', ¬ e.IsSetting) ∧
        ∀ e ∈ es, ¬ e.IsSetting) ∨
       (a = .Done ∧ (Machines.Calls.OwesPrepare lm.takes s now ∨ Machines.Calls.HeldBack lm.takes s now) ∧
        (linkConfigRfc c₀).controlOnly l (linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        ∃ es, LinkLeaves c₀ (l ++ es) (linkReading.below (Machines.Calls.downs h) (.record below)) ∧
          LinkConfigRel c₀ s' (l ++ es) (h ++ [.offered below]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) l es
            ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
          ∀ e ∈ es, ¬ e.IsSetting)) := by
  obtain ⟨answer, returned, run, hands, took | left⟩ := linkConfigRel_arrive_with_arp_record now below hrel fits
  · obtain ⟨events, rel, at_, time, held, refuses, ordinary, _, _⟩ := took
    exact ⟨answer, returned, run, hands, .inl ⟨events, rel, at_, time, held, fun x up why any => by
      obtain ⟨next, tail, ran, there, timed, on, normal, _⟩ := refuses x up why any
      exact ⟨next, tail, ran, there, timed, on, normal⟩, ordinary⟩⟩
  · obtain ⟨answerEq, waiting, permitted, events, leaves, rel, at_, time, ordinary, _, _⟩ := left
    exact ⟨answer, returned, run, hands, .inr ⟨answerEq, waiting, permitted,
      events, leaves, rel, at_, time, ordinary⟩⟩

/-- `MeetsRfc.call` (all 5 `LinkCall` constructors) for `LinkConfigRel c₀`. -/
theorem linkConfigRel_call_spec {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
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
  let deps := LinkLayerNdBridge.topDeps (lm := lm) c
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  obtain ⟨q1, es1, start⟩ := call_start body.inv hle
  obtain ⟨x, s2, es2, q2, post⟩ := call_run deps rfl start.inv body.solicit_at call
  obtain ⟨es_all, _, fpost⟩ :=
    finish_linkConfigCall body start hnow1_val post.runs (now := now)
      (xs := [.above (.call call), .up (.answer x)])
      (by simpa [Machines.Calls.tookBelow] using post.below_nil)
      (by simpa [Machines.Calls.tookAbove, linkReading] using post.above_eq)
      (by rw [post.up_eq]; exact .cons rfl .nil)
      (by rw [post.down_nil]; exact .nil)
      post.time_ok post.inv post.solicit_at
      (LinkLayerWakeProgress.call_preserves_resolution_capacity body.inv body.cap_fresh.1 post.run)
      post.clean
  exact ⟨x, s2, es_all.map LinkConfigEv.normal, post.run, fpost.rel, fpost.at_time, fpost.on_time,
    by simp, linkConfigKept_logs_call (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp)⟩

end LinkLayerForm
