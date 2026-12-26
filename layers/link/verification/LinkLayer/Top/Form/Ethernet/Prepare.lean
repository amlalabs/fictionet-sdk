import LinkLayer.Lemmas.ResCap.Prepare
import LinkLayer.Top.Deps.Wrap
import LinkLayer.Top.Form.PacketsUp
import LinkLayer.Top.Form.EventSetting
import LinkLayer.Top.Form.Ethernet.Emit
import LinkLayer.Top.Form.FirstSolicit

/-! # `prepare` on Ethernet with IPv6 -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerForm

/-- An ARP request emitted from the actual ready row keeps both parts of the record.
Refusing the frame uses the same native requester write and the ordered unsent events. -/
theorem linkConfig_arp_request_emit_unsent {c₀ : _root_.Link.Calls.Config}
    {emission : ArrayLink} {events l : List LinkConfigEv} {h : LinkCrossed} {now : U64}
    (rel : LinkConfigRel c₀ emission (l ++ events) h)
    (heldClock : min now.val (U64.max - 1) ≤ emission.now.val)
    (ready : emission.owed_len = 0#usize)
    (noNd : discovery.Link.nd_ready_len Mem emission emission.now = ok 0#usize)
    (recheck : Link.request_header Mem emission = ok (some ⟨MIN_FRAME, (), 0#usize⟩, emission))
    (index : Usize) (wanted : Link.wanted Mem emission emission.now = ok index)
    (within : index.val < 8) :
    (∀ out : Slice U8, out.length = MIN_FRAME.val →
      ∃ s'' out' es', linkLayer.emit emission now out = ok (s'', out') ∧ out'.length = MIN_FRAME.val ∧
        LinkConfigRel c₀ s'' (l ++ events ++ es') (h ++ [Machines.Calls.Ev.down (.unit () out'.val)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ events) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ events) es'
          ((linkConfigRfc c₀).clock (l ++ events) now)
          ((linkConfigRfc c₀).clock (l ++ events) now) ∧
        (∀ e ∈ es', ¬ e.IsSetting) ∧
        ((LinkArpTableHeld c₀ emission (l ++ events) ∧ LinkArpRequestsRecorded c₀ emission (l ++ events)) →
          LinkArpTableHeld c₀ s'' (l ++ events ++ es') ∧ LinkArpRequestsRecorded c₀ s'' (l ++ events ++ es'))) ∧
    (∀ f : fictionet_interface_datagrams.SendRefusal,
      ∃ s'' es', linkLayer.unsent emission now f = ok s'' ∧
        LinkConfigRel c₀ s'' (l ++ events ++ es')
          (h ++ [Machines.Calls.Ev.down (.request ()), Machines.Calls.Ev.unsent f]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ events) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ events) es'
          ((linkConfigRfc c₀).clock (l ++ events) now)
          ((linkConfigRfc c₀).clock (l ++ events) now) ∧
        (∀ e ∈ es', ¬ e.IsSetting) ∧
        ((LinkArpTableHeld c₀ emission (l ++ events) ∧ LinkArpRequestsRecorded c₀ emission (l ++ events)) →
          LinkArpTableHeld c₀ s'' (l ++ events ++ es') ∧ LinkArpRequestsRecorded c₀ s'' (l ++ events ++ es'))) := by
  have frameLength : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
  have hown : emission.nd.own_len.val ≤ 4 := by obtain ⟨_, b⟩ := rel; exact b.inv.own_len_le
  have output := arp_output_at hown now heldClock ready noNd recheck
  refine linkConfig_build_emit_unsent_preserving
    (Core := fun next q =>
      (LinkArpTableHeld c₀ emission (l ++ events) ∧ LinkArpRequestsRecorded c₀ emission (l ++ events)) →
        (∀ entry ∈ q.arp.table, ArpEntryHasRow next entry) ∧ ArpRequestsRecorded next q)
    (Kept := fun next log =>
      (LinkArpTableHeld c₀ emission (l ++ events) ∧ LinkArpRequestsRecorded c₀ emission (l ++ events)) →
        LinkArpTableHeld c₀ next log ∧ LinkArpRequestsRecorded c₀ next log)
    ?_ ⟨MIN_FRAME, (), 0#usize⟩ rel (by dsimp only; omega)
    (fun refusal scratch back scratchRead final out emitted => by
      rw [output.2 refusal scratch back scratchRead, emitted, Std.bind_ok]; rfl)
    (fun cs_r hrun_r inv_r sol_r _ out length => by
      obtain ⟨final, data, log, post, p⟩ :=
        write_request_preserves_nd inv_r index wanted within out (by rwa [← frameLength])
      have emitted : linkLayer.emit emission now out = ok (final, data) := (output.1 out).trans p.run
      have atNow : max emission.now.val (min now.val (U64.max - 1)) = emission.now.val := Nat.max_eq_left heldClock
      have clock' : post.arp.clock = max emission.now.val (min now.val (U64.max - 1)) := by
        rw [atNow]
        have endTime : max emission.now.val ((linkConfigRfc c₀).latest (log.map LinkConfigEv.normal)) = post.arp.clock := by
          have h1 := linkConfigRuns_clock_eq_latest (linkConfigRuns_append_normal hrun_r p.runs)
          rw [Machines.Calls.latest_append, ← linkConfigRuns_clock_eq_latest hrun_r, inv_r.clock_eq] at h1
          exact h1.symm
        have logTime := Machines.Calls.latest_le_of_at (r := linkConfigRfc c₀) (linkConfig_at_of_normal_time_eq p.time_ok)
        rcases logTime with bounded | hempty
        · omega
        · rw [hempty] at endTime; exact endTime.symm.trans (Nat.max_zero _)
      exact ⟨final, data, log, post, emitted, by change data.val.length = MIN_FRAME.val; rw [frameLength]; exact p.out_len, p.runs,
        p.below_out, p.above_out, p.up_out, p.down_frame,
        fun e m => by simpa only [atNow] using p.time_ok e m, p.inv,
        solicitAtInv_of_rsFields (congrArg rsFields p.nd_eq) sol_r, clock',
        fun hcl => by rw [atNow] at hcl ⊢; exact p.clean hcl, p.no_dad_frames,
        fun prior => ⟨p.table_held (prior.1.read hrun_r), p.requests_recorded (prior.2.read hrun_r)⟩⟩)
  intro next cs crossed mid history after finish kept prior
  obtain ⟨table, requests⟩ := finish.arp_record (kept prior).1 (kept prior).2
  exact ⟨table, ⟨_, finish.body.runs, requests⟩⟩

/-- `MeetsRfc.prepare` for `LinkConfigRel c₀`. -/
theorem linkConfigRel_prepare_spec {c₀ : _root_.Link.Calls.Config}
    (hdeps : ∀ c : _root_.Link.Calls.Config, TopDeps c)
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (hrel : LinkConfigRel c₀ s l h) :
    ∃ o s' es, linkLayer.prepare s now = ok (o, s') ∧
      LinkConfigRel c₀ s' (l ++ es) h ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      (∀ hd, o = some hd →
        hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', linkLayer.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            LinkConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
              ((linkConfigRfc c₀).clock (l ++ es) now)
              ((linkConfigRfc c₀).clock (l ++ es) now) ∧
            ∀ e ∈ es', ¬ e.IsSetting) ∧
        (∀ f : fictionet_interface_datagrams.SendRefusal,
          ∃ s'' es', linkLayer.unsent s' now f = ok s'' ∧
            LinkConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
              ((linkConfigRfc c₀).clock (l ++ es) now)
              ((linkConfigRfc c₀).clock (l ++ es) now) ∧
            ∀ e ∈ es', ¬ e.IsSetting) ∧
        (∃ s'' es', linkLayer.deferred s' now = ok s'' ∧
          Machines.Calls.DeferredThen (linkConfigRfc c₀) linkReading (LinkConfigRel c₀) s'' (l ++ es) es' h
            hd.requested now ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
            ((linkConfigRfc c₀).clock (l ++ es) now)
            ((linkConfigRfc c₀).clock (l ++ es) now) ∧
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
  let c := effectiveConfig c₀ cs
  let deps := hdeps c
  have inv : StateInv c s cs.state := body.inv
  have hsol : SolicitAtInv s := body.solicit_at
  have hcap : ResolutionCapacity s := body.cap_fresh.1
  have hquiet : Quiet c s cs.state := body.quiet
  have hclk := linkConfig_clock_eq_max body.runs inv now
  let now1 : U64 := if Machines.callNow now > s.now then Machines.callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hnow_le_now1 : min now.val (U64.max - 1) ≤ now1.val := by rw [hnow1_val]; exact le_max_right _ _
  -- Step 1: tick to `now1`
  obtain ⟨m_tick, hm_tick⟩ := _root_.Link.Calls.exists_missedAt c cs.state.nd now1.val
  let q1 : _root_.Link.Calls.State := { cs.state.at now1.val with nd := { cs.state.nd with missedDeadline := m_tick } }
  have hstep1 : _root_.Link.Calls.Step c cs.state (.tick now1.val) q1 :=
    ⟨by rw [inv.clock_eq]; exact hle, m_tick, hm_tick, rfl⟩
  have hrun1 : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c) [.tick now1.val] q1 :=
    runs_single hstep1
  have inv1 : StateInv c s1 q1 :=
    (inv.tick now1 hle).with_missedDeadline m_tick (fun hm => hm_tick.mpr (Or.inl hm))
  have hsol1 : SolicitAtInv s1 := solicitAtInv_tick hsol now1
  have hclean1 : CleanAt c s cs.state (max s.now.val (min now.val (U64.max - 1))) → CleanAt c s1 q1 now1.val := by
    intro hcl; rw [← hnow1_val] at hcl
    have hcl_t := cleanAt_tick inv hle hcl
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
  -- Step 2: optional `timers`
  obtain ⟨s2, es2, q2, htm, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hsol2, hclean2, hs2_now⟩ :
      ∃ s2 es2 q2,
        LinkEffect.PrepareTimers Mem s1 s2 ∧
        Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es2 q2 ∧
        es2.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        es2.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        es2.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        es2.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
        (∀ e ∈ es2, (_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some now1.val) ∧
        StateInv c s2 q2 ∧ SolicitAtInv s2 ∧
        (CleanAt c s1 q1 now1.val → CleanAt c s2 q2 now1.val) ∧
        s2.now = now1 := by
    by_cases hge : s1.now >= s1.due
    · obtain ⟨s2, es2, q2, htm, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hcl2, hs2n, -⟩ := deps.timers_spec inv1 hge
      exact ⟨s2, es2, q2, .due hge htm, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, (timers_now_solicit htm).2 hsol1, hcl2, hs2n⟩
    · exact ⟨s1, [], q1, .early hge, .nil rfl, rfl, rfl, rfl, rfl, by simp, inv1, hsol1, id, rfl⟩
  -- Step 3: optional `prune_owed`
  obtain ⟨s3, es3, q3, hpr, hrun3, hb3, ha3, hu3, hd3, ht3, inv3, hsol3, hclean3, hs3_now, hpruned3, hnd_max_due3⟩ :
      ∃ s3 es3 q3,
        LinkEffect.PreparePrune Mem s2 s1.now s3 ∧
        Machines.Rfc.Runs (fun x => x = q2) (_root_.Link.Calls.Step c) es3 q3 ∧
        es3.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        es3.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        es3.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        es3.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
        (∀ e ∈ es3, (_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some now1.val) ∧
        StateInv c s3 q3 ∧ SolicitAtInv s3 ∧
        (CleanAt c s2 q2 now1.val → CleanAt c s3 q3 now1.val) ∧
        s3.now = now1 ∧
        (∀ out, Owed.Nd out ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 →
          (∀ t0 : U64, out.anycast_at = .At t0 →
            s3.now.val ≤ t0.val + 1000 ∨ LinkEffect.deferredBefore s3 s3.now = true) ∧
          (_root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
            ∀ en mac, q3.nd.cache (ip6Of out.destination) = some en →
              en.reach ≠ .incomplete → en.linkAddr = some mac → macOf out.to = mac)) ∧
        (s3.due.val ≤ s3.now.val → discovery.Link.next_due Mem s3 = ok core.num.U64.MAX →
          s3.owed_len.val = 0 ∨ s3.due = core.num.U64.MAX) := by
    by_cases hpos_o : s2.owed_len > 0#usize
    · have hs2_n : s1.now = s2.now := hs2_now.symm; rw [hs2_n]
      obtain ⟨s3, es3, q3, hpr, hrun3, hb3, ha3, hu3, hd3, ht3, inv3, hcl3, hs3n, -, -, -, -, -, -, hpr_post⟩ :=
        deps.prune_owed_spec inv2
      exact ⟨s3, es3, q3, .owed hpos_o hpr, hrun3, hb3, ha3, hu3, hd3, by simpa [hs2_now] using ht3,
        inv3, (prune_owed_now_solicit hpr).2 hsol2, by simpa [hs2_now] using hcl3, hs3n.trans hs2_now,
        hpr_post, fun hge_d hnd_max => Or.inr (prune_owed_due_max_of_next_due_max inv2 hpr hge_d hnd_max)⟩
    · have hlen0 : s2.owed_len.val = 0 := by have : ¬ (0 < s2.owed_len.val) := fun h => hpos_o (by scalar_tac); omega
      refine ⟨s2, [], q2, .empty hpos_o, .nil rfl, rfl, rfl, rfl, rfl, by simp, inv2, hsol2, id, hs2_now, ?_, fun _ _ => Or.inl hlen0⟩
      intro out hm; rw [hlen0, ringElems_zero] at hm; cases hm
  have fresh3 : ∀ out ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 →
        s3.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s3 s3.now = true := by
    intro out hout t0 hat
    obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp hout
    cases o with
    | Arp _ => cases he
    | Nd m =>
      cases he
      rcases (hpruned3 out ho).1 t0 hat with h1 | h1
      · exact Or.inl (by omega)
      · exact Or.inr h1
  let es13 := .tick now1.val :: (es2 ++ es3)
  have hrun13 : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c) es13 q3 :=
    runs_append hrun1 (runs_append hrun2 hrun3)
  have hb13 : es13.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below = [] := by
    dsimp only [c] at hb2 hb3
    simp only [es13, List.flatMap_cons, List.flatMap_append, hb2, hb3, List.append_nil]; rfl
  have ha13 : es13.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above = [] := by
    dsimp only [c] at ha2 ha3
    simp only [es13, List.flatMap_cons, List.flatMap_append, ha2, ha3, List.append_nil]; rfl
  have hu13 : es13.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up = [] := by
    dsimp only [c] at hu2 hu3
    simp only [es13, List.flatMap_cons, List.flatMap_append, hu2, hu3, List.append_nil]; rfl
  have hd13 : es13.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down = [] := by
    dsimp only [c] at hd2 hd3
    simp only [es13, List.flatMap_cons, List.flatMap_append, hd2, hd3, List.append_nil]; rfl
  have ht13 : ∀ e ∈ es13, (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = none ∨
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = some (max s.now.val (min now.val (U64.max - 1))) := by
    intro e he; simp only [es13, List.mem_cons, List.mem_append] at he
    rcases he with rfl | h2 | h3
    · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
    · simpa [hnow1_val] using ht2 e h2
    · simpa [hnow1_val] using ht3 e h3
  have hclean13 : CleanAt c s cs.state (max s.now.val (min now.val (U64.max - 1))) →
      CleanAt c s3 q3 (max s.now.val (min now.val (U64.max - 1))) :=
    fun hcl => by rw [← hnow1_val]; exact hclean3 (hclean2 (hclean1 hcl))
  have hclk3 : q3.arp.clock = max s.now.val (min now.val (U64.max - 1)) := by rw [inv3.clock_eq, hs3_now, hnow1_val]
  have appendArp : ∀ {arpEvents : List _root_.Link.Calls.Ev},
      (∀ e ∈ arpEvents, LinkSilentAt (effectiveConfig c₀ cs) (max s.now.val (min now.val (U64.max - 1))) e) →
      ((es13 ++ arpEvents).flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below = [] ∧
        (es13 ++ arpEvents).flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above = [] ∧
        (es13 ++ arpEvents).flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up = [] ∧
        (es13 ++ arpEvents).flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down = [] ∧
        ∀ e ∈ es13 ++ arpEvents, (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = none ∨
          (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = some (max s.now.val (min now.val (U64.max - 1)))) := by
    intro arpEvents quiet
    refine ⟨?_, ?_, ?_, ?_, fun e m => (List.mem_append.mp m).elim (ht13 e) (fun h => (quiet e h).time_eq)⟩
    · rw [List.flatMap_append, hb13, List.flatMap_eq_nil_iff.mpr (fun e f => (quiet e f).below_nil), List.nil_append]
    · rw [List.flatMap_append, ha13, List.flatMap_eq_nil_iff.mpr (fun e f => (quiet e f).above_nil), List.nil_append]
    · rw [List.flatMap_append, hu13, List.flatMap_eq_nil_iff.mpr (fun e f => (quiet e f).up_nil), List.nil_append]
    · rw [List.flatMap_append, hd13, List.flatMap_eq_nil_iff.mpr (fun e f => (quiet e f).down_nil), List.nil_append]
  have arpClean : ∀ {before after : ArrayLink} {qAfter : _root_.Link.Calls.State},
      before.now = now1 → after.now = now1 → ArpPreservesNdAt c before.now q3 qAfter → StateInv c after qAfter →
      CleanAt c s cs.state (max s.now.val (min now.val (U64.max - 1))) →
      CleanAt c after qAfter (max s.now.val (min now.val (U64.max - 1))) := by
    intro before after qAfter beforeClock afterClock stable valid clean
    have input := hclean13 clean
    have beforeTime : before.now.val = max s.now.val (min now.val (U64.max - 1)) := by rw [beforeClock, hnow1_val]
    have frame := stable input.1 (by rw [beforeTime]; exact input.2.1)
    exact cleanAt_of_not_overdue valid (by rw [afterClock, hnow1_val])
      (by rw [frame]; exact input.1) (by rw [frame]; exact input.2.1)
  have hfinish_none : ∀ {s' : ArrayLink} {q' : _root_.Link.Calls.State} {arpEvents : List _root_.Link.Calls.Ev}
      (inv' : StateInv c s' q') (hsol' : SolicitAtInv s')
      (hclk' : q'.arp.clock = max s.now.val (min now.val (U64.max - 1)))
      (hs'_now : s'.now = now1)
      (hclean' : CleanAt c s cs.state (max s.now.val (min now.val (U64.max - 1))) →
        CleanAt c s' q' (max s.now.val (min now.val (U64.max - 1))))
      (hprep_eq : linkLayer.prepare s now = ok (none, s'))
      (arpRun : Machines.Rfc.Runs (fun x => x = q3) (_root_.Link.Calls.Step c) arpEvents q')
      (quiet : ∀ e ∈ arpEvents, LinkSilentAt c (max s.now.val (min now.val (U64.max - 1))) e),
      ∃ o s_out es_out, linkLayer.prepare s now = ok (o, s_out) ∧
        LinkConfigRel c₀ s_out (l ++ es_out) h ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es_out ∧
        (∀ hd, o = some hd →
          hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧ hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) l es_out
            ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
          (∀ out : Slice U8, out.length = hd.len.val →
            ∃ s'' out' es', linkLayer.emit s_out now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
              LinkConfigRel c₀ s'' (l ++ es_out ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
              (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es_out) now) es' ∧
              Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es_out) es'
                ((linkConfigRfc c₀).clock (l ++ es_out) now) ((linkConfigRfc c₀).clock (l ++ es_out) now) ∧
              ∀ e ∈ es', ¬ e.IsSetting) ∧
          (∀ f : fictionet_interface_datagrams.SendRefusal,
            ∃ s'' es', linkLayer.unsent s_out now f = ok s'' ∧
              LinkConfigRel c₀ s'' (l ++ es_out ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
              (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es_out) now) es' ∧
              Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es_out) es'
                ((linkConfigRfc c₀).clock (l ++ es_out) now) ((linkConfigRfc c₀).clock (l ++ es_out) now) ∧
              ∀ e ∈ es', ¬ e.IsSetting) ∧
          (∃ s'' es', linkLayer.deferred s_out now = ok s'' ∧
            Machines.Calls.DeferredThen (linkConfigRfc c₀) linkReading (LinkConfigRel c₀) s'' (l ++ es_out) es' h
              hd.requested now ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es_out) now) es' ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es_out) es'
              ((linkConfigRfc c₀).clock (l ++ es_out) now) ((linkConfigRfc c₀).clock (l ++ es_out) now) ∧
            ∀ e ∈ es', ¬ e.IsSetting)) ∧
        (o = none →
          Machines.Calls.OnTime (linkConfigRfc c₀) l es_out
            ((linkConfigRfc c₀).clock l now + 1) ((linkConfigRfc c₀).clock l now) ∧
          ((∃ s'', linkTakes.pull s_out now = ok (.Nothing, s'')) →
            (∀ w : U64, linkLayer.wake s_out = ok w → (linkConfigRfc c₀).clock l now < w.val →
              ¬ (linkConfigRfc c₀).Due (l ++ es_out) ((linkConfigRfc c₀).clock l now)) ∧
            ∀ w : U64, linkLayer.wake s_out = ok w → w.val = U64.max →
              (linkConfigRfc c₀).Recoverable (l ++ es_out) ((linkConfigRfc c₀).latest (l ++ es_out)) →
              (linkConfigRfc c₀).Finished (l ++ es_out))) ∧
        ∀ e ∈ es_out, ¬ e.IsSetting := by
    intro s' q' arpEvents inv' hsol' hclk' hs'_now hclean' hprep_eq arpRun quiet
    obtain ⟨below, above, up, down, times⟩ := appendArp quiet
    obtain ⟨es_all, qf, fpost⟩ :=
      finish_linkConfigRel body (runs_append hrun13 arpRun) (now := now) (xs := [])
        (by simpa [Machines.Calls.tookBelow] using below)
        (by simpa [Machines.Calls.tookAbove] using above)
        (by simp [Machines.Calls.ups, up]) (by simp [Machines.Calls.downs, down])
        times inv' hsol' (LinkLayerWakeProgress.prepare_preserves_resolution_capacity inv hcap hprep_eq)
        hclk' hclean'
    refine ⟨none, s', es_all.map LinkConfigEv.normal, hprep_eq, by simpa using fpost.rel, fpost.at_time,
      (fun _ hc => by cases hc), (fun _ => ⟨?_, fun _ => ⟨fun w hw later => ?_, ?_⟩⟩), linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp) (by simp)⟩
    · rw [hclk]
      apply linkConfig_onTime_of_cleanAt body.runs fpost.runs inv fpost.inv hquiet (le_max_left _ _)
        (by rw [fpost.inv.clock_eq, hs'_now, hnow1_val]; omega)
      intro hcl
      have hcl_now := fpost.clean hcl
      rw [← hnow1_val, ← hs'_now] at hcl_now ⊢
      exact deps.prepare_none_not_overdue now inv hcap fpost.inv hprep_eq fpost.late hcl_now
    · have clock : (linkConfigRfc c₀).clock l now = s'.now.val := by rw [hclk, hs'_now, hnow1_val]
      rw [clock] at later ⊢
      exact linkConfig_not_due_before_wake (linkConfigRuns_append_normal body.runs fpost.runs) fpost.inv hsol' hw later
    · intro w hw hw_max hrec
      exact linkConfigRel_quiescent_finished fpost.inv (linkConfigRuns_append_normal body.runs fpost.runs)
        hw hw_max fpost.table_fresh hrec
  let arpParts {emission : ArrayLink} {events : List LinkConfigEv}
      (rel : LinkConfigRel c₀ emission (l ++ events) h)
      (clock : emission.now = now1) (ready : emission.owed_len = 0#usize)
      (noNd : discovery.Link.nd_ready_len Mem emission emission.now = ok 0#usize)
      (recheck : Link.request_header Mem emission = ok (some ⟨MIN_FRAME, (), 0#usize⟩, emission))
      (index : Usize) (wanted : Link.wanted Mem emission emission.now = ok index)
      (within : index.val < 8) := by
    have heldClock : min now.val (U64.max - 1) ≤ emission.now.val := by rw [clock]; exact hnow_le_now1
    exact linkConfig_arp_request_emit_unsent rel heldClock ready noNd recheck index wanted within
  -- Step 4: settle and branch on deferral, `owed_len`, `due`, `arp_due`
  have settle : LinkEffect.PrepareSettle Mem s now s1 s2 s3 :=
    { advance := advance_spec s now, timers := htm, prune := hpr }
  have hns3 := deps.prepare_ns_ready inv hcap settle
  have hsq3 := deps.prepare_settled inv hcap settle
  by_cases hheld : LinkEffect.deferredAt s3.deferred s3.now = true
  · have same : ∀ (tail : LinkEffect.PrepareHeld Mem s1.now s3 s3), _ := fun tail =>
      hfinish_none inv3 hsol3 hclk3 hs3_now hclean13
        ((LinkEffect.prepare_effect Mem s now _ _).mpr (.held settle hheld tail)) (.nil rfl) (fun _ hmem => nomatch hmem)
    by_cases hreq_eq : s3.owed_len = 0#usize
    · by_cases hge_due : s1.now >= s3.due
      · obtain ⟨len, _, _, _, _, ndp⟩ := LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
        by_cases hlen_pos : len > 0#usize
        · exact same (.nd hreq_eq hge_due ndp.len_run hlen_pos)
        · obtain ⟨d, hd_ok, hd_bound, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
          exact hfinish_none (inv3.with_due hd_bound) hsol3 hclk3 hs3_now hclean13
            ((LinkEffect.prepare_effect Mem s now _ _).mpr (.held settle hheld (.due hreq_eq hge_due ndp.len_run hlen_pos hd_ok)))
            (.nil rfl) (fun _ hmem => nomatch hmem)
      · exact same (.idle hreq_eq hge_due)
    · exact same (.owed hreq_eq)
  have hdef : LinkEffect.deferredAt s3.deferred s3.now = false := by simpa using hheld
  have hadv3 : Link.advance Mem s3 now = ok s3 := by
    rw [advance_spec]
    have hnot : ¬ (Machines.callNow now > s3.now) := fun h => by
      have hlt : s3.now.val < (Machines.callNow now).val := h; rw [hs3_now, Machines.callNow_val] at hlt; omega
    simp only [hnot, ↓reduceIte]
  by_cases hreq_eq : s3.owed_len = 0#usize
  · by_cases hge_due : s1.now >= s3.due
    · obtain ⟨len, _, _, _, _, ndp⟩ := LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
      have hlen_ok := ndp.len_run; have hlen_le86 := ndp.len_le
      by_cases hlen_pos : len > 0#usize
      · have hprep_prefix : linkLayer.prepare s now = ok (some { len, requested := (), least := 0#usize }, s3) :=
          (LinkEffect.prepare_effect Mem s now _ _).mpr (.nd settle hdef hreq_eq hge_due hlen_ok hlen_pos)
        let hd_nd : fictionet_core.layer.Header fictionet_interface_frames.Device := { len, requested := (), least := 0#usize }
        obtain ⟨es_all, _, fpost⟩ :=
          finish_linkConfigRel body hrun13 (now := now) (xs := [])
            (by simpa [Machines.Calls.tookBelow] using hb13) (by simpa [Machines.Calls.tookAbove] using ha13)
            (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, hu13])
            (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, hd13])
            ht13 inv3 hsol3 (LinkLayerWakeProgress.prepare_preserves_resolution_capacity inv hcap hprep_prefix) hclk3 hclean13
        have hrel_h : LinkConfigRel c₀ s3 (l ++ es_all.map LinkConfigEv.normal) h := by simpa using fpost.rel
        refine ⟨some hd_nd, s3, es_all.map LinkConfigEv.normal, hprep_prefix, hrel_h, fpost.at_time, ?_, (fun hc => by cases hc), linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp) (by simp)⟩
        intro hd' hhd; cases hhd
        have hlen_s3 : discovery.Link.nd_ready_len Mem s3 s3.now = ok len := by rw [hs3_now]; exact hlen_ok
        have hnow_le3 : min now.val (U64.max - 1) ≤ s3.now.val := by rw [hs3_now]; exact hnow_le_now1
        have h1280 : 1280 ≤ c₀.station.deviceMtu := by
          change 1280 ≤ c.station.deviceMtu; rw [inv3.station_device_mtu_eq]; exact inv3.device_mtu_bounds.1
        by_cases hdr : ∃ dad, discovery.Link.ready_dad Mem s3 s3.now = ok dad ∧ dad.val < s3.nd.own_len.val
        · obtain ⟨dad, hdad, hdlt⟩ := hdr
          obtain ⟨hemit_part, hunsent_part⟩ := linkConfig_a1_dad_parts hrel_h hadv3 hreq_eq hlen_s3 hlen_pos hnow_le3 hdad hdlt
          exact ⟨by dsimp only [hd_nd]; omega, by dsimp only [hd_nd]; omega, fpost.on_time, hemit_part, hunsent_part,
            linkConfig_deferred_keeps _ (prepare_now_ge hprep_prefix) hrel_h
              (by rw [owedNds_len_zero hreq_eq]; intro _ hm; cases hm) hns3 hsq3⟩
        obtain ⟨hemit_part, hunsent_part⟩ := linkConfig_build_emit_unsent hd_nd hrel_h (by dsimp only [hd_nd]; omega)
          (fun f s_scr back hscr s'' out' hemit => by
            obtain ⟨dad, rdp⟩ := LinkLayerNdWire.ready_dad_spec s3 s3.now inv3.own_len_le
            have hnlt : ¬ (dad < s3.nd.own_len) := fun h => hdr ⟨dad, rdp.run, h⟩
            change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s3 now f = _
            unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
            rw [hadv3, Std.bind_ok, ite_eq_left hreq_eq, rdp.run, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnlt)]
            unfold Link.drop_unsent
            rw [ite_eq_left hreq_eq, hlen_s3, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hlen_pos)]
            have hle_scr : len ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
              have : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by simp [Slice.len, Array.val_to_slice, Array.repeat_val]
              scalar_tac
            simp only [lift, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hle_scr)]
            rw [hscr, Std.bind_ok]
            simp only [uncurry_apply_pair]
            have hemit_now : linkLayer.emit s3 s3.now s_scr = ok (s'', out') := by rw [emit_eq_at_now s3 now hnow_le3]; exact hemit
            change (do let (self2, _) ← linkLayer.emit s3 s3.now s_scr; ok self2) = ok s''
            rw [hemit_now, Std.bind_ok]; rfl)
          (fun _ _ inv_r hsol_r _ out hout_len => by
            obtain ⟨s'', out', es_w, q'', p⟩ :=
              a1_emit_core inv_r hsol_r hadv3 hreq_eq hlen_s3 hlen_pos (Nat.max_eq_left hnow_le3) out hout_len
            exact ⟨s'', out', es_w, q'', p.run, p.out_len, p.runs, p.below_nil, p.above_nil, p.up_nil,
              p.down_eq, p.time_ok, p.inv, p.solicit_inv, p.clock_eq, p.clean, p.frames_not_dad hdr⟩)
        exact ⟨by dsimp only [hd_nd]; omega, by dsimp only [hd_nd]; omega, fpost.on_time, hemit_part, hunsent_part,
          linkConfig_deferred_keeps _ (prepare_now_ge hprep_prefix) hrel_h
            (by rw [owedNds_len_zero hreq_eq]; intro _ hm; cases hm) hns3 hsq3⟩
      · obtain ⟨d, hd_ok, hd_bound, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
        let s3d : ArrayLink := { s3 with due := d }
        have inv3d : StateInv c s3d q3 := inv3.with_due hd_bound
        by_cases hlt_arp : s1.now < s3.arp_due
        · exact hfinish_none inv3d hsol3 hclk3 hs3_now hclean13
            ((LinkEffect.prepare_effect Mem s now _ _).mpr (.due settle hdef hreq_eq hge_due hlen_ok hlen_pos hd_ok (.quiet hlt_arp)))
            (.nil rfl) (by simp)
        · obtain ⟨o_r, s4, arpEvents, q4, rp⟩ := request_header_spec_with_nd inv3d
          have hprep_prefix : linkLayer.prepare s now = ok (o_r, s4) :=
            (LinkEffect.prepare_effect Mem s now _ _).mpr (.due settle hdef hreq_eq hge_due hlen_ok hlen_pos hd_ok (.request hlt_arp rp.run))
          have stateClock : s4.now = now1 := by rw [rp.frame, hs3_now]
          have invClock : q4.arp.clock = max s.now.val (min now.val (U64.max - 1)) := by rw [rp.inv.clock_eq, stateClock, hnow1_val]
          have hsol4 : SolicitAtInv s4 := by rw [rp.frame]; exact hsol3
          have quiet : ∀ e ∈ arpEvents, LinkSilentAt c (max s.now.val (min now.val (U64.max - 1))) e :=
            fun e f => by simpa only [s3d, hs3_now, hnow1_val] using rp.silent e f
          have clean := arpClean (before := s3d) hs3_now stateClock rp.nd_stable rp.inv
          cases o_r with
          | none => exact hfinish_none rp.inv hsol4 invClock stateClock clean hprep_prefix rp.runs quiet
          | some hd =>
            obtain ⟨rfl, index, wanted, within⟩ := rp.some_header hd rfl
            have repeated := (request_header_some_post inv3d rp.run).1
            obtain ⟨below, above, up, down, times⟩ := appendArp quiet
            obtain ⟨es_all, _, fpost⟩ :=
              finish_linkConfigRel body (runs_append hrun13 rp.runs) (now := now) (xs := [])
                (by simpa [Machines.Calls.tookBelow] using below) (by simpa [Machines.Calls.tookAbove] using above)
                (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, up])
                (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, down])
                times rp.inv hsol4 (LinkLayerWakeProgress.prepare_preserves_resolution_capacity inv hcap hprep_prefix) invClock clean
            have link : LinkConfigRel c₀ s4 (l ++ es_all.map LinkConfigEv.normal) h := by simpa using fpost.rel
            refine ⟨some ⟨MIN_FRAME, (), 0#usize⟩, s4, es_all.map LinkConfigEv.normal, hprep_prefix, link, fpost.at_time, ?_, (fun h => by cases h), linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp) (by simp)⟩
            intro hd' hhd; cases hhd
            have noNd : discovery.Link.nd_ready_len Mem s4 s4.now = ok 0#usize := by
              have original : discovery.Link.nd_ready_len Mem s3 s3.now = ok 0#usize := by
                rw [hs3_now, hlen_ok]; congr 1; apply UScalar.eq_of_val_eq
                have : ¬ (0#usize).val < len.val := hlen_pos; change ¬ 0 < len.val at this; change len.val = 0; omega
              rw [stateClock, ← hs3_now]
              exact nd_ready_len_zero_of_nd s3 s4 s3.now (by rw [rp.frame]) inv3.own_len_le original
            obtain ⟨emit, unsent⟩ := arpParts link stateClock (by rw [rp.frame]; exact hreq_eq) noNd repeated index wanted within
            have fits : MIN_FRAME.val ≤ max 60 (14 + c₀.station.deviceMtu) := by simp [MIN_FRAME]
            refine ⟨fits, fits, fpost.on_time, ?_, ?_,
              linkConfig_deferred_keeps _ (prepare_now_ge hprep_prefix) link
                (by rw [owedNds_len_zero (by rw [rp.frame]; exact hreq_eq)]; intro _ hm; cases hm)
                (by rw [rp.frame]; exact hns3) (by rw [rp.frame]; exact hsq3)⟩
            · intro out len
              obtain ⟨final, bytes, log, run, size, reached, time, onTime, ordinary, _⟩ := emit out len
              exact ⟨final, bytes, log, run, size, reached, time, onTime, ordinary⟩
            · intro refused
              obtain ⟨final, log, run, reached, time, onTime, ordinary, _⟩ := unsent refused
              exact ⟨final, log, run, reached, time, onTime, ordinary⟩
    · by_cases hlt_arp : s1.now < s3.arp_due
      · exact hfinish_none inv3 hsol3 hclk3 hs3_now hclean13
          ((LinkEffect.prepare_effect Mem s now _ _).mpr (.idle settle hdef hreq_eq hge_due (.quiet hlt_arp))) (.nil rfl) (by simp)
      · obtain ⟨o_r, s4, arpEvents, q4, rp⟩ := request_header_spec_with_nd inv3
        have hprep_prefix : linkLayer.prepare s now = ok (o_r, s4) :=
          (LinkEffect.prepare_effect Mem s now _ _).mpr (.idle settle hdef hreq_eq hge_due (.request hlt_arp rp.run))
        have stateClock : s4.now = now1 := by rw [rp.frame, hs3_now]
        have invClock : q4.arp.clock = max s.now.val (min now.val (U64.max - 1)) := by rw [rp.inv.clock_eq, stateClock, hnow1_val]
        have hsol4 : SolicitAtInv s4 := by rw [rp.frame]; exact hsol3
        have quiet : ∀ e ∈ arpEvents, LinkSilentAt c (max s.now.val (min now.val (U64.max - 1))) e :=
          fun e f => by simpa only [hs3_now, hnow1_val] using rp.silent e f
        have clean := arpClean (before := s3) hs3_now stateClock rp.nd_stable rp.inv
        cases o_r with
        | none => exact hfinish_none rp.inv hsol4 invClock stateClock clean hprep_prefix rp.runs quiet
        | some hd =>
          obtain ⟨rfl, index, wanted, within⟩ := rp.some_header hd rfl
          have repeated := (request_header_some_post inv3 rp.run).1
          obtain ⟨below, above, up, down, times⟩ := appendArp quiet
          obtain ⟨es_all, _, fpost⟩ :=
            finish_linkConfigRel body (runs_append hrun13 rp.runs) (now := now) (xs := [])
              (by simpa [Machines.Calls.tookBelow] using below) (by simpa [Machines.Calls.tookAbove] using above)
              (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, up])
              (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, down])
              times rp.inv hsol4 (LinkLayerWakeProgress.prepare_preserves_resolution_capacity inv hcap hprep_prefix) invClock clean
          have link : LinkConfigRel c₀ s4 (l ++ es_all.map LinkConfigEv.normal) h := by simpa using fpost.rel
          refine ⟨some ⟨MIN_FRAME, (), 0#usize⟩, s4, es_all.map LinkConfigEv.normal, hprep_prefix, link, fpost.at_time, ?_, (fun h => by cases h), linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp) (by simp)⟩
          intro hd' hhd; cases hhd
          have noNd : discovery.Link.nd_ready_len Mem s4 s4.now = ok 0#usize := by
            have original : discovery.Link.nd_ready_len Mem s3 s3.now = ok 0#usize := by
              have future : s3.now.val < s3.due.val := by rw [hs3_now]; exact Nat.lt_of_not_ge hge_due
              obtain ⟨length, _, _, _, _, ndp⟩ := LinkLayerNdWire.nd_ready_len_spec s3 s3.now inv3.own_len_le
              rw [ndp.len_run]; congr 1; apply UScalar.eq_of_val_eq
              exact nd_ready_len_zero_of_lt_due inv3 hsol3 future length ndp.len_run
            rw [stateClock, ← hs3_now]
            exact nd_ready_len_zero_of_nd s3 s4 s3.now (by rw [rp.frame]) inv3.own_len_le original
          obtain ⟨emit, unsent⟩ := arpParts link stateClock (by rw [rp.frame]; exact hreq_eq) noNd repeated index wanted within
          have fits : MIN_FRAME.val ≤ max 60 (14 + c₀.station.deviceMtu) := by simp [MIN_FRAME]
          refine ⟨fits, fits, fpost.on_time, ?_, ?_,
            linkConfig_deferred_keeps _ (prepare_now_ge hprep_prefix) link
              (by rw [owedNds_len_zero (by rw [rp.frame]; exact hreq_eq)]; intro _ hm; cases hm)
              (by rw [rp.frame]; exact hns3) (by rw [rp.frame]; exact hsq3)⟩
          · intro out len
            obtain ⟨final, bytes, log, run, size, reached, time, onTime, ordinary, _⟩ := emit out len
            exact ⟨final, bytes, log, run, size, reached, time, onTime, ordinary⟩
          · intro refused
            obtain ⟨final, log, run, reached, time, onTime, ordinary, _⟩ := unsent refused
            exact ⟨final, log, run, reached, time, onTime, ordinary⟩
  · have hready_lt : (0#usize).val < s3.owed_len.val := by
      have : s3.owed_len.val ≠ 0 := fun e => hreq_eq (UScalar.eq_of_val_eq e); change 0 < s3.owed_len.val; omega
    have hidx_lt : s3.owed_start.val < 8 := inv3.owed_start_lt
    have hidx_len : s3.owed_start.val < s3.owed.to_slice.length := by
      rw [Slice.length, Array.val_to_slice, s3.owed.property]; exact hidx_lt
    obtain ⟨item, hitem_ok, hitem_v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s3.owed.to_slice s3.owed_start hidx_len)
    obtain ⟨n_len, olp⟩ := LinkLayerNdWire.owed_len_of_spec item
    have hn_le : n_len.val ≤ max 60 (14 + c₀.station.deviceMtu) := by
      have h102 := olp.len_le
      have h1280 : 1280 ≤ c₀.station.deviceMtu := by
        change 1280 ≤ c.station.deviceMtu; rw [inv.station_device_mtu_eq]; exact inv.device_mtu_bounds.1
      omega
    have hprep_ow : linkLayer.prepare s now = ok (some { len := n_len, requested := (), least := 0#usize }, s3) :=
      (LinkEffect.prepare_effect Mem s now _ _).mpr (.owed settle hdef hreq_eq (mem_owed_ref s3.owed) hitem_ok olp.run)
    have hring_get : (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8)[0]? = some item := by
      unfold ringElems; rw [List.getElem?_map, List.getElem?_range (by simpa using hready_lt), Option.map_some]
      congr 1; rw [Nat.add_zero, Nat.mod_eq_of_lt hidx_lt, LinkStationSend.getD_eq _ _ _ (by rw [s3.owed.property]; exact hidx_lt)]
      simpa [Array.val_to_slice] using hitem_v.symm
    obtain ⟨es_all, _, fpost⟩ :=
      finish_linkConfigRel body hrun13 (now := now) (xs := [])
        (by simpa [Machines.Calls.tookBelow] using hb13) (by simpa [Machines.Calls.tookAbove] using ha13)
        (by simp [Machines.Calls.ups, List.filterMap, hu13]) (by simp [Machines.Calls.downs, List.filterMap, hd13])
        ht13 inv3 hsol3 (LinkLayerWakeProgress.prepare_preserves_resolution_capacity inv hcap hprep_ow) hclk3 hclean13
    have hrel_h : LinkConfigRel c₀ s3 (l ++ es_all.map LinkConfigEv.normal) h := by simpa using fpost.rel
    refine ⟨some { len := n_len, requested := (), least := 0#usize }, s3, es_all.map LinkConfigEv.normal, hprep_ow, hrel_h, fpost.at_time, ?_, (fun hc => by cases hc), linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp) (by simp)⟩
    intro hd' hhd; cases hhd
    have hn_le96 : n_len.val ≤ 96 := by
      cases hitem_case : item with
      | Arp arp => rw [olp.arp_len arp hitem_case]; simp [MIN_FRAME]
      | Nd out_nd =>
        have hmem_nd : Owed.Nd out_nd ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 :=
          List.mem_of_getElem? (by rwa [hitem_case] at hring_get)
        obtain ⟨_, live, -, -, hlive⟩ := inv3.owed_nd_rel
        obtain ⟨sol, -, hrel_nd⟩ := LinkLayerNdCore.list_forall2_mem_left hlive (List.mem_filterMap.mpr ⟨.Nd out_nd, hmem_nd, rfl⟩)
        obtain ⟨target, -, hhdr, -⟩ := hrel_nd.header_source
        have hn_ok := olp.run
        exact nd_na_len_le_96 out_nd n_len ⟨_, _, _, target, hhdr⟩ (by rwa [hitem_case] at hn_ok)
    obtain ⟨hemit_part, hunsent_part⟩ := linkConfig_build_emit_unsent { len := n_len, requested := (), least := 0#usize } hrel_h hn_le96
      (fun f s_scr back hscr s'' out' hemit => by
        change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s3 now f = _
        unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
        rw [hadv3, Std.bind_ok, ite_eq_right hreq_eq]
        unfold Link.drop_unsent
        rw [ite_eq_right hreq_eq, mem_owed_ref, Std.bind_ok]; dsimp only
        rw [hitem_ok, Std.bind_ok, olp.run, Std.bind_ok]
        have hle_scr : n_len ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
          have : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by simp [Slice.len, Array.val_to_slice, Array.repeat_val]
          scalar_tac
        simp only [lift, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hle_scr)]
        rw [hscr, Std.bind_ok]
        simp only [uncurry_apply_pair]
        have hemit_now : linkLayer.emit s3 s3.now s_scr = ok (s'', out') := by
          rw [emit_eq_at_now s3 now (by rw [hs3_now]; exact hnow_le_now1)]; exact hemit
        change (do let (self2, _) ← linkLayer.emit s3 s3.now s_scr; ok self2) = ok s''
        rw [hemit_now, Std.bind_ok]; rfl)
      (fun _ _ inv_r hsol_r _ out hout_len =>
        linkConfig_owed_emit_core inv_r hsol_r hadv3 hreq_eq hready_lt hring_get olp.arp_len olp.nd_len
          (fun out_nd hm => (hpruned3 out_nd hm).1) (by rw [hs3_now]; exact hnow_le_now1) out hout_len)
    exact ⟨hn_le, hn_le, fpost.on_time, hemit_part, hunsent_part,
      linkConfig_deferred_keeps _ (prepare_now_ge hprep_ow) hrel_h fresh3 hns3 hsq3⟩

#print axioms linkConfig_arp_request_emit_unsent

/-- The exact prepared Link and chosen log keep the reached ARP record. -/
theorem LinkConfigRel.prepare_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : ArrayLink} {now : U64} {offer : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    {start events : List LinkConfigEv} {crossed : LinkCrossed}
    (prior : LinkConfigRel c₀ before start crossed)
    (returned : LinkConfigRel c₀ after (start ++ events) crossed)
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (ran : linkLayer.prepare before now = ok (offer, after)) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) := by
  obtain ⟨cs, here⟩ := prior
  obtain ⟨next, there⟩ := returned
  have kept := here.kept
  have keptAfter := there.kept
  rw [linkReading_eq_core] at kept keptAfter
  refine arp_record_of_no_frame (tail := []) kept (by simpa only [List.append_nil] using keptAfter)
    normal (by simp) ?_ ?_ record
  · intro old out oldRun outRun entry member earlier held
    rw [(linkConfigRuns_agree oldRun here.runs).2.arp_eq] at earlier
    rw [(linkConfigRuns_agree outRun there.runs).2.arp_eq] at member
    have fresh := there.cap_fresh.2 entry member
    have bound : after.now.val < entry.2 + before.keep_ms.val := by
      rw [← here.inv.station_timeout, ← there.inv.clock_eq]
      exact fresh
    exact (prepare_keeps_arp_rows (q := cs.state) ran).1 entry
      (here.inv.arp_entry_held_at earlier held bound within)
  · intro old _ _ _ asked known row member at_ stamp
    exact asked ((prepare_keeps_arp_rows (q := old.state) ran).2 known row member at_ stamp)

#print axioms LinkConfigRel.prepare_arp_record

end LinkLayerForm
