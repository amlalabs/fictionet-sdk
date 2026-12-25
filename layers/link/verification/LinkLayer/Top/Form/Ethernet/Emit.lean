import LinkLayer.Effect.Entry
import LinkLayer.Top.Form.PacketsUp
import LinkLayer.Top.Form.EventSetting
import LinkLayer.Top.Deps.Deferred
import LinkLayer.Top.Form.Ethernet.Recover

/-! # `emit`, `unsent` and `deferred` on Ethernet with IPv6 -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerForm

/-- `deferred` on `LinkConfigRel c₀`: marks the link at its current clock and
records the single `.normal (.deferred N)` event satisfying `DeferredThen`. -/
theorem linkConfig_deferred_keeps {c₀ : _root_.Link.Calls.Config}
    {s' : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed} {now : U64}
    (rq : fictionet_interface_frames.Device)
    (hle : min now.val (U64.max - 1) ≤ s'.now.val)
    (hrel : LinkConfigRel c₀ s' l h)
    (hfresh : ∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 →
        s'.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s' s'.now = true)
    (hns : ∀ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
      (∃ asrc, nd.Nd.assigned_source Mem s'.nd = ok asrc ∧ asrc ≠ 0#u128) ∨
      s'.now.val < whenReady n.ns_spaced_from s'.nd.retrans_ms.val)
    (hsq : LinkLayerWakeProgress.SettledQuiet s') :
    ∃ s'' es', linkLayer.deferred s' now = ok s'' ∧
      Machines.Calls.DeferredThen (linkConfigRfc c₀) linkReading (LinkConfigRel c₀) s'' l es' h rq now ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es' ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es'
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      ∀ e ∈ es', ¬ e.IsSetting := by
  classical
  obtain ⟨cs, body⟩ := hrel
  let c := effectiveConfig c₀ cs
  have inv : StateInv c s' cs.state := body.inv
  have hnot : ¬ (Machines.callNow now > s'.now) := by
    intro hgt; have hlt : s'.now.val < (Machines.callNow now).val := hgt
    rw [Machines.callNow_val] at hlt; omega
  have hadv : LinkEffect.advancedLink s' now = s' := by
    simp only [LinkEffect.advancedLink, LinkEffect.advancedNow, hnot, ↓reduceIte]
  have hclk : (linkConfigRfc c₀).clock l now = s'.now.val := by
    rw [linkConfig_clock_eq_max body.runs inv now]; omega
  let N := s'.now.val
  let src : Bool := decide (∃ a, cs.state.nd.assigned a = true)
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c cs.state.nd N
  have hat : cs.state.at N = cs.state := by
    show ({ cs.state with arp := { cs.state.arp with clock := s'.now.val } } : _root_.Link.Calls.State) = cs.state
    rw [← inv.clock_eq]
  let q'' : _root_.Link.Calls.State := { cs.state with nd := { cs.state.nd.withDeferral N src with missedDeadline := m } }
  have hstep : _root_.Link.Calls.Step c cs.state (.deferred N) q'' :=
    ⟨le_of_eq inv.clock_eq, m, hm, src, by simp [src], by rw [hat]⟩
  have inv'' : StateInv c (LinkEffect.markDeferred s') q'' :=
    inv.markDeferred src m hm.mpr hfresh
  have hkept'' := linkConfigKept_extend_normal body.runs (runs_single hstep) body.kept
    (xs := [.deferred (Machines.callTime now)])
    (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading])
    (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
  have hnod_iff : q''.nd.Overdue c N ↔ cs.state.nd.Overdue c N := overdue_withDeferral c cs.state.nd N src m
  have quiet'' : Quiet c (LinkEffect.markDeferred s') q'' := by
    intro _ hm'' hod
    have : m = true := hm.mpr (Or.inr (hnod_iff.mp hod))
    change m = false at hm''; rw [this] at hm''; cases hm''
  have late'' : NsLate (LinkEffect.markDeferred s') q'' := by
    intro hd p hp
    change (if s'.now.val = s'.now.val then some src else cs.state.nd.deferrals s'.now.val) = some false at hd
    simp only [↓reduceIte, Option.some.injEq] at hd
    have hnoa : ¬ ∃ a, cs.state.nd.assigned a = true := fun h => by simp [src, h] at hd
    exact nsDue_of_native inv hnoa hns p hp
  have qnext'' : QuietNext c (LinkEffect.markDeferred s') q'' := fun hsome =>
    LinkLayerWakeProgress.not_overdue_next_of_held inv'' late'' hsome hsq
  have hrel'' : LinkConfigRel c₀ (LinkEffect.markDeferred s') (l ++ [.normal (.deferred N)])
      (h ++ [.deferred (Machines.callTime now)]) :=
    ⟨{ cs with state := q'' },
      { runs := linkConfigRuns_append_normal body.runs (runs_single hstep)
        kept := hkept'', typed := body.typed.event, inv := inv'', solicit_at := body.solicit_at,
        cap_fresh := ⟨body.cap_fresh.1.frame rfl rfl (le_refl _), body.cap_fresh.2⟩,
        quiet := quiet'', ns_late := late'', quiet_next := qnext'' }⟩
  refine ⟨LinkEffect.markDeferred s', [.normal (.deferred N)], ?_,
    ⟨hrel'', Or.inr ⟨.normal (.deferred N), rfl, ⟨N, rfl⟩, by rw [hclk]; rfl, ?_⟩⟩,
    linkConfig_at_of_normal_time_eq (cs := cs) (es := [.deferred N]) (fun e he => by
      simp only [List.mem_singleton] at he; subst he; exact Or.inr (by rw [hclk]; rfl)), ?_, by simp⟩
  · change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred Mem s' now = _
    rw [LinkEffect.deferred_eq, hadv]
  · intro e hw
    cases e with
    | normal e' =>
      cases e' <;> simp only [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hw <;>
        exact ⟨by simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          fun o ho => by
            simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ho
            subst ho; exact asks_frame rq _⟩
    | directAddress4 _ | directSetIpv4Broadcasts _ | directRequest6 _ _ _ _
    | directSetAddress _ | directLearn4 _ _ _ => cases hw
  · rw [hclk]
    apply linkConfig_onTime_of_cleanAt (t := s'.now.val) (t' := s'.now.val) body.runs (runs_single hstep)
      inv inv'' body.quiet (le_refl _) (le_of_eq inv.clock_eq)
    intro hcl
    obtain ⟨hnm, hnod, live, hperm, hlive⟩ := hcl
    have hm_f : m = false := by
      cases hmb : m
      · rfl
      · rcases hm.mp hmb with h1 | h1
        · rw [hnm] at h1; cases h1
        · exact absurd h1 hnod
    refine ⟨hm_f, fun hod => hnod (hnod_iff.mp hod), live, hperm, ?_⟩
    exact hlive.imp fun _ _ h => by
      simpa [q'', NdNaRel, _root_.Link.Calls.NdState.assigned, _root_.Link.Calls.NdState.withDeferral,
        LinkEffect.markDeferred] using h

/-- Emit and unsent branches for a ready DAD solicitation under `LinkConfigRel c₀`. -/
theorem linkConfig_a1_dad_parts {c₀ : _root_.Link.Calls.Config}
    {s3 : ArrayLink} {l es_all : List LinkConfigEv} {h : LinkCrossed}
    {now : U64} {len dad : Usize}
    (hrel_h : LinkConfigRel c₀ s3 (l ++ es_all) h)
    (hadv3 : Link.advance Mem s3 now = ok s3)
    (hreq_eq : s3.owed_len = 0#usize)
    (hlen_s3 : discovery.Link.nd_ready_len Mem s3 s3.now = ok len) (hlen_pos : len > 0#usize)
    (hnow_le : min now.val (U64.max - 1) ≤ s3.now.val)
    (hdad : discovery.Link.ready_dad Mem s3 s3.now = ok dad) (hdlt : dad.val < s3.nd.own_len.val) :
    (∀ out : Slice U8, out.length = len.val →
      ∃ s'' out' es', linkLayer.emit s3 now out = ok (s'', out') ∧ out'.length = len.val ∧
        LinkConfigRel c₀ s'' (l ++ es_all ++ es') (h ++ [Machines.Calls.Ev.down (.unit () out'.val)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es_all) es'
          ((linkConfigRfc c₀).clock (l ++ es_all) now)
          ((linkConfigRfc c₀).clock (l ++ es_all) now) ∧
        ∀ e ∈ es', ¬ e.IsSetting) ∧
    (∀ f : fictionet_interface_datagrams.SendRefusal,
      ∃ s'' es', linkLayer.unsent s3 now f = ok s'' ∧
        LinkConfigRel c₀ s'' (l ++ es_all ++ es')
          (h ++ [Machines.Calls.Ev.down (.request ()), Machines.Calls.Ev.unsent f]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es_all) es'
          ((linkConfigRfc c₀).clock (l ++ es_all) now)
          ((linkConfigRfc c₀).clock (l ++ es_all) now) ∧
        ∀ e ∈ es', ¬ e.IsSetting) := by
  have hmax_s3 : max s3.now.val (min now.val (U64.max - 1)) = s3.now.val := Nat.max_eq_left hnow_le
  obtain ⟨cs, body⟩ := hrel_h
  constructor
  · intro out hout_len
    obtain ⟨s'', out', es_w, q'', p⟩ :=
      a1_emit_core body.inv body.solicit_at hadv3 hreq_eq hlen_s3 hlen_pos hmax_s3 out hout_len
    obtain ⟨es_em, _, fpost⟩ :=
      finish_linkConfigRel body p.runs (now := now) (xs := [.down (.unit () out'.val)])
        (by simpa [Machines.Calls.tookBelow] using p.below_nil)
        (by simpa [Machines.Calls.tookAbove] using p.above_nil)
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, p.up_nil])
        (by rw [p.down_eq]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, linkReading])
        p.time_ok p.inv p.solicit_inv (LinkLayerResCap.emit_preserves_resolution_capacity body.cap_fresh.1 p.run)
        p.clock_eq p.clean
    exact ⟨s'', out', es_em.map LinkConfigEv.normal, p.run, p.out_len, fpost.rel, fpost.at_time, fpost.on_time, linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp) (by simp)⟩
  · intro f
    obtain ⟨s_u, es_u, q_u, p⟩ :=
      dad_unsent_spec body.inv body.solicit_at now hnow_le hreq_eq dad hdad hdlt f
    obtain ⟨es_all', _, fpost⟩ :=
      finish_linkConfigRel body p.runs (now := now) (xs := [.down (.request ()), .unsent f])
        (by rw [p.below_eq]; simp [Machines.Calls.tookBelow, linkReading])
        (by simpa [Machines.Calls.tookAbove] using p.above_nil)
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, p.up_nil])
        (by rw [p.down_eq]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, linkReading])
        (fun e he => Or.inr (by rw [p.times e he, hmax_s3])) p.inv p.solicit_at
        (LinkLayerResCap.unsent_preserves_resolution_capacity body.inv body.cap_fresh.1
          (show Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s3 now f = ok s_u from p.run))
        (by rw [p.clock_eq, hmax_s3]) (by rw [hmax_s3]; exact p.clean)
    exact ⟨s_u, es_all'.map LinkConfigEv.normal, p.run, fpost.rel, fpost.at_time, fpost.on_time, linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp) (by simp)⟩

/-- Generic `emit` + `unsent` packager for `LinkConfigRel c₀`, matching
`LinkLayerTop.build_emit_unsent` over `linkConfigRfc c₀`. -/
theorem linkConfig_build_emit_unsent_preserving {c₀ : _root_.Link.Calls.Config}
    {l es_all : List LinkConfigEv} {h : LinkCrossed} {now : U64}
    {s' : ArrayLink} {Core : ArrayLink → _root_.Link.Calls.State → Prop}
    {Kept : ArrayLink → List LinkConfigEv → Prop}
    (finish : ∀ {s'' cs h' mid events after},
      FinishLinkConfigPost c₀ s' s'' (l ++ es_all) cs now h h' mid events after →
      Core s'' mid → Kept s'' ((l ++ es_all) ++ events.map .normal))
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (hrel' : LinkConfigRel c₀ s' (l ++ es_all) h)
    (hle96 : hd.len.val ≤ 96)
    (hunsent_via_emit : ∀ (f : fictionet_interface_datagrams.SendRefusal) (s_scr : Slice U8) (back : _),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        (Array.repeat 96#usize 0#u8) { «end» := hd.len } = ok (s_scr, back) →
      ∀ s'' out', linkLayer.emit s' now s_scr = ok (s'', out') → linkLayer.unsent s' now f = ok s'')
    (hcore : ∀ (cs : LinkConfigState)
      (hrun_r : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) (l ++ es_all) cs)
      (inv_r : StateInv (effectiveConfig c₀ cs) s' cs.state) (hsol_r : SolicitAtInv s')
      (hfresh_r : ∀ ea ∈ cs.state.arp.table, cs.state.arp.clock < ea.2 + (effectiveConfig c₀ cs).station.timeout)
      (out : Slice U8), out.length = hd.len.val →
      ∃ s'' out' es_w q'',
        linkLayer.emit s' now out = ok (s'', out') ∧
        out'.length = hd.len.val ∧
        Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es_w q'' ∧
        es_w.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below = [] ∧
        es_w.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above = [] ∧
        es_w.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up = [] ∧
        es_w.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down = [.frame (out'.val.map _root_.Link.ofWire)] ∧
        (∀ e ∈ es_w, (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = none ∨
          (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = some (max s'.now.val (min now.val (U64.max - 1)))) ∧
        StateInv (effectiveConfig c₀ cs) s'' q'' ∧ SolicitAtInv s'' ∧
        q''.arp.clock = max s'.now.val (min now.val (U64.max - 1)) ∧
        (CleanAt (effectiveConfig c₀ cs) s' cs.state (max s'.now.val (min now.val (U64.max - 1))) →
          CleanAt (effectiveConfig c₀ cs) s'' q'' (max s'.now.val (min now.val (U64.max - 1)))) ∧
        FramesNotDad (effectiveConfig c₀ cs) es_w ∧ Core s'' q'') :
    (∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out' es', linkLayer.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        LinkConfigRel c₀ s'' (l ++ es_all ++ es') (h ++ [Machines.Calls.Ev.down (.unit hd.requested out'.val)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es_all) es'
          ((linkConfigRfc c₀).clock (l ++ es_all) now)
          ((linkConfigRfc c₀).clock (l ++ es_all) now) ∧
        (∀ e ∈ es', ¬ e.IsSetting) ∧ Kept s'' (l ++ es_all ++ es')) ∧
    (∀ f : fictionet_interface_datagrams.SendRefusal,
      ∃ s'' es', linkLayer.unsent s' now f = ok s'' ∧
        LinkConfigRel c₀ s'' (l ++ es_all ++ es')
          (h ++ [Machines.Calls.Ev.down (.request hd.requested), Machines.Calls.Ev.unsent f]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es_all) es'
          ((linkConfigRfc c₀).clock (l ++ es_all) now)
          ((linkConfigRfc c₀).clock (l ++ es_all) now) ∧
        (∀ e ∈ es', ¬ e.IsSetting) ∧ Kept s'' (l ++ es_all ++ es')) := by
  obtain ⟨cs, body⟩ := hrel'
  constructor
  · intro out hout_len
    obtain ⟨s'', out', es_w, q'', hemit, hout'_len, hrun_w, hbw, haw, huw, hdw, htw,
      inv'', hsol'', hclk'', hcl'', -, extra⟩ := hcore cs body.runs body.inv body.solicit_at body.cap_fresh.2 out hout_len
    obtain ⟨es_em, _, fpost⟩ :=
      finish_linkConfigRel body hrun_w (now := now) (xs := [.down (.unit hd.requested out'.val)])
        (by simpa [Machines.Calls.tookBelow] using hbw)
        (by simpa [Machines.Calls.tookAbove] using haw)
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, huw])
        (by rw [hdw]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, linkReading])
        htw inv'' hsol'' (LinkLayerResCap.emit_preserves_resolution_capacity body.cap_fresh.1 hemit)
        hclk'' hcl''
    exact ⟨s'', out', es_em.map LinkConfigEv.normal, hemit, hout'_len, fpost.rel, fpost.at_time, fpost.on_time, linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp) (by simp), finish fpost extra⟩
  · intro f
    obtain ⟨s_scr, back, hscr, hscr_len⟩ := scratch_slice_ok hd.len hle96
    obtain ⟨s'', out', es_w, q'', hemit, -, hrun_w, hbw, haw, huw, hdw, htw,
      inv'', hsol'', hclk'', hcl'', hnd_w, extra⟩ := hcore cs body.runs body.inv body.solicit_at body.cap_fresh.2 s_scr hscr_len
    have hun : linkLayer.unsent s' now f = ok s'' := hunsent_via_emit f s_scr back hscr s'' out' hemit
    obtain ⟨es_u, p⟩ := unsent_run_of_emit_run hrun_w hbw haw huw hdw htw hnd_w f
    obtain ⟨es_all', _, fpost⟩ :=
      finish_linkConfigRel body p.runs (now := now) (xs := [.down (.request hd.requested), .unsent f])
        (by rw [p.below_eq]; simp [Machines.Calls.tookBelow, linkReading])
        (by simpa [Machines.Calls.tookAbove] using p.above_nil)
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, p.up_nil])
        (by rw [p.down_eq]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, linkReading])
        p.time_ok inv'' hsol'' (LinkLayerResCap.emit_preserves_resolution_capacity body.cap_fresh.1 hemit)
        hclk'' hcl''
    exact ⟨s'', es_all'.map LinkConfigEv.normal, hun, fpost.rel, fpost.at_time, fpost.on_time, linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core fpost.body.kept) (by simp) (by simp), finish fpost extra⟩

theorem linkConfig_build_emit_unsent {c₀ : _root_.Link.Calls.Config}
    {l es_all : List LinkConfigEv} {h : LinkCrossed} {now : U64}
    {s' : ArrayLink}
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (hrel' : LinkConfigRel c₀ s' (l ++ es_all) h)
    (hle96 : hd.len.val ≤ 96)
    (hunsent_via_emit : ∀ (f : fictionet_interface_datagrams.SendRefusal) (s_scr : Slice U8) (back : _),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        (Array.repeat 96#usize 0#u8) { «end» := hd.len } = ok (s_scr, back) →
      ∀ s'' out', linkLayer.emit s' now s_scr = ok (s'', out') → linkLayer.unsent s' now f = ok s'')
    (hcore : ∀ (cs : LinkConfigState)
      (hrun_r : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) (l ++ es_all) cs)
      (inv_r : StateInv (effectiveConfig c₀ cs) s' cs.state) (hsol_r : SolicitAtInv s')
      (hfresh_r : ∀ ea ∈ cs.state.arp.table, cs.state.arp.clock < ea.2 + (effectiveConfig c₀ cs).station.timeout)
      (out : Slice U8), out.length = hd.len.val →
      ∃ s'' out' es_w q'',
        linkLayer.emit s' now out = ok (s'', out') ∧
        out'.length = hd.len.val ∧
        Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es_w q'' ∧
        es_w.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below = [] ∧
        es_w.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above = [] ∧
        es_w.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up = [] ∧
        es_w.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down = [.frame (out'.val.map _root_.Link.ofWire)] ∧
        (∀ e ∈ es_w, (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = none ∨
          (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = some (max s'.now.val (min now.val (U64.max - 1)))) ∧
        StateInv (effectiveConfig c₀ cs) s'' q'' ∧ SolicitAtInv s'' ∧
        q''.arp.clock = max s'.now.val (min now.val (U64.max - 1)) ∧
        (CleanAt (effectiveConfig c₀ cs) s' cs.state (max s'.now.val (min now.val (U64.max - 1))) →
          CleanAt (effectiveConfig c₀ cs) s'' q'' (max s'.now.val (min now.val (U64.max - 1)))) ∧
        FramesNotDad (effectiveConfig c₀ cs) es_w) :
    (∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out' es', linkLayer.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        LinkConfigRel c₀ s'' (l ++ es_all ++ es') (h ++ [Machines.Calls.Ev.down (.unit hd.requested out'.val)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es_all) es'
          ((linkConfigRfc c₀).clock (l ++ es_all) now)
          ((linkConfigRfc c₀).clock (l ++ es_all) now) ∧
        ∀ e ∈ es', ¬ e.IsSetting) ∧
    (∀ f : fictionet_interface_datagrams.SendRefusal,
      ∃ s'' es', linkLayer.unsent s' now f = ok s'' ∧
        LinkConfigRel c₀ s'' (l ++ es_all ++ es')
          (h ++ [Machines.Calls.Ev.down (.request hd.requested), Machines.Calls.Ev.unsent f]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es_all) es'
          ((linkConfigRfc c₀).clock (l ++ es_all) now)
          ((linkConfigRfc c₀).clock (l ++ es_all) now) ∧
        ∀ e ∈ es', ¬ e.IsSetting) := by
  obtain ⟨emit, unsent⟩ := linkConfig_build_emit_unsent_preserving
    (Core := fun _ _ => True) (Kept := fun _ _ => True) (fun _ _ => trivial)
    hd hrel' hle96 hunsent_via_emit (fun cs runs inv solicit fresh out size => by
      obtain ⟨s'', out', es, q'', run, len, ran, below, above, up, down, times, inv', sol', clk, clean, frames⟩ :=
        hcore cs runs inv solicit fresh out size
      exact ⟨s'', out', es, q'', run, len, ran, below, above, up, down, times, inv', sol', clk, clean,
        frames, trivial⟩)
  constructor
  · intro out size
    obtain ⟨s'', out', es, run, len, rel, at_, onTime, ordinary, _⟩ := emit out size
    exact ⟨s'', out', es, run, len, rel, at_, onTime, ordinary⟩
  · intro refused
    obtain ⟨s'', es, run, rel, at_, onTime, ordinary, _⟩ := unsent refused
    exact ⟨s'', es, run, rel, at_, onTime, ordinary⟩

/-- Core emit witness for a queued ARP reply or queued ND NA (`s3.owed_len ≠ 0#usize`),
parametric in the effective Link configuration `c`. -/
theorem linkConfig_owed_emit_core {c : _root_.Link.Calls.Config}
    {s3 : ArrayLink} {q_r : _root_.Link.Calls.State} {now : U64}
    {item : Owed} {n_len : Usize}
    (inv_r : StateInv c s3 q_r) (hsol_r : SolicitAtInv s3)
    (hadv3 : Link.advance Mem s3 now = ok s3)
    (hreq_eq : s3.owed_len ≠ 0#usize)
    (hready_lt : (0#usize).val < s3.owed_len.val)
    (hring_get : (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8)[0]? = some item)
    (hn_arp : ∀ arp, item = .Arp arp → n_len = MIN_FRAME)
    (hn_nd : ∀ out_nd, item = .Nd out_nd → ∃ pl, ndwire.packet_len out_nd = ok pl ∧ n_len.val = 14 + pl.val)
    (hpruned3 : ∀ out_nd, Owed.Nd out_nd ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 →
      ∀ t0 : U64, out_nd.anycast_at = .At t0 →
        s3.now.val ≤ t0.val + 1000 ∨ LinkEffect.deferredBefore s3 s3.now = true)
    (hnow_le3 : min now.val (U64.max - 1) ≤ s3.now.val)
    (out : Slice U8) (hout_len : out.length = n_len.val) :
    ∃ s'' out' es_w q'',
      linkLayer.emit s3 now out = ok (s'', out') ∧
      out'.length = n_len.val ∧
      Machines.Rfc.Runs (fun x => x = q_r) (_root_.Link.Calls.Step c) es_w q'' ∧
      es_w.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es_w.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es_w.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es_w.flatMap (_root_.Link.Calls.rfc c).down = [.frame (out'.val.map _root_.Link.ofWire)] ∧
      (∀ e ∈ es_w, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s3.now.val (min now.val (U64.max - 1)))) ∧
      StateInv c s'' q'' ∧ SolicitAtInv s'' ∧
      q''.arp.clock = max s3.now.val (min now.val (U64.max - 1)) ∧
      (CleanAt c s3 q_r (max s3.now.val (min now.val (U64.max - 1))) →
        CleanAt c s'' q'' (max s3.now.val (min now.val (U64.max - 1)))) ∧
      FramesNotDad c es_w := by
  have hmax_s3 : max s3.now.val (min now.val (U64.max - 1)) = s3.now.val := Nat.max_eq_left hnow_le3
  cases hitem_case : item with
  | Arp arp =>
    have hn60 : n_len = MIN_FRAME := hn_arp arp hitem_case
    have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
    have hout60 : out.val.length = 60 := by rw [← h60, ← hn60]; exact hout_len
    obtain ⟨item', s'', pop_owed_post⟩ := pop_owed_spec s3 0#usize inv_r.owed_start_lt inv_r.owed_len_le hready_lt
    have hpop := pop_owed_post.run
    have hs''_eq := pop_owed_post.frame
    have hsplit := pop_owed_post.split
    have hring'' := pop_owed_post.ring
    have h0v : (0#usize).val = 0 := rfl
    rw [h0v] at hsplit hring''
    have hitem'_eq : item' = .Arp arp := by
      have h1 := congrArg (fun l => l[0]?) hsplit
      simp only [List.take_zero, List.nil_append, List.getElem?_cons_zero] at h1
      rw [hring_get, hitem_case] at h1; exact Option.some.inj h1.symm
    subst hitem'_eq
    have howed_arps_split : owedArps (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8) =
        arp :: owedArps ((ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8).drop 1) := by
      conv_lhs => rw [hsplit]
      simp [owedArps]
    have howed_arps'' : owedArps (ringElems s''.owed.val s''.owed_start.val s''.owed_len.val 8) =
        owedArps ((ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8).drop 1) := by
      rw [hring'']; simp [owedArps]
    have howed_nds'' : owedNds (ringElems s''.owed.val s''.owed_start.val s''.owed_len.val 8) =
        owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8) := by
      rw [hring'']; conv_rhs => rw [hsplit]
      simp [owedNds]
    have hrel_arp := inv_r.owed_arp_rel
    rw [howed_arps_split] at hrel_arp
    cases hq_ow : q_r.arp.owed with
    | nil => rw [hq_ow] at hrel_arp; cases hrel_arp
    | cons o rest_o =>
      rw [hq_ow] at hrel_arp
      cases hrel_arp with
      | cons hrel_o hrel_rest =>
        obtain ⟨out', r, arp_reply_step_post⟩ := arp_reply_step inv_r arp o hrel_o out hout60
        let q'' : _root_.Link.Calls.State := { q_r with arp := { q_r.arp with owed := rest_o } }
        have hstep_r : _root_.Link.Calls.Step c q_r (.station (.reply r (out'.val.map _root_.Link.ofWire))) q'' := by
          refine LinkStep.station_iff.mpr ⟨{ q_r.arp with owed := rest_o }, q_r.nd.missedDeadline,
            { station := LinkStationStep.reply_iff.mpr ⟨o, rest_o, { owed_eq := hq_ow, encodes := arp_reply_step_post.encodes, next := rfl }⟩,
              missed := rfl, next := rfl, ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv_r.bareIp_false }⟩
        have hs''_addr : s''.address = s3.address := by rw [hs''_eq]
        have hs''_len_le : s''.owed_len.val ≤ 8 := by have := inv_r.owed_len_le; have := pop_owed_post.owed_len_dec; omega
        have inv'' : StateInv c s'' q'' := by
          rw [hs''_eq]
          exact LinkStateFrame.inv_frame inv_r [.owed, .owedStart, .owedLen] [.arpOwed] (by frame_same) (by frame_same) (by
            state_frame_rest
            case owedStartLt => exact pop_owed_post.owed_start_lt
            case owedLenLe => exact hs''_len_le
            case deferredNowFresh =>
              exact deferredNowFresh_of_sublist inv_r.deferredNowFresh rfl rfl rfl
                (fun out hout => by rw [← hs''_eq, howed_nds''] at hout; exact hout)
            case owedArpRel =>
              change List.Forall₂ (ArpOwedRel (s3.address.val.map _root_.Link.ofWire))
                (owedArps (ringElems s''.owed.val s''.owed_start.val s''.owed_len.val 8)) rest_o
              rw [howed_arps'']; exact hrel_rest
            case owedNdRel =>
              change ∃ dropped live, q_r.nd.owedNa.Perm (dropped ++ live) ∧
                (∀ x ∈ dropped, (q_r.nd.assigned x.target = true ∧
                    (q_r.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
                  (q_r.nd.missedDeadline = true ∨
                  (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
                    Option.any (fun x => x.reach != _root_.Link.Nd.Host.Reach.incomplete) (q_r.nd.cache x.ip.src) = true) ∧
                  x.received + 1000 < s3.now.val ∧ ∀ t, s3.now.val ≤ t + 1 → q_r.nd.deferrals t = none)) ∧
                List.Forall₂ (NdNaRel c q_r s3.address) (owedNds (ringElems s''.owed.val s''.owed_start.val s''.owed_len.val 8)) live
              rw [howed_nds'']; exact inv_r.owed_nd_rel)
        have hsol'' : SolicitAtInv s'' := by rw [hs''_eq]; exact hsol_r
        have hemit : linkLayer.emit s3 now out = ok (s'', out') := by
          change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3 now out = _
          unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
          rw [hadv3, Std.bind_ok, ite_eq_right hreq_eq, hpop, Std.bind_ok]
          change (do let out1 ← Link.write_arp Mem s'' arp out; ok (s'', out1)) = ok (s'', out')
          have hwa'' : Link.write_arp Mem s'' arp out = ok out' := by
            unfold Link.write_arp at *; rw [hs''_addr]; exact arp_reply_step_post.run
          rw [hwa'', Std.bind_ok]
        let ev := _root_.Link.Calls.Ev.station (.reply r (out'.val.map _root_.Link.ofWire))
        exact ⟨s'', out', [ev], q'', hemit, by rw [hn60, h60]; exact arp_reply_step_post.out_len, runs_single hstep_r,
          by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          inv'', hsol'', by rw [hmax_s3]; exact inv_r.clock_eq,
          fun hcl => by
            rw [hmax_s3] at hcl ⊢
            exact cleanAt_of_nd_eq hcl (le_refl _) (nd_with_missed_false hcl.1) hcl.1
              (by rw [hs''_eq]) (by rw [hs''_eq, howed_nds'']),
          fun e he _ _ _ _ _ _ _ _ heq => by simp only [List.mem_singleton] at he; subst he; simp [ev] at heq⟩
  | Nd out_nd =>
    have hring_nd : (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8)[0]? = some (.Nd out_nd) := by
      rwa [hitem_case] at hring_get
    have hmem_nd : Owed.Nd out_nd ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 :=
      List.mem_of_getElem? hring_nd
    have hany := hpruned3 out_nd hmem_nd
    obtain ⟨pl, hpl, hn_val⟩ := hn_nd out_nd hitem_case
    obtain ⟨s'', out', sol, reply, opts, ip, icmp, r, q'', p⟩ :=
      LinkLayerNdWire.owed_na_emit_spec inv_r 0#usize out hready_lt out_nd hring_nd hany
        ⟨pl, hpl, by rw [← hn_val]; exact hout_len⟩
    obtain ⟨_, s''_p, pop_owed_post⟩ := pop_owed_spec s3 0#usize inv_r.owed_start_lt inv_r.owed_len_le hready_lt
    have hpop_p := pop_owed_post.run
    rw [p.pop, ok.injEq, Prod.mk.injEq] at hpop_p; obtain ⟨-, rfl⟩ := hpop_p
    have hs''_eq := pop_owed_post.frame
    have hsol'' : SolicitAtInv s'' := by rw [hs''_eq]; exact hsol_r
    have hemit : linkLayer.emit s3 now out = ok (s'', out') := by
      change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3 now out = _
      unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      rw [hadv3, Std.bind_ok, ite_eq_right hreq_eq, p.pop, Std.bind_ok]
      have haddr_eq : s''.address = s3.address := by rw [hs''_eq]
      change (do let out1 ← write_header out out_nd.to s''.address IPV6
                 let (s_sl, index_mut_back) ← core.slice.index.Slice.index_mut
                   (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER }
                 let s1 ← ndwire.write out_nd s''.address s_sl
                 ok (s'', index_mut_back s1)) = ok (s'', out')
      rw [haddr_eq]
      have hwrite := p.write
      cases hw1 : write_header out out_nd.to s3.address IPV6 with
      | vis _ _ => simp [hw1] at hwrite
      | div => simp [hw1] at hwrite
      | ret out1 =>
        simp only [hw1, Std.bind_ok] at hwrite ⊢
        cases hi1 : core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER } with
        | vis _ _ => simp [hi1] at hwrite
        | div => simp [hi1] at hwrite
        | ret pair =>
          rcases pair with ⟨sl, back⟩
          simp only [hi1, Std.bind_ok] at hwrite ⊢
          change (do let sl1 ← ndwire.write out_nd s3.address sl; ok (back sl1)) = ok out' at hwrite
          change (do let sl1 ← ndwire.write out_nd s3.address sl; ok (s'', back sl1)) = ok (s'', out')
          cases hw2 : ndwire.write out_nd s3.address sl with
          | vis _ _ => simp [hw2] at hwrite
          | div => simp [hw2] at hwrite
          | ret sl1 =>
            have hw2' : ndwire.write out_nd s3.address sl = ok sl1 := hw2
            rw [hw2', Std.bind_ok, ok.injEq] at hwrite; rw [Std.bind_ok, hwrite]
    let ev := _root_.Link.Calls.Ev.na s3.now.val sol reply opts ip icmp r (out'.val.map _root_.Link.ofWire)
    have hclean_na : CleanAt c s3 q_r s3.now.val → CleanAt c s'' q'' s3.now.val :=
      emit_frame_step_preserves_cleanAt p.step rfl rfl rfl rfl rfl p.inv
    exact ⟨s'', out', [ev], q'', hemit, by change out'.val.length = n_len.val; rw [p.out_len]; exact hout_len,
      runs_single p.step,
      by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl,
      by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl,
      by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl,
      by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl,
      fun e he => by simp only [List.mem_singleton] at he; subst he; exact Or.inr (by rw [hmax_s3]; rfl),
      p.inv, hsol'', by rw [(step_clock p.step).2, hmax_s3], by rw [hmax_s3]; exact hclean_na,
      fun e he _ _ _ _ _ _ _ _ heq => by simp only [List.mem_singleton] at he; subst he; simp [ev] at heq⟩

private theorem LinkConfigRel.output_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : ArrayLink}
    {start events : List LinkConfigEv} {crossed tail : LinkCrossed}
    (prior : LinkConfigRel c₀ before start crossed)
    (returned : LinkConfigRel c₀ after (start ++ events) (crossed ++ tail))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (noFrame : ∀ frame, .below frame ∉ tail)
    (rows : ArpOutputRecord before after) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) := by
  obtain ⟨cs, here⟩ := prior
  obtain ⟨next, there⟩ := returned
  have kept := here.kept
  have keptAfter := there.kept
  rw [linkReading_eq_core] at kept keptAfter
  refine arp_record_of_no_frame kept keptAfter normal noFrame ?_ ?_ record
  · intro old out oldRun outRun entry member earlier held
    rw [(linkConfigRuns_agree oldRun here.runs).2.arp_eq] at earlier
    rw [(linkConfigRuns_agree outRun there.runs).2.arp_eq] at member
    have fresh := there.cap_fresh.2 entry member
    have bound : after.now.val < entry.2 + before.keep_ms.val := by
      rw [← here.inv.station_timeout, ← there.inv.clock_eq]
      exact fresh
    exact rows.pairs after.now entry (here.inv.arp_entry_held_at earlier held bound within)
  · intro prior out _ outRun asked known row member at_ stamp
    rcases rows.requests prior.state known row member at_ stamp with earlier | newStamp
    · exact asked earlier
    · rw [(linkConfigRuns_agree outRun there.runs).2.arp_eq]
      exact arp_record_of_pending_attempt there.runs there.inv rfl member newStamp.1 newStamp.2 stamp

/-- A native Link output keeps its ARP pairs, and the request stamp it
actually writes has the same address and time in the selected log. -/
theorem LinkConfigRel.emit_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : ArrayLink} {now : U64} {buffer wire : Slice U8}
    {start events : List LinkConfigEv} {crossed : LinkCrossed}
    (prior : LinkConfigRel c₀ before start crossed)
    (returned : LinkConfigRel c₀ after (start ++ events)
      (crossed ++ [.down (.unit () wire.val)]))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (ran : linkLayer.emit before now buffer = ok (after, wire)) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) :=
  prior.output_arp_record returned normal (by simp) (emit_arp_rows ran).to_record within record

/-- Wrapping an actual transport frame retains the ARP record of the selected output run. -/
theorem LinkConfigRel.wrap_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : ArrayLink} {now : U64} {buffer wire : Slice U8}
    {request : fictionet_interface_packets.Frame U32} {body padded : List U8}
    {start events : List LinkConfigEv} {crossed : LinkCrossed}
    (prior : LinkConfigRel c₀ before start crossed)
    (returned : LinkConfigRel c₀ after (start ++ events)
      (crossed ++ [.above (.unit request body), .down (.unit () padded)]))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (ran : linkLayer.wrap before now request buffer = ok (after, wire)) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) :=
  prior.output_arp_record returned normal (by simp) (wrap_arp_rows ran).to_record within record

/-- Discarding a prepared Ethernet frame preserves the record on the actual
unsent suffix, including any internal request attempt. -/
theorem LinkConfigRel.unsent_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : ArrayLink} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    {start events : List LinkConfigEv} {crossed tail : LinkCrossed}
    (prior : LinkConfigRel c₀ before start crossed)
    (returned : LinkConfigRel c₀ after (start ++ events) (crossed ++ tail))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (noFrame : ∀ frame, .below frame ∉ tail)
    (ran : linkLayer.unsent before now why = ok after) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) :=
  prior.output_arp_record returned normal noFrame (LinkLayerArp.unsent_arp_record ran) within record

/-- Deferral can move Link's clock without writing any ARP row. -/
theorem LinkConfigRel.deferred_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : ArrayLink} {now : U64}
    {start events : List LinkConfigEv} {crossed tail : LinkCrossed}
    (prior : LinkConfigRel c₀ before start crossed)
    (returned : LinkConfigRel c₀ after (start ++ events) (crossed ++ tail))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (noFrame : ∀ frame, .below frame ∉ tail)
    (ran : linkLayer.deferred before now = ok after) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) := by
  obtain rfl := Library.ok_inj ((LinkEffect.deferred_eq Mem before now).symm.trans ran)
  have rows : (LinkEffect.markDeferred (LinkEffect.advancedLink before now)).neighbours = before.neighbours := rfl
  exact prior.output_arp_record returned normal noFrame (ArpOutputRows.of_rows rows).to_record within record

/-- The upper call keeps the rows, interpreted at the clock of its returned history. -/
theorem LinkConfigRel.call_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : ArrayLink} {now : U64}
    {request : fictionet_interface_packets.LinkCall} {answer : fictionet_interface_packets.LinkAnswer}
    {start events : List LinkConfigEv} {crossed : LinkCrossed}
    (prior : LinkConfigRel c₀ before start crossed)
    (returned : LinkConfigRel c₀ after (start ++ events) (crossed ++ [.above (.call request), .up (.answer answer)]))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (ran : Link.call Mem before now request = ok (answer, after)) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) :=
  prior.output_arp_record returned normal (by simp) (ArpOutputRows.of_rows (call_keeps_arp_rows ran)).to_record within record

#print axioms LinkConfigRel.call_arp_record
#print axioms LinkConfigRel.deferred_arp_record
#print axioms LinkConfigRel.unsent_arp_record
#print axioms LinkConfigRel.emit_arp_record
#print axioms LinkConfigRel.wrap_arp_record

end LinkLayerForm
