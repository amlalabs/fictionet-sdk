import StackProofs.Top.Glue.PollEntryLinkConfiguredCalls
import StackProofs.Top.Glue.PollEntryLinkConfiguredHeader
import StackProofs.Top.Glue.PollEntryLinkConfiguredPrepare
import StackProofs.Top.Glue.PollEntryLinkClockSpec
import StackProofs.Lemmas.HeadlineBridges
import StackProofs.Lemmas.HeadlineResolution
import StackProofs.Lemmas.TcpHandOff
import LinkLayer.Top.Deps.MeetsRfc

/-! # Full `MeetsRfc` and `ParametricJoinedBundle` adapters for `LinkConfigRel`

Assembles the full `Machines.Calls.MeetsRfc` proof and bundle-ready adapters
for the IPv6-capable Ethernet evolving Link configuration relation
`LinkConfigRel c₀` over `linkConfigRfc c₀`:
1. `linkConfigRel_wake_spec` (`MeetsRfc.wake`) and `linkConfigRel_progress_spec`
   (`MeetsRfc.progress`, all 6 clauses).
2. `linkConfigRel_meets_rfc` and `linkConfigRel_meets_rfc_for_bundle`: full
   `MeetsRfc` instances matching `ParametricJoinedBundle.m₁`.
3. `linkConfigRel_start_of_new`: constructor lift from `Link.new` under the
   explicit IPv6-capable Ethernet medium scope (`medium = .Ethernet ∧
   1280 ≤ deviceMtu.val`).
4. `linkConfigRel_hands_v6_ok`, `linkConfigRel_resolving_v6`,
   `link_config_ip_resolution`, and `linkConfigRel_linkCoherent`: Link-side
   bundle adapters (`hand₁`, `resi`, and Ethernet `LinkCoherent`).
5. `linkConfigRel_routes_and_clock_recovery`: explicit `LinkClockRel` boundary
   connecting direct `applyLinkRoutesCall` configuration steps and native
   `Link.advance` recovery back into `LinkConfigRel` where `MeetsRfc` resumes. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-- `MeetsRfc.wake` for `LinkConfigRel c₀`. -/
theorem linkConfigRel_wake_spec {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (hrel : LinkConfigRel c₀ s l h) :
    ∃ w : U64, linkLayer.wake s = ok w ∧
      ((linkConfigRfc c₀).Recoverable l ((linkConfigRfc c₀).latest l) →
        ∀ t, ¬ (linkConfigRfc c₀).Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨cs, body⟩ := hrel
  obtain ⟨w, hw, wrun⟩ := LinkEffect.wake_effect Mem s
  refine ⟨w, hw, ?_⟩
  intro hrec t hnrec
  have big : 2 ≤ U64.max := by simp [U64.max, U64.numBits]
  have hclk_le : s.now.val ≤ (linkConfigRfc c₀).latest l := by
    rw [← body.inv.clock_eq, linkConfigRuns_clock_eq_latest body.runs]
  have hnm : cs.state.nd.missedDeadline = false := by
    cases hm : cs.state.nd.missedDeadline
    · rfl
    · exact absurd hrec (linkConfig_missedDeadline_not_recoverable body.runs hm _)
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := body.inv.owed_nd_rel
  have hdrop_nil : dropped = [] := by
    cases hd : dropped with
    | nil => rfl
    | cons x rest =>
      exfalso
      exact linkConfig_dropped_not_recoverable body.inv body.runs hperm hdrop
        (by rw [hd]; exact List.mem_cons_self) _ hclk_le hrec
  rw [hdrop_nil, List.nil_append] at hperm
  have hlatest_lt : (linkConfigRfc c₀).latest l < t := by
    by_contra hle; exact hnrec (hrec.mono (by omega))
  have hnow_lt : s.now.val < t := by omega
  have hplain : w = LinkEffect.plainWake s ∨ w.val = 0 ∨
      (w.val = min (s.now.val + 1) (U64.max - 1) ∧
        LinkEffect.deferredAt s.deferred s.now = true) := by
    cases wrun with
    | plain _ => exact Or.inl rfl
    | held hh d =>
      cases d with
      | up _ => exact Or.inr (Or.inl rfl)
      | next _ _ hv => exact Or.inr (Or.inr ⟨hv, hh⟩)
      | timer hup hnow =>
        left
        simp only [LinkEffect.owedNow, not_or] at hnow
        have h1 : ¬ s.owed_len > 0#usize := hnow.1
        simp [LinkEffect.plainWake, h1, hup]
  rcases hplain with hplain | hzero | hnext
  rotate_left
  · exact ⟨by omega, by omega⟩
  · by_cases hfar : s.now.val + 1 < t
    · exact ⟨by omega, by omega⟩
    · exfalso
      obtain ⟨-, hheld⟩ := hnext
      have hat : s.deferred = .At s.now := by
        cases hd : s.deferred with
        | Never => rw [hd] at hheld; cases hheld
        | At u =>
          rw [hd] at hheld
          simp only [LinkEffect.deferredAt, decide_eq_true_eq] at hheld
          rw [hheld]
      have hdef : (cs.state.nd.deferrals s.now.val).isSome := by
        rw [body.inv.deferrals_rel s.now.val (by omega), body.inv.deferred_last _ hat]
        simp [LinkEffect.whenAt]
      have ht : t = s.now.val + 1 := by omega
      subst ht
      exact hnrec (linkConfig_not_overdue_recoverable body.runs body.inv hnm
        (body.quiet_next hdef) (by rw [body.inv.clock_eq]; omega) hperm hlive)
  have hnot_ok : ¬ (w.val = U64.max ∨ t ≤ w.val) := by
    intro hdisj
    have hnod := LinkLayerProgress.wake_not_overdue body.inv hperm hlive hplain hnow_lt hdisj
    exact hnrec (linkConfig_not_overdue_recoverable body.runs body.inv hnm hnod
      (by rw [body.inv.clock_eq]; omega) hperm hlive)
  push Not at hnot_ok
  exact ⟨hnot_ok.1, by omega⟩

/-- `MeetsRfc.progress` (all 6 clauses: `rank` + per-instant `burst`) for `LinkConfigRel c₀`. -/
theorem linkConfigRel_progress_spec (c₀ : _root_.Link.Calls.Config) :
    ∃ (rank burst : StackDriven.LinkState → Nat),
      (∀ {s l h} (now : U64) s', LinkConfigRel c₀ s l h → linkTakes.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', LinkConfigRel c₀ s l h → linkTakes.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', LinkConfigRel c₀ s l h → linkLayer.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        LinkConfigRel c₀ s l h → linkLayer.prepare s now = ok (none, s') →
        linkTakes.pull s' now = ok (.Nothing, s'') →
        linkLayer.wake s' = ok w → w.val ≠ U64.max →
        (linkConfigRfc c₀).clock l now < U64.max / 2 →
        (linkConfigRfc c₀).clock l now < w.val ∧
          ∃ o'' s3, linkLayer.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, linkTakes.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, linkLayer.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                linkTakes.pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        LinkConfigRel c₀ s l h → linkLayer.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → linkLayer.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        LinkConfigRel c₀ s l h → linkLayer.prepare s now = ok (some hd, s') →
        linkLayer.unsent s' now f = ok s'' →
        burst s'' < burst s) := by
  refine ⟨LinkLayerWakeProgress.wakeRank,
    fun s => LinkLayerWakeProgress.linkBurst s * 147573952589676412928 +
      LinkLayerWakeProgress.dadRetryRank s,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s _ _ now s' _ hpull
    exact absurd hpull (pull_ne_taken s now s')
  · intro s _ _ now s' hrel hpull
    obtain ⟨cs, body⟩ := hrel
    let deps := LinkLayerNdBridge.topDeps (effectiveConfig c₀ cs)
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _ at hpull
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at hpull
    by_cases hfast : (s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfast), ok.injEq, Prod.mk.injEq] at hpull
      obtain ⟨-, rfl⟩ := hpull; exact le_refl _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfast)] at hpull
      obtain ⟨p, s1, _, _, post⟩ := pull_owed_spec deps body.inv body.solicit_at now
      rw [post.run, ok.injEq, Prod.mk.injEq] at hpull
      obtain ⟨rfl, rfl⟩ := hpull
      exact post.rank_le rfl
  · intro s _ _ now s' hrel hprep
    obtain ⟨cs, body⟩ := hrel
    let c := effectiveConfig c₀ cs
    let deps := LinkLayerNdBridge.topDeps c
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    let s1 : StackDriven.LinkState := { s with now := now1 }
    have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
    have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
    have inv1 : StateInv c s1 (cs.state.at now1.val) := body.inv.tick now1 hle
    have hrk1 : deps.rank s1 ≤ deps.rank s := deps.rank_advance_le s now1 hle
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = _ at hprep
    have run := (LinkEffect.prepare_effect Mem s now none s').mp hprep
    obtain ⟨s2, q2, htm, inv2, hs2_now, hrk2⟩ : ∃ s2 q2,
        LinkEffect.PrepareTimers Mem s1 s2 ∧
        StateInv c s2 q2 ∧ s2.now = now1 ∧ deps.rank s2 ≤ deps.rank s1 := by
      by_cases hge : s1.now >= s1.due
      · obtain ⟨s2, -, q2, htm, -, -, -, -, -, -, inv2, -, hs2n, -, -, -, -, -, hrk2⟩ :=
          deps.timers_spec inv1 hge
        exact ⟨s2, q2, .due hge htm, inv2, hs2n, hrk2⟩
      · exact ⟨s1, cs.state.at now1.val, .early hge, inv1, rfl, le_refl _⟩
    obtain ⟨s3, q3, hpr, inv3, hrk3⟩ : ∃ s3 q3,
        LinkEffect.PreparePrune Mem s2 s1.now s3 ∧
        StateInv c s3 q3 ∧ deps.rank s3 ≤ deps.rank s2 := by
      by_cases hpos : s2.owed_len > 0#usize
      · have : s1.now = s2.now := hs2_now.symm; rw [this]
        obtain ⟨s3, -, q3, hpr, -, -, -, -, -, -, inv3, -, -, -, -, -, -, -, hrk3, -⟩ :=
          deps.prune_owed_spec inv2
        exact ⟨s3, q3, .owed hpos hpr, inv3, hrk3⟩
      · exact ⟨s2, q2, .empty hpos, inv2, le_refl _⟩
    have settle : LinkEffect.PrepareSettle Mem s now s1 s2 s3 :=
      { advance := LinkLayerState.advance_spec s now, timers := htm, prune := hpr }
    by_cases hheld : LinkEffect.deferredAt s3.deferred s3.now = true
    · obtain ⟨-, held⟩ := run.held_of settle hheld
      rcases held.eq_or_due with rfl | ⟨_, _, -, -, -, -, hd_ok, rfl⟩
      · exact Nat.le_trans hrk3 (Nat.le_trans hrk2 hrk1)
      · exact Nat.le_trans (deps.rank_next_due_le inv3.own_len_le hd_ok)
          (Nat.le_trans hrk3 (Nat.le_trans hrk2 hrk1))
    have hdef : LinkEffect.deferredAt s3.deferred s3.now = false := by simpa using hheld
    have howed0 : s3.owed_len = 0#usize := by
      by_contra hne
      obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s3.owed.to_slice s3.owed_start
          (by simp [Slice.length, Array.val_to_slice, s3.owed.property]; exact inv3.owed_start_lt))
      obtain ⟨n, owed_len_of_post⟩ := LinkLayerNdWire.owed_len_of_spec item
      cases (run.owed_of settle hdef hne (mem_owed_ref s3.owed) hitem owed_len_of_post.run).1
    obtain ⟨s3d, inv3d, hrk3d, hreq_branch⟩ : ∃ s3d, StateInv c s3d q3 ∧
        deps.rank s3d ≤ deps.rank s3 ∧ LinkEffect.PrepareArp Mem s1.now s3d none s' := by
      by_cases hge : s1.now >= s3.due
      · obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ :=
          LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
        by_cases hpos : len > 0#usize
        · cases (run.nd_of settle hdef howed0 hge nd_ready_len_post.len_run hpos).1
        · obtain ⟨d, hd_ok, hd_bound, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
          exact ⟨{ s3 with due := d }, inv3.with_due hd_bound,
            deps.rank_next_due_le inv3.own_len_le hd_ok,
            run.due_of settle hdef howed0 hge nd_ready_len_post.len_run hpos hd_ok⟩
      · exact ⟨s3, inv3, le_refl _, run.idle_of settle hdef howed0 hge⟩
    cases hreq_branch with
    | quiet _ =>
      exact Nat.le_trans hrk3d (Nat.le_trans hrk3 (Nat.le_trans hrk2 hrk1))
    | request _ hrequest =>
      exact Nat.le_trans (deps.rank_request_header_none_le inv3d hrequest)
        (Nat.le_trans hrk3d (Nat.le_trans hrk3 (Nat.le_trans hrk2 hrk1)))
  · intro s l _ now s' s'' w hrel hprep hpull hwake hw_ne hhalf
    obtain ⟨cs, body⟩ := hrel
    let deps := LinkLayerNdBridge.topDeps (effectiveConfig c₀ cs)
    rw [linkConfig_clock_eq_max body.runs body.inv now] at hhalf ⊢
    exact deps.wake_step_progress now s' s'' w body.inv body.solicit_at hprep hpull hwake hw_ne hhalf
  · intro s _ _ now hd s' out s'' out' hrel hprep hout hemit
    obtain ⟨cs, body⟩ := hrel
    let deps := LinkLayerNdBridge.topDeps (effectiveConfig c₀ cs)
    have hlt := (prepare_some_burst_lt deps now hd body.inv body.solicit_at hprep).1 out s'' out' hout hemit
    have hb := LinkLayerWakeProgress.dadRetryRank_lt s''
    rw [show (2 : Nat) ^ 67 = 147573952589676412928 by norm_num] at hb
    dsimp only; omega
  · intro s _ _ now hd s' f s'' hrel hprep huns
    obtain ⟨cs, body⟩ := hrel
    let deps := LinkLayerNdBridge.topDeps (effectiveConfig c₀ cs)
    have hb := LinkLayerWakeProgress.dadRetryRank_lt s''
    rw [show (2 : Nat) ^ 67 = 147573952589676412928 by norm_num] at hb
    dsimp only
    rcases (prepare_some_burst_lt deps now hd body.inv body.solicit_at hprep).2.1 f s'' huns with hlt | ⟨hle, hrr, -⟩
    · omega
    · omega

/-- Full `Machines.Calls.MeetsRfc` theorem for `LinkConfigRel c₀` over `linkConfigRfc c₀`
(IPv6-capable Ethernet links). -/
theorem linkConfigRel_meets_rfc (c₀ : _root_.Link.Calls.Config) :
    Machines.Calls.MeetsRfc linkTakes linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (max 60 (14 + c₀.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (LinkConfigRel c₀)
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c₀.station.deviceMtu)) := by
  rw [← linkReading_eq_core]
  exact
    { kept := fun ⟨_, body⟩ => body.kept
      arrive := fun now b hrel => by
        obtain ⟨a, s', ha, hh, hdisj⟩ := linkConfigRel_arrive_spec now b hrel
        rcases hdisj with ⟨es, hr, hat, hon, hhe, hrf⟩ | h2
        · exact ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hr, hat, hon, hhe, hrf⟩⟩
        · exact ⟨a, s', ha, hh, Or.inr h2⟩
      call := fun now call hadm hrel => linkConfigRel_call_spec now call hadm hrel
      pull := fun now hrel => linkConfigRel_pull_spec now hrel
      header := fun rq hrel => linkConfigRel_header_spec LinkLayerNdBridge.topDeps rq hrel
      want := fun now rq hrel => linkConfigRel_want_spec now rq hrel
      prepare := fun now hrel => linkConfigRel_prepare_spec LinkLayerNdBridge.topDeps now hrel
      unblocked := fun hrel => linkConfigRel_unblocked_spec hrel
      wake := fun hrel => linkConfigRel_wake_spec hrel
      progress := linkConfigRel_progress_spec c₀ }

/-- Bundle-typed `MeetsRfc` adapter matching `ParametricJoinedBundle.m₁`
(`StackHeadlineJoin.linkApi`, `linkMaxFrameFor deviceMtu`, `linkSizedDownFor deviceMtu`). -/
theorem linkConfigRel_meets_rfc_for_bundle {c₀ : _root_.Link.Calls.Config}
    (deviceMtu : U32) (hmtu : c₀.station.deviceMtu = deviceMtu.val) :
    Machines.Calls.MeetsRfc linkTakes StackHeadlineJoin.linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) (fun _ _ => True) (LinkConfigRel c₀)
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) := by
  have hbound : max 60 (14 + c₀.station.deviceMtu) = _root_.Link.Calls.linkMaxFrameFor deviceMtu := by
    simp [_root_.Link.Calls.linkMaxFrameFor, hmtu]
  have hdown : _root_.Link.Calls.linkSizedDownFor deviceMtu =
      (fun (_ : fictionet_interface_frames.Device) (n : Nat) =>
        n ≤ max 60 (14 + c₀.station.deviceMtu)) := by
    funext _ n; simp [_root_.Link.Calls.linkSizedDownFor, _root_.Link.Calls.linkMaxFrameFor, hmtu]
  rw [← hbound, hdown]
  exact linkConfigRel_meets_rfc c₀

/-- Constructor start theorem for `LinkConfigRel` under the explicit IPv6-capable
Ethernet medium scope (`medium = .Ethernet ∧ 1280 ≤ deviceMtu.val`). -/
theorem linkConfigRel_start_of_new
    (config : fictionet_layer_link.memory.Config)
    (arenas : fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize)
      (Std.Array fictionet_layer_link.OwedUp 32#usize))
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array Std.U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    (s₀ : StackDriven.LinkState)
    (hEth : medium = .Ethernet)
    (h1280 : 1280 ≤ deviceMtu.val)
    (start : fictionet_layer_link.Link.new Mem config arenas medium address sources deviceMtu = ok (some s₀)) :
    let c₀ := _root_.Link.Calls.linkLayerConfig address sources.nd false
      fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
      config.unreachable_ms config.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces
        Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
      deviceMtu
    c₀.station.deviceMtu = deviceMtu.val ∧
    LinkConfigRel c₀ s₀ [] [] ∧
    Machines.Calls.MeetsRfc linkTakes StackHeadlineJoin.linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) (fun _ _ => True) (LinkConfigRel c₀)
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) := by
  subst hEth
  have hrouters_eq : max 2
      (_root_.Link.Calls.linkRouterPlaces
        Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6) = 2 := by
    change max 2 (max 2 arenas.routers6.to_slice.val.length) = 2
    simp [Array.val_to_slice, arenas.routers6.property]
  obtain ⟨individual, -, hsol_max, hrm_fn, q₀, hrun₀, hkept₀, inv₀⟩ :=
    new_ok_refines_eth config arenas address sources deviceMtu h1280 s₀ start
  obtain ⟨rm, st', hsam, -⟩ := LinkEffect.Nd.first_sample_spec sources.nd
  have hrm_eq : s₀.nd.reachable_ms = rm := hrm_fn rm st' hsam
  have hcfg_eq : linkCfg address individual s₀.nd.reachable_ms.val s₀.unreachable_ms.val
      s₀.upward_notices.val deviceMtu.val =
      _root_.Link.Calls.linkLayerConfig address sources.nd false nd.sample_from KEEP_MS
        config.unreachable_ms config.upward_notices nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
        deviceMtu := by
    rw [hrm_eq, ← LinkEffect.link_new_unreachable_ms _ config arenas _ address sources deviceMtu s₀ start,
      ← LinkEffect.link_new_upward_notices _ config arenas _ address sources deviceMtu s₀ start]
    exact linkCfg_eq_linkLayerConfig address sources.nd individual rm s₀.unreachable_ms
      s₀.upward_notices _ hrouters_eq deviceMtu st' hsam
  have hq0_eq : q₀ = _root_.Link.Calls.State.initial
      (linkCfg address individual s₀.nd.reachable_ms.val s₀.unreachable_ms.val s₀.upward_notices.val deviceMtu.val) := by
    generalize hl : ([] : List _root_.Link.Calls.Ev) = l₀ at hrun₀
    cases hrun₀ with
    | nil h => exact h
    | snoc _ _ => simp at hl
  have hsol₀ : SolicitAtInv s₀ := fun h => absurd hsol_max h
  have hfresh₀ : ∀ ea ∈ q₀.arp.table,
      q₀.arp.clock < ea.2 +
        (linkCfg address individual s₀.nd.reachable_ms.val s₀.unreachable_ms.val
          s₀.upward_notices.val deviceMtu.val).station.timeout := by
    intro ea hea; rw [hq0_eq] at hea; simp [_root_.Link.Calls.State.initial] at hea
  have htop₀ : TopRel
      (linkCfg address individual s₀.nd.reachable_ms.val s₀.unreachable_ms.val
        s₀.upward_notices.val deviceMtu.val) s₀ [] [] :=
    ⟨q₀, hrun₀, hkept₀, inv₀, hsol₀,
      ⟨new_resolution_capacity config arenas .Ethernet address sources deviceMtu s₀ start, hfresh₀⟩,
      quiet_of_no_deferral (by rw [hq0_eq]; rfl), nsLate_of_no_deferral (by rw [hq0_eq]; rfl),
      quietNext_of_no_deferral (by rw [hq0_eq]; rfl)⟩
  have hmtu_eq : (linkCfg address individual s₀.nd.reachable_ms.val s₀.unreachable_ms.val
      s₀.upward_notices.val deviceMtu.val).station.deviceMtu = deviceMtu.val := rfl
  rw [← hcfg_eq]
  exact ⟨hmtu_eq, by simpa using LinkConfigRel.of_topRel htop₀,
    linkConfigRel_meets_rfc_for_bundle deviceMtu hmtu_eq⟩

/-- IPv6 MTU handoff (`ParametricJoinedBundle.hand₁`) for IPv6-capable Ethernet `LinkConfigRel c₀`. -/
theorem linkConfigRel_hands_v6_ok {c₀ : _root_.Link.Calls.Config}
    (deviceMtu : U32) (h1280 : 1280 ≤ deviceMtu.val) :
    HandsOff (fun s h => ∃ l, LinkConfigRel c₀ s l h) (StackTcpHandOff.linkV6Ok deviceMtu) :=
  fun _ _ _ _ _ _ _ _ => h1280

/-- `Link.resolving_v6` preserves `LinkConfigRel c₀` and appends the optional resolution token. -/
theorem linkConfigRel_resolving_v6 {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (hrel : LinkConfigRel c₀ s l h)
    (request : fictionet_interface_packets.Frame U32) :
    ∃ token,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem s request =
        ok (token, s) ∧
      LinkConfigRel c₀ s l (h ++ token.toList.map fun t => Ev.resolving t.val) := by
  obtain ⟨token, run, _⟩ := LinkEffect.resolving_v6_read s request
  refine ⟨token, run, ?_⟩
  cases token with
  | none => simpa using hrel
  | some t =>
    obtain ⟨cs, body⟩ := hrel
    have prior := body.kept
    refine ⟨cs, { body with kept := ⟨prior.allowed, ?_, ?_, ?_, ?_⟩ }⟩
    · simpa [tookBelow_append, tookBelow] using prior.below
    · simpa [tookAbove_append, tookAbove] using prior.above
    · simpa using prior.up
    · simpa using prior.down

/-- Link-IP `JoinResolution` (`ParametricJoinedBundle.resi`) for `LinkConfigRel c₀`. -/
theorem link_config_ip_resolution
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c₀ : _root_.Link.Calls.Config)
    (hosts : FictionetSpec.Ip.Host.Whole.Hosts)
    (ipConfig : fictionet_layer_ip.Config) (addresses4 : List fictionet_layer_ip.Cidr4)
    (groups4 : List U32) (groups6 : List U128) (initial : FictionetSpec.Ip.Host.Whole.State → Prop)
    (okTime : U64 → Prop) :
    JoinResolution
      (fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
        LinkLayerState.Mem)
      (fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
        mem)
      (fun s h => ∃ l, LinkConfigRel c₀ s l h)
      (fun s h => ∃ l, IpLayerTop.IpRelHosts mem hosts ipConfig addresses4 groups4 groups6 initial s l h)
      okTime where
  takeFailed := by
    rintro s h related
    exact ⟨none, s, rfl, by simpa using related⟩
  failed := by
    rintro _ _ _ s h _ token _ _ _ ⟨l, related⟩
    exact ⟨s, rfl, l, related.record_failed token.val⟩
  resolving := by
    rintro s h request ⟨l, related⟩
    obtain ⟨token, read, after⟩ := linkConfigRel_resolving_v6 related request
    exact ⟨token, s, read, l, after⟩
  waiting := by
    intro _ _ _ s next _ _ _ _ _ token _ _ deferred kept _ _ _
    obtain ⟨log, related⟩ := kept
    exact ⟨s, next, rfl, deferred, log, related.record_waiting token.val⟩

/-- Every `LinkConfigRel c₀` state is Ethernet (`s.medium = .Ethernet`) and `LinkCoherent`. -/
theorem linkConfigRel_linkCoherent {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (hrel : LinkConfigRel c₀ s l h) :
    s.medium = .Ethernet ∧ LinkLayerArp.LinkCoherent s := by
  obtain ⟨_, body⟩ := hrel
  exact ⟨body.inv.medium, LinkLayerArp.LinkCoherent.of_stateInv body.inv⟩

/-- Explicit clock-recovery boundary theorem: starting from `LinkConfigRel c₀`
(lifted to `LinkClockRel`), any direct `applyLinkRoutesCall` step preserves
`LinkClockRel`, and any subsequent native `Link.advance` at `pollNow` reaching
`nextTarget ≤ facade.MAX_INSTANT_MS` recovers full `LinkConfigRel c₀` where
`linkConfigRel_meets_rfc` resumes. -/
theorem linkConfigRel_routes_and_clock_recovery {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (hrel : LinkConfigRel c₀ s l h) (lc : LinkRoutesCall)
    (hmono : match lc with
      | .request6 reqNow (.Install _ _ _ _) => s.now.val ≤ reqNow.val
      | _ => True) :
    let nextTarget : U64 := match lc with
      | .request6 reqNow (.Install _ _ _ _) => reqNow
      | _ => s.now
    ∃ s' es, applyLinkRoutesCall s lc = ok s' ∧ s'.now = s.now ∧
      LinkClockRel c₀ s' nextTarget (l ++ es) h ∧
      (∀ pollNow : U64, nextTarget.val ≤ pollNow.val → nextTarget ≤ fictionet_stack.facade.MAX_INSTANT_MS →
        ∃ (s'' : StackDriven.LinkState) (es_adv : List _root_.Link.Calls.Ev),
          Link.advance StackEffect.Tx.linkMem s' pollNow = ok s'' ∧
          s''.now = Machines.callNow pollNow ∧
          LinkConfigRel c₀ s'' (l ++ es ++ es_adv.map LinkConfigEv.normal) h) := by
  intro nextTarget
  have ownClock : s.now.val < s.now.val → EmptySpaced s := fun behind => absurd behind (Nat.lt_irrefl _)
  have hStep : ∃ s' es, applyLinkRoutesCall s lc = ok s' ∧ s'.now = s.now ∧
      LinkClockRel c₀ s' nextTarget (l ++ es) h := by
    cases lc with
    | address4 rq =>
      exact (LinkClockRel.of_linkConfigRel hrel).applyLinkRoutesCall_step ownClock (.address4 rq) trivial
    | setIpv4Broadcasts bs =>
      exact (LinkClockRel.of_linkConfigRel hrel).applyLinkRoutesCall_step ownClock (.setIpv4Broadcasts bs) trivial
    | request6 reqNow rq =>
      cases rq with
      | Install a anyc pref val =>
        exact (LinkClockRel.of_linkConfigRel hrel).applyLinkRoutesCall_step ownClock
          (.request6 reqNow (.Install a anyc pref val)) hmono
      | Withdraw a =>
        exact (LinkClockRel.of_linkConfigRel hrel).applyLinkRoutesCall_step ownClock
          (.request6 reqNow (.Withdraw a)) trivial
  obtain ⟨s', es, hstep, hnow, hclkRel⟩ := hStep
  refine ⟨s', es, hstep, hnow, hclkRel, ?_⟩
  intro pollNow hle hmax
  have hltMax := (callNow_eq_of_le_max_instant_ms hmax).1
  have hreach : nextTarget.val ≤ (Machines.callNow pollNow).val := by
    rw [Machines.callNow_val]; omega
  exact hclkRel.recover_by_advance hreach

#print axioms linkConfigRel_wake_spec
#print axioms linkConfigRel_progress_spec
#print axioms linkConfigRel_meets_rfc
#print axioms linkConfigRel_meets_rfc_for_bundle
#print axioms linkConfigRel_start_of_new
#print axioms linkConfigRel_hands_v6_ok
#print axioms linkConfigRel_resolving_v6
#print axioms link_config_ip_resolution
#print axioms linkConfigRel_linkCoherent
#print axioms linkConfigRel_routes_and_clock_recovery

end StackGlue.Poll
