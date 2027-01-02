import LinkLayer.Top.Form.Ethernet.Calls
import LinkLayer.Top.Form.Ethernet.Header
import LinkLayer.Top.Form.Ethernet.Prepare
import LinkLayer.Top.Form.LogsOwn
import TcpProtoSpec.Decide
import LinkLayer.Effect.ReceiveLimitRead

/-! # Ethernet with IPv6 meets the link's form

`linkConfigRel_meets_rfc`: `MeetsRfc` for `LinkConfigRel c₀` over `linkConfigRfc c₀`.
`linkConfigRel_start_of_new`: `Link.new` starts in the relation. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

open LinkReceiveLimit (AtLimit Unlimited meets_unlimited)

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `MeetsRfc.wake` for `LinkConfigRel c₀`. -/
theorem linkConfigRel_wake_spec {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (hrel : LinkConfigRel c₀ s l h) :
    ∃ w : U64, lm.layer.wake s = ok w ∧
      ((linkConfigRfc c₀).Recoverable l ((linkConfigRfc c₀).latest l) →
        ∀ t, ¬ (linkConfigRfc c₀).Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨cs, body⟩ := hrel
  obtain ⟨w, hw, wrun⟩ := LinkEffect.wake_effect lm.mem s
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
      have hdef : (cs.state.nd.deferrals s.now.val).isSome :=
        body.inv.deferrals_rel _ (Nat.le_succ _) (by simp [body.inv.deferred_last _ hat, LinkEffect.whenAt])
      have ht : t = s.now.val + 1 := by omega
      subst ht
      exact hnrec ((linkConfig_not_overdue_finishes body.inv hnm
        (body.quiet_next hdef) (by rw [body.inv.clock_eq]; omega) hperm hlive).recoverable body.runs)
  have hnot_ok : ¬ (w.val = U64.max ∨ t ≤ w.val) := by
    intro hdisj
    have hnod := LinkLayerProgress.wake_not_overdue body.inv hperm hlive hplain hnow_lt hdisj
    exact hnrec ((linkConfig_not_overdue_finishes body.inv hnm hnod
      (by rw [body.inv.clock_eq]; omega) hperm hlive).recoverable body.runs)
  push Not at hnot_ok
  exact ⟨hnot_ok.1, by omega⟩

/-- `MeetsRfc.progress` (all 6 clauses: `rank` + per-instant `burst`) for `LinkConfigRel c₀`. -/
theorem linkConfigRel_progress_spec (c₀ : _root_.Link.Calls.Config) :
    ∃ (rank burst : lm.State → Nat),
      (∀ {s l h} (now : U64) s', LinkConfigRel c₀ s l h → lm.takes.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', LinkConfigRel c₀ s l h → lm.takes.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', LinkConfigRel c₀ s l h → lm.layer.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        LinkConfigRel c₀ s l h → lm.layer.prepare s now = ok (none, s') →
        lm.takes.pull s' now = ok (.Nothing, s'') →
        lm.layer.wake s' = ok w → w.val ≠ U64.max →
        (linkConfigRfc c₀).clock l now < U64.max / 2 →
        (linkConfigRfc c₀).clock l now < w.val ∧
          ∃ o'' s3, lm.layer.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, lm.takes.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, lm.layer.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                lm.takes.pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        LinkConfigRel c₀ s l h → lm.layer.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → lm.layer.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        LinkConfigRel c₀ s l h → lm.layer.prepare s now = ok (some hd, s') →
        lm.layer.unsent s' now f = ok s'' →
        burst s'' < burst s) := by
  refine ⟨LinkLayerWakeProgress.wakeRank,
    fun s => LinkLayerWakeProgress.linkBurst s * 147573952589676412928 +
      LinkLayerWakeProgress.dadRetryRank s,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s _ _ now s' _ hpull
    exact absurd hpull (pull_ne_taken s now s')
  · intro s _ _ now s' hrel hpull
    obtain ⟨cs, body⟩ := hrel
    let deps := LinkLayerNdBridge.topDeps (lm := lm) (effectiveConfig c₀ cs)
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull lm.mem s now = _ at hpull
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at hpull
    by_cases hfast : (s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfast), ok.injEq, Prod.mk.injEq] at hpull
      obtain ⟨-, rfl⟩ := hpull; exact le_refl _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfast)] at hpull
      obtain ⟨p, s1, _, _, post⟩ := pull_owed_spec deps body.inv body.solicit_at now
      rw [post.run, ok.injEq, Prod.mk.injEq] at hpull
      obtain ⟨rfl, rfl⟩ := hpull
      exact post.rank_le rfl
  · intro s _ _ now s' ⟨cs, body⟩ hprep
    exact (LinkLayerNdBridge.topDeps (lm := lm) (effectiveConfig c₀ cs)).rank_prepare_none_le body.inv hprep
  · intro s l _ now s' s'' w hrel hprep hpull hwake hw_ne hhalf
    obtain ⟨cs, body⟩ := hrel
    let deps := LinkLayerNdBridge.topDeps (lm := lm) (effectiveConfig c₀ cs)
    rw [linkConfig_clock_eq_max body.runs body.inv now] at hhalf ⊢
    exact deps.wake_step_progress now s' s'' w body.inv body.solicit_at hprep hpull hwake hw_ne hhalf
  · intro s _ _ now hd s' out s'' out' hrel hprep hout hemit
    obtain ⟨cs, body⟩ := hrel
    let deps := LinkLayerNdBridge.topDeps (lm := lm) (effectiveConfig c₀ cs)
    have hlt := emit_burst_lt deps body.inv body.cap_fresh.1 hprep hout hemit
    have hb := LinkLayerWakeProgress.dadRetryRank_lt s''
    rw [show (2 : Nat) ^ 67 = 147573952589676412928 by norm_num] at hb
    dsimp only; omega
  · intro s _ _ now hd s' f s'' hrel hprep huns
    obtain ⟨cs, body⟩ := hrel
    let deps := LinkLayerNdBridge.topDeps (lm := lm) (effectiveConfig c₀ cs)
    have hb := LinkLayerWakeProgress.dadRetryRank_lt s''
    rw [show (2 : Nat) ^ 67 = 147573952589676412928 by norm_num] at hb
    dsimp only
    have := unsent_burst_lt deps body.inv body.solicit_at body.cap_fresh.1 hprep huns
    omega

/-- What each call of an Ethernet link with IPv6 gives and logs. -/
theorem linkConfigRel_logsOwn (c₀ : _root_.Link.Calls.Config) :
    LogsOwn (lm := lm) c₀ _root_.Link.Calls.linkReading (LinkConfigRel c₀) := by
  rw [← linkReading_eq_core]
  exact
    { kept := fun ⟨_, body⟩ => body.kept
      arrive := fun now b rel fits => by
        obtain ⟨a, s', ran, hands, ⟨es, after, at_, on, -, rest⟩ | ⟨done, owes, control, es, -, left⟩⟩ := linkConfigRel_arrive_spec now b rel fits
        · exact ⟨a, s', ran, hands, .inl ⟨es, fun _ => after, at_, on, rest⟩⟩
        · exact ⟨a, s', ran, hands, .inr ⟨done, owes, control, es, left⟩⟩
      call := fun now q rel => linkConfigRel_call_spec now q trivial rel
      pull := linkConfigRel_pull_spec
      header := linkConfigRel_header_spec LinkLayerNdBridge.topDeps
      want := linkConfigRel_want_spec
      prepare := linkConfigRel_prepare_spec LinkLayerNdBridge.topDeps
      unblocked := linkConfigRel_unblocked_spec
      wake := linkConfigRel_wake_spec
      progress := linkConfigRel_progress_spec c₀ }

/-- Ethernet with IPv6 meets the rules, whatever its receive limit. -/
theorem linkConfigRel_meets_rfc (c₀ : _root_.Link.Calls.Config) (limit : Usize) :
    Machines.Calls.MeetsRfc lm.takes linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (max 60 (14 + c₀.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (AtLimit limit (LinkConfigRel c₀))
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c₀.station.deviceMtu))
      (arrivalEvidence := some fun frame => frame.bytes.length ≤ limit.val) :=
  (linkConfigRel_logsOwn c₀).meets limit

/-- An Ethernet link with IPv6 meets the rules, and logs only events of the link's own form after `l₀`. -/
theorem linkConfigRel_normal_meets_rfc_for_bundle {c₀ : _root_.Link.Calls.Config}
    (deviceMtu : U32) (hmtu : c₀.deviceMtu = deviceMtu.val) (l₀ : List LinkConfigEv) :
    Machines.Calls.MeetsRfc lm.takes linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) (fun _ _ => True)
      (fun s l h => Unlimited (LinkConfigRel c₀) s l h ∧
        (l₀ <+: l → ∀ e ∈ l.drop l₀.length, ∃ ev, e = LinkConfigEv.normal ev))
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) :=
  (linkConfigRel_logsOwn c₀).meets_since deviceMtu (fun ⟨_, body⟩ =>
    body.inv.station_device_mtu_eq.trans (body.inv.device_mtu_eq.symm.trans hmtu)) l₀

/-- Bundle-typed `MeetsRfc` adapter matching `ParametricJoinedBundle.m₁`
(`linkApi`, `linkMaxFrameFor deviceMtu`, `linkSizedDownFor deviceMtu`). -/
theorem linkConfigRel_meets_rfc_for_bundle {c₀ : _root_.Link.Calls.Config}
    (deviceMtu : U32) (hmtu : c₀.station.deviceMtu = deviceMtu.val) :
    Machines.Calls.MeetsRfc lm.takes linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) (fun _ _ => True) (Unlimited (LinkConfigRel c₀))
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) := by
  have hbound : max 60 (14 + c₀.station.deviceMtu) = _root_.Link.Calls.linkMaxFrameFor deviceMtu := by
    simp [_root_.Link.Calls.linkMaxFrameFor, hmtu]
  have hdown : _root_.Link.Calls.linkSizedDownFor deviceMtu =
      (fun (_ : fictionet_interface_frames.Device) (n : Nat) =>
        n ≤ max 60 (14 + c₀.station.deviceMtu)) := by
    funext _ n; simp [_root_.Link.Calls.linkSizedDownFor, _root_.Link.Calls.linkMaxFrameFor, hmtu]
  rw [← hbound, hdown]
  exact meets_unlimited (linkConfigRel_meets_rfc c₀)

/-- Constructor start theorem for `LinkConfigRel` under the explicit IPv6-capable
Ethernet medium scope (`medium = .Ethernet ∧ 1280 ≤ deviceMtu.val`). -/
theorem linkConfigRel_start_of_new
    (config : fictionet_layer_link.memory.Config)
    (arenas : lm.Arenas)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array Std.U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    (s₀ : lm.State)
    (hEth : medium = .Ethernet)
    (h1280 : 1280 ≤ deviceMtu.val)
    (start : fictionet_layer_link.Link.new lm.mem config arenas medium address sources deviceMtu = ok (some s₀)) :
    let c₀ := _root_.Link.Calls.linkLayerConfig address sources.nd false
      fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
      config.unreachable_ms config.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces
        lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
      arenas.owed_up.val.length deviceMtu
    c₀.station.deviceMtu = deviceMtu.val ∧
    Unlimited (LinkConfigRel c₀) s₀ [] [] ∧
    Machines.Calls.MeetsRfc lm.takes linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) (fun _ _ => True) (Unlimited (LinkConfigRel c₀))
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) := by
  subst hEth
  have hrouters_eq : max 2
      (_root_.Link.Calls.linkRouterPlaces
        lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6) = 2 := by
    change max 2 (max 2 arenas.routers6.to_slice.val.length) = 2
    simp [Array.val_to_slice, arenas.routers6.property]
  obtain ⟨individual, -, hsol_max, hrm_fn, q₀, hrun₀, hkept₀, inv₀⟩ :=
    new_ok_refines_eth config arenas address sources deviceMtu h1280 s₀ start
  obtain ⟨rm, st', hsam, -⟩ := LinkEffect.Nd.first_sample_spec sources.nd
  have hrm_eq : s₀.nd.reachable_ms = rm := hrm_fn rm st' hsam
  have hcfg_eq : linkCfg address individual s₀.nd.reachable_ms.val s₀.unreachable_ms.val
      s₀.upward_notices.val s₀.owed_up.val.length deviceMtu.val =
      _root_.Link.Calls.linkLayerConfig address sources.nd false nd.sample_from KEEP_MS
        config.unreachable_ms config.upward_notices nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
        arenas.owed_up.val.length deviceMtu := by
    rw [hrm_eq, ← LinkEffect.link_new_unreachable_ms _ config arenas _ address sources deviceMtu s₀ start,
      ← LinkEffect.link_new_upward_notices _ config arenas _ address sources deviceMtu s₀ start,
          (new_places start).notices]
    exact linkCfg_eq_linkLayerConfig address sources.nd individual rm s₀.unreachable_ms
      s₀.upward_notices _ _ hrouters_eq deviceMtu st' hsam
  have hq0_eq : q₀ = _root_.Link.Calls.State.initial
      (linkCfg address individual s₀.nd.reachable_ms.val s₀.unreachable_ms.val s₀.upward_notices.val s₀.owed_up.val.length deviceMtu.val) := by
    generalize hl : ([] : List _root_.Link.Calls.Ev) = l₀ at hrun₀
    cases hrun₀ with
    | nil h => exact h
    | snoc _ _ => simp at hl
  have hsol₀ : SolicitAtInv s₀ := fun h => absurd hsol_max h
  have hfresh₀ : ∀ ea ∈ q₀.arp.table,
      q₀.arp.clock < ea.2.merged +
        (linkCfg address individual s₀.nd.reachable_ms.val s₀.unreachable_ms.val
          s₀.upward_notices.val s₀.owed_up.val.length deviceMtu.val).station.timeout := by
    intro ea hea; rw [hq0_eq] at hea; simp [_root_.Link.Calls.State.initial] at hea
  have htop₀ : TopRel
      (linkCfg address individual s₀.nd.reachable_ms.val s₀.unreachable_ms.val
        s₀.upward_notices.val s₀.owed_up.val.length deviceMtu.val) s₀ [] [] :=
    ⟨q₀, hrun₀, hkept₀, inv₀, hsol₀,
      ⟨new_resolution_capacity config arenas .Ethernet address sources deviceMtu s₀ start, hfresh₀⟩,
      quiet_of_no_deferral (by rw [hq0_eq]; rfl), nsLate_of_no_deferral (by rw [hq0_eq]; rfl),
      quietNext_of_no_deferral (by rw [hq0_eq]; rfl)⟩
  have hmtu_eq : (linkCfg address individual s₀.nd.reachable_ms.val s₀.unreachable_ms.val
      s₀.upward_notices.val s₀.owed_up.val.length deviceMtu.val).station.deviceMtu = deviceMtu.val := rfl
  rw [← hcfg_eq]
  exact ⟨hmtu_eq, ⟨by simpa using LinkConfigRel.of_topRel htop₀ fun _ => nofun,
      LinkEffect.new_receive_limit start⟩,
    linkConfigRel_meets_rfc_for_bundle deviceMtu hmtu_eq⟩

/-- `Link.resolving_v6` preserves `LinkConfigRel c₀` and appends the optional resolution token. -/
theorem linkConfigRel_resolving_v6 {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (hrel : LinkConfigRel c₀ s l h)
    (request : fictionet_interface_packets.Frame U32) :
    ∃ token,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 lm.mem s request =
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

/-- Every `LinkConfigRel c₀` state is Ethernet (`s.medium = .Ethernet`) and `LinkCoherent`. -/
theorem linkConfigRel_linkCoherent {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (hrel : LinkConfigRel c₀ s l h) :
    s.medium = .Ethernet ∧ LinkLayerArp.LinkCoherent s := by
  obtain ⟨_, body⟩ := hrel
  exact ⟨body.inv.medium, LinkLayerArp.LinkCoherent.of_stateInv body.inv⟩

end LinkLayerForm
