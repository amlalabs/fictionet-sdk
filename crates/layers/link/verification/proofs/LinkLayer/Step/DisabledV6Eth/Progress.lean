import LinkLayer.Step.DisabledV6Eth.Prepare
import LinkLayer.Top.AtLimit
import LinkLayer.Effect.Constants


/-! # Disabled Ethernet proof: Progress -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

open LinkReceiveLimit (AtLimit meets_at_limit)

set_option autoImplicit false

namespace LinkLayerDisabledV6Eth

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `MeetsRfc.progress` for `DisabledV6EthRel` (lifted directly from `deps` on `shadowLink s`). -/
theorem disabled_progress {c : _root_.Link.Calls.Config} (deps : TopDeps (lm := lm) (shadowCfg c)) :
    ∃ (rank burst : lm.State → Nat),
      (∀ {s l h} (now : U64) s', DisabledV6EthRel c s l h → lm.takes.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', DisabledV6EthRel c s l h → lm.takes.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', DisabledV6EthRel c s l h → lm.layer.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        DisabledV6EthRel c s l h → lm.layer.prepare s now = ok (none, s') →
        lm.takes.pull s' now = ok (.Nothing, s'') →
        lm.layer.wake s' = ok w → w.val ≠ U64.max →
        (_root_.Link.Calls.rfc c).clock l now < U64.max / 2 →
        (_root_.Link.Calls.rfc c).clock l now < w.val ∧
          ∃ o'' s3, lm.layer.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, lm.takes.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, lm.layer.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                lm.takes.pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        DisabledV6EthRel c s l h → lm.layer.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → lm.layer.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        DisabledV6EthRel c s l h → lm.layer.prepare s now = ok (some hd, s') →
        lm.layer.unsent s' now f = ok s'' →
        burst s'' < burst s) := by
  refine ⟨fun s => deps.rank (shadowLink s),
    fun s => LinkLayerWakeProgress.linkBurst (shadowLink s) * 147573952589676412928 +
      LinkLayerWakeProgress.dadRetryRank (shadowLink s), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s l h now s' _ hpull
    exact absurd hpull (pull_ne_taken s now s')
  · intro s l h now s' hrel hpull
    obtain ⟨q, -, -, inv⟩ := hrel
    obtain ⟨hpull_sh, -⟩ := pull_shadow_comm inv now .Nothing s' hpull
    change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull lm.mem (shadowLink s) now = _ at hpull_sh
    by_cases hfast : LinkEffect.Quiet (shadowLink s) now
    · rw [LinkEffect.pull_quiet lm.mem hfast, ok.injEq, Prod.mk.injEq] at hpull_sh
      obtain ⟨-, heq⟩ := hpull_sh; dsimp only; rw [heq]
    · rw [LinkEffect.pull_busy lm.mem hfast] at hpull_sh
      obtain ⟨p, s1, _, _, post⟩ := pull_owed_spec deps inv.shadow inv.solicit_inv now
      rw [post.run, ok.injEq, Prod.mk.injEq] at hpull_sh
      obtain ⟨rfl, rfl⟩ := hpull_sh
      exact post.rank_le rfl
  · intro s l h now s' hrel hprep
    obtain ⟨q, -, -, inv⟩ := hrel
    obtain ⟨hprep_sh, -⟩ := prepare_shadow_comm inv now none s' hprep
    -- Reuse Clause 3 on `(shadowCfg c, shadowLink s)` via `request_header` / `advance`!
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    obtain ⟨s1, hs1_def⟩ : ∃ s1 : lm.State, s1 = { s with now := now1 } := ⟨_, rfl⟩
    have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
    have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
    have hsh_s1 : shadowLink s1 = { shadowLink s with now := now1 } := by rw [hs1_def]; rfl
    have hrk1 : deps.rank (shadowLink s1) ≤ deps.rank (shadowLink s) := by
      rw [hsh_s1]; exact deps.rank_advance_le (shadowLink s) now1 hle
    have hlt_max : now1.val < U64.max := by
      have h1 := inv.now_lt_max
      have h2 : min now.val (U64.max - 1) < U64.max := by have := u64_max_nat; omega
      omega
    have hnot_due : ¬ (now1 ≥ s.due) := by
      rw [inv.nd_empty.due_max]
      intro hge; have hge' : (core.num.U64.MAX).val ≤ now1.val := hge; rw [u64_max_val] at hge'; omega
    have hnot_due1 : ¬ ((shadowLink s1).now ≥ (shadowLink s1).due) := by rw [hsh_s1]; exact hnot_due
    have hpr_sh : LinkEffect.PreparePrune lm.mem (shadowLink s1) (shadowLink s1).now (shadowLink s1) := by
      rw [hsh_s1]
      by_cases hpos : (shadowLink s).owed_len > 0#usize
      · exact .owed hpos (prune_owed_noop hnot_due inv.shadow.owed_start_lt inv.shadow.owed_len_le inv.nd_empty.owed_no_nd)
      · exact .empty hpos
    have hsettle_sh : LinkEffect.PrepareSettle lm.mem (shadowLink s) now (shadowLink s1) (shadowLink s1) (shadowLink s1) :=
      { advance := by rw [hsh_s1]; exact advance_spec (shadowLink s) now,
        timers := .early hnot_due1, prune := hpr_sh }
    have hrun := (LinkEffect.prepare_effect lm.mem (shadowLink s) now none (shadowLink s')).mp hprep_sh
    by_cases hheld : LinkEffect.deferredAt (shadowLink s1).deferred (shadowLink s1).now = true
    · obtain ⟨-, hs'⟩ := hrun.held_of hsettle_sh hheld
      dsimp only; rw [hs'.eq_of_not_due hnot_due1]; exact hrk1
    have hdef : LinkEffect.deferredAt (shadowLink s1).deferred (shadowLink s1).now = false := by
      simpa using hheld
    have h0 := hrun.owed_len_of_none hsettle_sh hdef
    have hidle := hrun.idle_of hsettle_sh hdef h0 hnot_due1
    generalize hs'_sh_eq : shadowLink s' = s'_sh at hidle
    cases hidle with
    | quiet => dsimp only; rw [hs'_sh_eq]; exact hrk1
    | request _ hreq =>
      rw [hsh_s1] at hreq
      dsimp only; rw [hs'_sh_eq]
      exact Nat.le_trans (deps.rank_request_header_none_le (inv.shadow.tick now1 hle) hreq) (by rw [← hsh_s1]; exact hrk1)
  · intro s l h now s' s'' w hrel hprep hpull hwake hw_ne hhalf
    obtain ⟨q, hrun, hkept, inv⟩ := hrel
    rw [disabled_clock_eq_max hrun inv now] at hhalf ⊢
    obtain ⟨hprep_sh, -⟩ := prepare_shadow_comm inv now none s' hprep
    obtain ⟨o_p, s'_p, es_p, hprep_p, ⟨q_p, hrun_p, hkept_p, inv_p⟩, -⟩ :=
      disabled_prepare now ⟨q, hrun, hkept, inv⟩
    rw [hprep, ok.injEq, Prod.mk.injEq] at hprep_p
    obtain ⟨-, rfl⟩ := hprep_p
    obtain ⟨hpull_sh, -⟩ := pull_shadow_comm inv_p now .Nothing s'' hpull
    have hwake_sh : lm.layer.wake (shadowLink s') = ok w := by rw [← wake_eq_shadow]; exact hwake
    obtain ⟨hlt_w, o'', s3_sh, hprep3_sh, hdisj⟩ :=
      deps.wake_step_progress now (shadowLink s') (shadowLink s'') w inv.shadow inv.solicit_inv
        hprep_sh hpull_sh hwake_sh hw_ne hhalf
    obtain ⟨o3, s3, es3, hprep3, ⟨q3, hrun3, hkept3, inv3⟩, -⟩ :=
      disabled_prepare w ⟨q_p, hrun_p, hkept_p, inv_p⟩
    obtain ⟨hprep3_sh', -⟩ := prepare_shadow_comm inv_p w o3 s3 hprep3
    rw [hprep3_sh, ok.injEq, Prod.mk.injEq] at hprep3_sh'
    obtain ⟨rfl, hs3_sh_eq⟩ := hprep3_sh'
    refine ⟨hlt_w, o'', s3, hprep3, ?_⟩
    rcases hdisj with hsome | ⟨x, s4_sh, hpull4_sh⟩ | ⟨w'', s4_sh, hw4_sh, hw4_max, hpull4_sh⟩ | hrk
    · exact Or.inl hsome
    · right; left
      obtain ⟨p4, s4, _, hpull4, -⟩ := disabled_pull w ⟨q3, hrun3, hkept3, inv3⟩
      obtain ⟨hpull4_sh', -⟩ := pull_shadow_comm inv3 w p4 s4 hpull4
      rw [← hs3_sh_eq, hpull4_sh, ok.injEq, Prod.mk.injEq] at hpull4_sh'
      obtain ⟨rfl, -⟩ := hpull4_sh'
      exact ⟨x, s4, hpull4⟩
    · right; right; left
      obtain ⟨p4, s4, _, hpull4, -⟩ := disabled_pull w ⟨q3, hrun3, hkept3, inv3⟩
      obtain ⟨hpull4_sh', -⟩ := pull_shadow_comm inv3 w p4 s4 hpull4
      rw [← hs3_sh_eq, hpull4_sh, ok.injEq, Prod.mk.injEq] at hpull4_sh'
      obtain ⟨rfl, -⟩ := hpull4_sh'
      exact ⟨w'', s4, by rw [wake_eq_shadow, ← hs3_sh_eq]; exact hw4_sh, hw4_max, hpull4⟩
    · right; right; right
      dsimp only; rw [← hs3_sh_eq]; exact hrk
  · intro s l h now hd s' out s'' out' hrel hprep hout hemit
    obtain ⟨q, hrun, hkept, inv⟩ := hrel
    obtain ⟨hprep_sh, hd', hnd', hdue', ho', hos', hol'⟩ := prepare_shadow_comm inv now (some hd) s' hprep
    -- Obtain `DisabledV6EthInv` on `s'` via `disabled_prepare`
    obtain ⟨o_p, s'_p, _, hprep_p, ⟨q_p, _, _, inv_p⟩, -⟩ := disabled_prepare now ⟨q, hrun, hkept, inv⟩
    rw [hprep, ok.injEq, Prod.mk.injEq] at hprep_p
    obtain ⟨-, rfl⟩ := hprep_p
    obtain ⟨hemit_sh, -⟩ := emit_shadow_comm inv_p now out s'' out' hemit
    have hlt := (prepare_some_burst_lt deps now hd inv.shadow inv.solicit_inv hprep_sh).1 out (shadowLink s'') out' hout hemit_sh
    have hb := LinkLayerWakeProgress.dadRetryRank_lt (shadowLink s'')
    rw [show (2 : Nat) ^ 67 = 147573952589676412928 by norm_num] at hb
    dsimp only; omega
  · intro s l h now hd s' f s'' hrel hprep huns
    obtain ⟨q, hrun, hkept, inv⟩ := hrel
    obtain ⟨hprep_sh, -⟩ := prepare_shadow_comm inv now (some hd) s' hprep
    obtain ⟨o_p, s'_p, _, hprep_p, ⟨q_p, _, _, inv_p⟩, -⟩ := disabled_prepare now ⟨q, hrun, hkept, inv⟩
    rw [hprep, ok.injEq, Prod.mk.injEq] at hprep_p
    obtain ⟨-, rfl⟩ := hprep_p
    obtain ⟨huns_sh, -⟩ := unsent_shadow_comm inv_p now f s'' huns
    have hb := LinkLayerWakeProgress.dadRetryRank_lt (shadowLink s'')
    rw [show (2 : Nat) ^ 67 = 147573952589676412928 by norm_num] at hb
    dsimp only
    rcases (prepare_some_burst_lt deps now hd inv.shadow inv.solicit_inv hprep_sh).2.1 f (shadowLink s'') huns_sh with hlt | ⟨hle, hrr, -⟩
    · omega
    · omega

/-! ## Section 7: `disabled_v6_eth_meets_rfc` and `new_ok_disabled_v6_eth_rel` -/

/-- `disabled_v6_eth_meets_rfc`, but for what it says of an arrival. -/
theorem disabled_v6_eth_meets_rfc_but_arrive (c : _root_.Link.Calls.Config)
    (deps : TopDeps (lm := lm) (shadowCfg c)) :
    Machines.Calls.MeetsRfc lm.takes linkApi (_root_.Link.Calls.rfc c)
      _root_.Link.Calls.linkReading (max 60 (14 + c.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (DisabledV6EthRel c)
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c.station.deviceMtu))
      (arrivalEvidence := some fun _ => False) where
  kept := fun ⟨_, _, hkept, _⟩ => hkept
  arrive := fun _ _ _ none_ => none_.elim
  call := fun now call _ hrel => disabled_call now call hrel
  pull := fun now hrel => disabled_pull now hrel
  header := fun rq hrel => disabled_header rq hrel
  want := fun now rq hrel => disabled_want now rq hrel
  prepare := fun now hrel => disabled_prepare now hrel
  unblocked := fun {s _ _} hrel => by
    obtain ⟨q, hrun, hkept, inv⟩ := hrel
    exact ⟨_, LinkEffect.unblocked_eq lm.mem s, q, hrun, hkept,
      inv.mark .Never (inv.shadow.mark .Never (fun _ hn => nomatch hn) (fun _ hn => nomatch hn))⟩
  wake := fun {s l h} ⟨q, hrun, _, inv⟩ => by
    obtain ⟨w, hw, -⟩ := LinkEffect.wake_effect lm.mem s
    exact ⟨w, hw, fun _ t hnot => absurd (disabled_recoverable_any hrun inv t) hnot⟩
  progress := disabled_progress deps

/-- Ethernet without IPv6 meets the rules, whatever its receive limit. -/
theorem disabled_v6_eth_meets_rfc (c : _root_.Link.Calls.Config) (deps : TopDeps (lm := lm) (shadowCfg c)) (limit : Usize) :
    Machines.Calls.MeetsRfc lm.takes linkApi (_root_.Link.Calls.rfc c)
      _root_.Link.Calls.linkReading (max 60 (14 + c.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (AtLimit limit (DisabledV6EthRel c))
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c.station.deviceMtu))
      (arrivalEvidence := some fun frame => frame.bytes.length ≤ limit.val) :=
  meets_at_limit (disabled_v6_eth_meets_rfc_but_arrive c deps) disabled_arrive limit

/-- `Link.new` on `Medium.Ethernet` with `deviceMtu < 1280` establishes `DisabledV6EthRel`. -/
theorem new_ok_disabled_v6_eth_rel (config : memory.Config) (arenas : lm.Arenas)
    (address : Std.Array U8 6#usize) (sources : Sources)
    (routerPlaces : Nat) (hrouters : max 2 routerPlaces = 2)
    (deviceMtu : U32) (s₀ : lm.State)
    (hnew : Link.new lm.mem config arenas .Ethernet address sources deviceMtu = ok (some s₀))
    (hlt : deviceMtu.val < 1280) :
    DisabledV6EthRel (_root_.Link.Calls.linkLayerConfig address sources.nd false
      nd.sample_from KEEP_MS config.unreachable_ms config.upward_notices
      nd.REACHABLE_TIME_MS routerPlaces arenas.owed_up.val.length deviceMtu) s₀ [] [] := by
  have hnew_run := (LinkEffect.link_new_effect lm.mem config arenas .Ethernet address sources deviceMtu (some s₀)).mp hnew
  have hnew_sh : Link.new lm.mem config arenas .Ethernet address sources 1500#u32 = ok (some (shadowLink s₀)) := by
    cases hnew_run with
    | created hlay hfit hpos _ _ hval hnd hnbMut hnbFill hupMut hupFill hf =>
      rw [← hf.ndEq] at hnd
      obtain ⟨w, hw⟩ := LinkEffect.nd_new_to_run lm.mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6 arenas.destinations6 deviceMtu s₀.nd hnd
      have hnd_sh : nd.Nd.new lm.mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6 arenas.destinations6 1500#u32 =
          ok { s₀.nd with link_mtu := 1500#u32 } :=
        LinkEffect.nd_new_of_run lm.mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6 arenas.destinations6 1500#u32
          { s₀.nd with link_mtu := 1500#u32 }
          { hw with linkMtuEq := rfl }
      exact (LinkEffect.link_new_effect lm.mem config arenas .Ethernet address sources 1500#u32 (some (shadowLink s₀))).mpr
        (.created hlay hfit hpos (by decide) (by decide) hval hnd_sh hnbMut hnbFill hupMut hupFill
          { hf with
            deviceMtuEq := rfl
            ndEq := rfl })
  obtain ⟨individual, -, hsol_max, hrm_fn, q_sh₀, hrun_sh₀, -, inv_sh₀⟩ :=
    new_ok_refines_eth config arenas address sources 1500#u32 (by decide) (shadowLink s₀) hnew_sh
  obtain ⟨rm, st', hsam, -⟩ := LinkEffect.Nd.first_sample_spec sources.nd
  have hrm_eq : (shadowLink s₀).nd.reachable_ms = rm := hrm_fn rm st' hsam
  have hcfg_sh : linkCfg address individual (shadowLink s₀).nd.reachable_ms.val
      (shadowLink s₀).unreachable_ms.val (shadowLink s₀).upward_notices.val (shadowLink s₀).owed_up.val.length (1500#u32).val =
      shadowCfg (_root_.Link.Calls.linkLayerConfig address sources.nd false
        nd.sample_from KEEP_MS config.unreachable_ms config.upward_notices
        nd.REACHABLE_TIME_MS routerPlaces arenas.owed_up.val.length deviceMtu) := by
    rw [hrm_eq, ← LinkEffect.link_new_unreachable_ms _ config arenas _ address sources 1500#u32 (shadowLink s₀) hnew_sh,
      ← LinkEffect.link_new_upward_notices _ config arenas _ address sources 1500#u32 (shadowLink s₀) hnew_sh,
      (new_places hnew_sh).notices]
    exact linkCfg_eq_linkLayerConfig address sources.nd individual rm (shadowLink s₀).unreachable_ms
      (shadowLink s₀).upward_notices routerPlaces _ hrouters 1500#u32 st' hsam
  have hq0_sh : q_sh₀ = _root_.Link.Calls.State.initial (shadowCfg (_root_.Link.Calls.linkLayerConfig address sources.nd false
      nd.sample_from KEEP_MS config.unreachable_ms config.upward_notices nd.REACHABLE_TIME_MS routerPlaces arenas.owed_up.val.length deviceMtu)) := by
    rw [← hcfg_sh]
    generalize hl : ([] : List _root_.Link.Calls.Ev) = l₀ at hrun_sh₀
    cases hrun_sh₀ with
    | nil h => exact h
    | snoc _ _ => simp at hl
  rw [hcfg_sh, hq0_sh] at inv_sh₀
  have hdmtu : s₀.device_mtu = deviceMtu :=
    (LinkEffect.link_new_device_mtu lm.mem config arenas .Ethernet address sources deviceMtu s₀ hnew).1
  obtain ⟨hnd_mtu, hdue_max, hnow0, hown0, hen0, hol0, hcache0, hrouters0, hrouterTold0, hrouterNext0⟩ :
      s₀.nd.link_mtu = deviceMtu ∧ s₀.due = core.num.U64.MAX ∧ s₀.now = 0#u64 ∧
      s₀.nd.own_len = 0#usize ∧ s₀.nd.enabled = .No ∧ s₀.owed_len = 0#usize ∧
      (∀ nb ∈ s₀.nd.cache.val, nb.address = 0#u128) ∧
      (∀ r ∈ s₀.nd.routers.val, r.address = 0#u128) ∧ s₀.nd.router_told = 0#u128 ∧
      s₀.nd.router_next = 0#usize := by
    cases hnew_run with
    | created _ _ _ _ _ _ hnd _ _ _ _ hf =>
      obtain ⟨w, hw⟩ := LinkEffect.nd_new_to_run lm.mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6 arenas.destinations6 deviceMtu _ hnd
      have hcv : s₀.nd.cache.val = List.replicate s₀.nd.cache.val.length nd.NO_NEIGHBOUR6 := by
        rw [hf.ndEq, hw.cacheEq]
        have hmut : w.cacheSlice = arenas.neighbours6.to_slice ∧ w.cacheBack = arenas.neighbours6.back := by
          have := hw.cacheMut; simp [link_places] at this; exact ⟨this.1.symm, this.2.symm⟩
        rw [hmut.2]
        obtain ⟨c1, hc1, -, hc1v⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Neighbour6.Insts.CoreCloneClone arenas.neighbours6.to_slice
            nd.NO_NEIGHBOUR6 (nb6_clone_eq _))
        have hfill_eq := hw.cacheFill
        rw [hmut.1, hc1, ok.injEq] at hfill_eq
        rw [← hfill_eq]
        rw [cache_slice_length] at hc1v
        have written := (arenas.neighbours6.back_val c1 (by rw [hc1v, List.length_replicate])).trans hc1v
        rw [written, List.length_replicate]
      have hrv : s₀.nd.routers.val = List.replicate 2 nd.NO_ROUTER6 := by
        rw [hf.ndEq, hw.routersEq]
        have hmut : w.routersSlice = arenas.routers6.to_slice ∧ w.routersBack = arrayMutBack arenas.routers6 := by
          have := hw.routersMut; simp [link_places] at this; exact ⟨this.1.symm, this.2.symm⟩
        rw [hmut.2]
        obtain ⟨r1, hr1, -, hr1v⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Router6.Insts.CoreCloneClone arenas.routers6.to_slice
            nd.NO_ROUTER6 (router6_clone_eq _))
        have hfill_eq := hw.routersFill
        rw [hmut.1, hr1, ok.injEq] at hfill_eq
        rw [← hfill_eq]
        simp only [Slice.length, Array.val_to_slice, arenas.routers6.property] at hr1v
        exact (arrayMutBack_val arenas.routers6 r1 (by rw [hr1v, List.length_replicate])).trans hr1v
      refine ⟨by rw [hf.ndEq, hw.linkMtuEq], hf.dueEq, hf.nowEq, by rw [hf.ndEq, hw.ownLenEq],
        by rw [hf.ndEq, hw.enabledEq, ← Library.ok_inj (mem_is_router.symm.trans hw.isRouterEq)]; rfl, hf.owedLenEq, ?_, ?_, by rw [hf.ndEq, hw.routerToldEq],
        by rw [hf.ndEq, hw.routerNextEq]⟩
      · intro nb hnb; rw [hcv] at hnb; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hnb; simp [LinkEffect.no_neighbour6_eq]
      · intro r hr; rw [hrv] at hr; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hr; simp [LinkEffect.no_router6_eq]
  let c := _root_.Link.Calls.linkLayerConfig address sources.nd false
      nd.sample_from KEEP_MS config.unreachable_ms config.upward_notices
      nd.REACHABLE_TIME_MS routerPlaces arenas.owed_up.val.length deviceMtu
  refine ⟨_root_.Link.Calls.State.initial c, .nil rfl, ⟨⟨_, .nil rfl⟩, rfl, rfl, .nil, .nil⟩, ?_⟩
  exact
    { device_mtu_eq := by simp [_root_.Link.Calls.linkLayerConfig, hdmtu]
      station_device_mtu_eq := by simp [_root_.Link.Calls.linkLayerConfig, hdmtu]
      device_mtu_lt := by rw [hdmtu]; exact hlt
      s_link_mtu := by rw [hdmtu, hnd_mtu]
      q_link_mtu := by simp [c, _root_.Link.Calls.State.initial, _root_.Link.Calls.linkLayerConfig, hdmtu]
      q_ipv6_disabled := by simp [c, _root_.Link.Calls.State.initial, _root_.Link.Calls.linkLayerConfig, _root_.Link.Nd.minLinkMtu, hlt]
      q_missed_false := rfl
      now_lt_max := by rw [hnow0]; have := u64_max_nat; change 0 < U64.max; omega
      nd_empty :=
        { due_max := hdue_max
          own_len_zero := hown0
          cache_empty := hcache0
          routers_empty := hrouters0
          router_told_zero := hrouterTold0
          router_next_zero := hrouterNext0
          enabled_no := hen0
          solicit_at_max := hsol_max
          owed_no_nd := by intro out hout; rw [hol0] at hout; simp [ringElems] at hout
          q_own_nil := rfl
          q_dups_nil := rfl
          q_cache_none := fun _ => rfl
          q_routers_none := fun _ => rfl
          q_owedNa_nil := rfl
          q_owedNs_nil := rfl
          q_enabled_none := rfl
          q_rs_nil := rfl }
      shadow := by
        have hst_eq : shadowState (_root_.Link.Calls.State.initial c) = _root_.Link.Calls.State.initial (shadowCfg c) := by
          simp [shadowState, shadowCfg, _root_.Link.Calls.State.initial, _root_.Link.Nd.minLinkMtu]
        rw [hst_eq]; exact inv_sh₀
      cap := new_resolution_capacity config arenas .Ethernet address sources 1500#u32 (shadowLink s₀) hnew_sh
      fresh := fun ea hea => by simp [_root_.Link.Calls.State.initial] at hea }


end LinkLayerDisabledV6Eth
