import LinkLayer.Effect.Prepare
import LinkLayer.Top.AtLimit
import LinkLayer.Inv.State.Builders
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Effect.Nd.Source
import LinkLayer.Lemmas.BareIp.Inv
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Burst
import LinkLayer.Step.BareIp
import LinkLayer.Step.DisabledV6Eth
import LinkLayer.Top.Deps.Calls
import LinkLayer.Top.Deps.Header
import LinkLayer.Top.Deps.Clock
import LinkLayer.Top.Deps.Prepare
import LinkLayer.Top.Deps.Mark
import LinkLayer.Effect.Unblocked
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Top.Deps.Wake
import LinkLayer.Top.Deps.Wrap
import LinkLayer.Effect.Constants
import LinkLayer.Effect.ReceiveLimitRead

/-! # Top-level RFC refinement proof for a host's link

This file: `link_progress_spec`, `link_meets_rfc_inner`, `link_rel_of_deps`,
`link_meets_rfc_of_deps`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

open LinkReceiveLimit (AtLimit Unlimited meets_at_limit meets_unlimited)

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `MeetsRfc.progress` for `lm.State` (all 6 clauses: `rank` + per-instant `burst`). -/
theorem link_progress_spec {c : _root_.Link.Calls.Config} (deps : TopDeps (lm := lm) c) :
    ∃ (rank burst : lm.State → Nat),
      (∀ {s l h} (now : U64) s', TopRel c s l h → lm.takes.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', TopRel c s l h → lm.takes.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', TopRel c s l h → lm.layer.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        TopRel c s l h → lm.layer.prepare s now = ok (none, s') →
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
        TopRel c s l h → lm.layer.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → lm.layer.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        TopRel c s l h → lm.layer.prepare s now = ok (some hd, s') →
        lm.layer.unsent s' now f = ok s'' →
        burst s'' < burst s) := by
  refine ⟨deps.rank, fun s => LinkLayerWakeProgress.linkBurst s * 147573952589676412928 +
    LinkLayerWakeProgress.dadRetryRank s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: `pull = .Taken` is impossible!
    intro s l h now s' _ hpull
    exact absurd hpull (pull_ne_taken s now s')
  · -- Clause 2: `pull = .Nothing` never increases `rank`
    intro s l h now s' hrel hpull
    obtain ⟨q, -, -, inv, hsol, ⟨-, -⟩, -⟩ := hrel
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull lm.mem s now = _ at hpull
    by_cases hfast : LinkEffect.Quiet s now
    · rw [LinkEffect.pull_quiet lm.mem hfast, ok.injEq, Prod.mk.injEq] at hpull
      obtain ⟨-, rfl⟩ := hpull; exact le_refl _
    · rw [LinkEffect.pull_busy lm.mem hfast] at hpull
      obtain ⟨p, s1, _, _, pull_owed_post⟩ :=
        pull_owed_spec deps inv hsol now
      have hpo := pull_owed_post.run
      have hrank := pull_owed_post.rank_le
      rw [hpo, ok.injEq, Prod.mk.injEq] at hpull
      obtain ⟨rfl, rfl⟩ := hpull
      exact hrank rfl
  · -- Clause 3: `prepare = none` never increases `rank`
    intro s l h now s' hrel hprep
    obtain ⟨_, -, -, inv, -⟩ := hrel
    exact deps.rank_prepare_none_le inv hprep
  · -- Clause 4: polling at finite wake `w` makes progress
    intro s l h now s' s'' w hrel hprep hpull hwake hw_ne hhalf
    obtain ⟨q, hrun, -, inv, hsol, ⟨-, -⟩, -⟩ := hrel
    rw [clock_eq_max hrun inv now] at hhalf ⊢
    exact deps.wake_step_progress now s' s'' w inv hsol hprep hpull hwake hw_ne hhalf
  · -- Clause 5: `emit` strictly decreases `linkBurst`, so the burst
    intro s l h now hd s' out s'' out' hrel hprep hout hemit
    obtain ⟨q, -, -, inv, hsol, ⟨cap, -⟩, -⟩ := hrel
    have hlt := emit_burst_lt deps inv cap hprep hout hemit
    have hb := LinkLayerWakeProgress.dadRetryRank_lt s''
    rw [show (2 : Nat) ^ 67 = 147573952589676412928 by norm_num] at hb
    dsimp only
    omega
  · -- Clause 6: `unsent` decreases `linkBurst`, or keeps it and lowers `dadRetryRank`
    intro s l h now hd s' f s'' hrel hprep huns
    obtain ⟨q, -, -, inv, hsol, ⟨cap, -⟩, -⟩ := hrel
    have hb := LinkLayerWakeProgress.dadRetryRank_lt s''
    rw [show (2 : Nat) ^ 67 = 147573952589676412928 by norm_num] at hb
    dsimp only
    have := unsent_burst_lt deps inv hsol cap hprep huns
    omega

/-- `link_meets_rfc_inner`, but for what it says of an arrival. -/
theorem link_meets_rfc_inner_but_arrive (c : _root_.Link.Calls.Config) (deps : TopDeps (lm := lm) c) :
    Machines.Calls.MeetsRfc lm.takes linkApi (_root_.Link.Calls.rfc c)
      _root_.Link.Calls.linkReading (max 60 (14 + c.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (TopRel c)
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c.station.deviceMtu))
      (arrivalEvidence := some fun _ => False) := by
  rw [← linkReading_eq_core]
  exact
    { kept := fun ⟨_, body⟩ => body.kept
      arrive := fun _ _ _ none_ => none_.elim
      call := fun now call _ hrel => link_call_spec deps now call hrel
      pull := fun now hrel => link_pull_spec deps now hrel
      header := fun rq hrel => link_header_spec deps rq hrel
      want := fun now rq hrel => link_want_spec deps now rq hrel
      prepare := fun now hrel => link_prepare_spec deps now hrel
      unblocked := fun {s _ _} hrel =>
        ⟨_, LinkEffect.unblocked_eq lm.mem s, hrel.mark .Never (fun _ hn => nomatch hn) (fun _ hn => nomatch hn)⟩
      wake := fun hrel => link_wake_spec hrel
      progress := link_progress_spec deps }

/-- Ethernet with IPv6 meets the rules, whatever its receive limit. -/
theorem link_meets_rfc_inner (c : _root_.Link.Calls.Config) (deps : TopDeps (lm := lm) c) (limit : Usize) :
    Machines.Calls.MeetsRfc lm.takes linkApi (_root_.Link.Calls.rfc c)
      _root_.Link.Calls.linkReading (max 60 (14 + c.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (AtLimit limit (TopRel c))
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c.station.deviceMtu))
      (arrivalEvidence := some fun frame => frame.bytes.length ≤ limit.val) := by
  have others := link_meets_rfc_inner_but_arrive c deps
  rw [← linkReading_eq_core] at others ⊢
  refine meets_at_limit others (fun now b rel fits => ?_) limit
  obtain ⟨a, s', ran, hands, ⟨es, after, rest⟩ | left⟩ := link_arrive_spec deps now b rel fits
  · exact ⟨a, s', ran, hands, .inl ⟨es, fun _ => after, rest⟩⟩
  · exact ⟨a, s', ran, hands, .inr left⟩

/-! ## Section 5: the top-level theorem -/

variable (lm) in
/-- The relation `link_meets_rfc_of_deps` gives, with its form: `TopRel`
(Ethernet, MTU at least 1280), `DisabledV6EthRel` (Ethernet, MTU below 1280)
or `BareIpRel` (the IP medium), of a link with no receive limit, as `Link.new`
leaves it. -/
theorem link_rel_of_deps
    (config : fictionet_layer_link.memory.Config)
    (arenas : lm.Arenas)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array Std.U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    (s₀ : lm.State)
    (start : fictionet_layer_link.Link.new lm.mem config arenas medium address sources deviceMtu = ok (some s₀))
    (hdeps : ∀ c : _root_.Link.Calls.Config, TopDeps (lm := lm) c) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc lm.takes linkApi
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig address sources.nd
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            config.unreachable_ms
            config.upward_notices
            fictionet_layer_link.nd.REACHABLE_TIME_MS
            (_root_.Link.Calls.linkRouterPlaces
              lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
            arenas.owed_up.val.length deviceMtu))
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) ∧
      ((∃ c, Rel = Unlimited (TopRel c)) ∨ (∃ c, Rel = Unlimited (LinkLayerDisabledV6Eth.DisabledV6EthRel c)) ∨
        (∃ c, Rel = Unlimited (LinkLayerBareIp.BareIpRel c))) := by
  cases medium with
  | Ip =>
    exact ⟨Unlimited (LinkLayerBareIp.BareIpRel _),
      ⟨LinkLayerBareIp.new_ok_bare_ip_rel config arenas address sources deviceMtu s₀ _ _ start,
        LinkEffect.new_receive_limit start⟩,
      meets_unlimited (LinkLayerBareIp.bare_ip_meets_rfc _), Or.inr (Or.inr ⟨_, rfl⟩)⟩
  | Ethernet =>
    have hrouters_eq : max 2
        (_root_.Link.Calls.linkRouterPlaces
          lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6) = 2 := by
      change max 2 (max 2 arenas.routers6.to_slice.val.length) = 2
      simp [Array.val_to_slice, arenas.routers6.property]
    by_cases h1280 : 1280 ≤ deviceMtu.val
    · obtain ⟨individual, -, hsol_max, hrm_fn, q₀, hrun₀, hkept₀, inv₀⟩ :=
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
      have hq0_eq : q₀ = _root_.Link.Calls.State.initial (linkCfg address individual s₀.nd.reachable_ms.val s₀.unreachable_ms.val s₀.upward_notices.val s₀.owed_up.val.length deviceMtu.val) := by
        generalize hl : ([] : List _root_.Link.Calls.Ev) = l₀ at hrun₀
        cases hrun₀ with
        | nil h => exact h
        | snoc _ _ => simp at hl
      have hsol₀ : SolicitAtInv s₀ := fun h => absurd hsol_max h
      have hfresh₀ : ∀ ea ∈ q₀.arp.table,
          q₀.arp.clock < ea.2.merged + (linkCfg address individual s₀.nd.reachable_ms.val s₀.unreachable_ms.val s₀.upward_notices.val s₀.owed_up.val.length deviceMtu.val).station.timeout := by
        intro ea hea; rw [hq0_eq] at hea; simp [_root_.Link.Calls.State.initial] at hea
      rw [← hcfg_eq]
      exact ⟨Unlimited (TopRel (linkCfg address individual s₀.nd.reachable_ms.val s₀.unreachable_ms.val
          s₀.upward_notices.val s₀.owed_up.val.length deviceMtu.val)),
        ⟨⟨q₀, hrun₀, hkept₀, inv₀, hsol₀,
          ⟨new_resolution_capacity config arenas .Ethernet address sources deviceMtu s₀ start, hfresh₀⟩,
          quiet_of_no_deferral (by rw [hq0_eq]; rfl), nsLate_of_no_deferral (by rw [hq0_eq]; rfl),
          quietNext_of_no_deferral (by rw [hq0_eq]; rfl)⟩,
          LinkEffect.new_receive_limit start⟩,
        meets_unlimited (link_meets_rfc_inner _ (hdeps _)), Or.inl ⟨_, rfl⟩⟩
    · exact ⟨Unlimited (LinkLayerDisabledV6Eth.DisabledV6EthRel _),
        ⟨LinkLayerDisabledV6Eth.new_ok_disabled_v6_eth_rel config arenas address sources _ hrouters_eq deviceMtu s₀
            start (by omega),
          LinkEffect.new_receive_limit start⟩,
        meets_unlimited (LinkLayerDisabledV6Eth.disabled_v6_eth_meets_rfc _ (hdeps _)), Or.inr (Or.inl ⟨_, rfl⟩)⟩

variable (lm) in
/-- The refinement theorem for `Link.new`, covering both
`Medium.Ethernet` and `Medium.Ip` pass-through. -/
theorem link_meets_rfc_of_deps
    (config : fictionet_layer_link.memory.Config)
    (arenas : lm.Arenas)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array Std.U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    (s₀ : lm.State)
    (start : fictionet_layer_link.Link.new lm.mem config arenas medium address sources deviceMtu = ok (some s₀))
    (hdeps : ∀ c : _root_.Link.Calls.Config, TopDeps (lm := lm) c) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc lm.takes linkApi
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig address sources.nd
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            config.unreachable_ms
            config.upward_notices
            fictionet_layer_link.nd.REACHABLE_TIME_MS
            (_root_.Link.Calls.linkRouterPlaces
              lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
            arenas.owed_up.val.length deviceMtu))
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) :=
  let ⟨Rel, h₀, hm, _⟩ := link_rel_of_deps lm config arenas medium address sources deviceMtu s₀ start hdeps
  ⟨Rel, h₀, hm⟩

end LinkLayerTop
