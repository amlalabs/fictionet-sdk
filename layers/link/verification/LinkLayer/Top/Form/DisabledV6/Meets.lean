import LinkLayer.Top.Form.DisabledV6.Header
import LinkLayer.Top.AtLimit
import LinkLayer.Top.Form.DisabledV6.Prepare
import LinkLayer.Top.Nd.Bridge
import LinkLayer.Top.ReceiveLimit

/-! # Ethernet under MTU 1280 meets the link's form

`disabledV6EthConfigRel_meets_rfc`: `MeetsRfc` for `DisabledV6EthConfigRel c₀` over `linkConfigRfc c₀`.
`disabledV6EthConfigRel_start_of_new`: `Link.new` starts in the relation. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerArp LinkLayerTop LinkLayerDisabledV6Eth

open LinkReceiveLimit (AtLimit Unlimited meets_at_limit meets_unlimited)

set_option autoImplicit false

namespace LinkLayerForm

/-- `MeetsRfc.progress` for `DisabledV6EthConfigRel c₀` using the
configuration-independent `LinkLayerWakeProgress.wakeRank` and `linkBurst`
on `shadowLink s`. -/
theorem disabledV6EthConfigRel_progress (c₀ : _root_.Link.Calls.Config) :
    ∃ (rank burst : ArrayLink → Nat),
      (∀ {s l h} (now : U64) s', DisabledV6EthConfigRel c₀ s l h → linkTakes.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', DisabledV6EthConfigRel c₀ s l h → linkTakes.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', DisabledV6EthConfigRel c₀ s l h → linkLayer.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        DisabledV6EthConfigRel c₀ s l h → linkLayer.prepare s now = ok (none, s') →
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
        DisabledV6EthConfigRel c₀ s l h → linkLayer.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → linkLayer.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        DisabledV6EthConfigRel c₀ s l h → linkLayer.prepare s now = ok (some hd, s') →
        linkLayer.unsent s' now f = ok s'' →
        burst s'' < burst s) := by
  refine ⟨fun s => LinkLayerWakeProgress.wakeRank (shadowLink s),
    fun s => LinkLayerWakeProgress.linkBurst (shadowLink s) * 147573952589676412928 +
      LinkLayerWakeProgress.dadRetryRank (shadowLink s), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s _ _ now s' _ hpull
    exact absurd hpull (pull_ne_taken s now s')
  · intro s _ _ now s' hrel hpull
    obtain ⟨cs, body⟩ := hrel
    let deps := LinkLayerNdBridge.topDeps (shadowCfg (effectiveConfig c₀ cs))
    have inv := body.inv
    obtain ⟨hpull_sh, -⟩ := pull_shadow_comm inv now .Nothing s' hpull
    change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem (shadowLink s) now = _ at hpull_sh
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at hpull_sh
    by_cases hfast : ((shadowLink s).owed_up_len = 0#usize) && (now < (shadowLink s).due) &&
        (now < (shadowLink s).arp_due)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfast), ok.injEq, Prod.mk.injEq] at hpull_sh
      obtain ⟨-, heq⟩ := hpull_sh; dsimp only; rw [heq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfast)] at hpull_sh
      obtain ⟨p, s1, _, _, post⟩ := pull_owed_spec deps inv.shadow inv.solicit_inv now
      rw [post.run, ok.injEq, Prod.mk.injEq] at hpull_sh
      obtain ⟨rfl, rfl⟩ := hpull_sh
      exact post.rank_le rfl
  · intro s _ _ now s' hrel hprep
    obtain ⟨cs, body⟩ := hrel
    let deps := LinkLayerNdBridge.topDeps (shadowCfg (effectiveConfig c₀ cs))
    have inv := body.inv
    obtain ⟨hprep_sh, -⟩ := prepare_shadow_comm inv now none s' hprep
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
    have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
    have hsh_s1 : shadowLink s1 = { shadowLink s with now := now1 } := rfl
    have hrk1 : deps.rank (shadowLink s1) ≤ deps.rank (shadowLink s) := by
      rw [hsh_s1]; exact deps.rank_advance_le (shadowLink s) now1 hle
    have hlt_max : now1.val < U64.max := by
      have h1 := inv.now_lt_max; have h2 : min now.val (U64.max - 1) < U64.max := by have := u64_max_nat; omega
      omega
    have hnot_due : ¬ (now1 ≥ s.due) := by
      rw [inv.nd_empty.due_max]
      intro hge; have hge' : (core.num.U64.MAX).val ≤ now1.val := hge; have hlt' : now1.val < U64.max := hlt_max; rw [u64_max_val] at hge'; omega
    have hnot_due1 : ¬ ((shadowLink s1).now ≥ (shadowLink s1).due) := by rw [hsh_s1]; exact hnot_due
    have hpr_sh : LinkEffect.PreparePrune Mem (shadowLink s1) (shadowLink s1).now (shadowLink s1) := by
      rw [hsh_s1]
      by_cases hpos : (shadowLink s).owed_len > 0#usize
      · exact .owed hpos (prune_owed_noop hnot_due inv.shadow.owed_start_lt inv.shadow.owed_len_le inv.nd_empty.owed_no_nd)
      · exact .empty hpos
    have hsettle_sh : LinkEffect.PrepareSettle Mem (shadowLink s) now (shadowLink s1) (shadowLink s1) (shadowLink s1) :=
      { advance := by rw [hsh_s1]; exact advance_spec (shadowLink s) now, timers := .early hnot_due1, prune := hpr_sh }
    have hrun := (LinkEffect.prepare_effect Mem (shadowLink s) now none (shadowLink s')).mp hprep_sh
    by_cases hheld : LinkEffect.deferredAt (shadowLink s1).deferred (shadowLink s1).now = true
    · obtain ⟨-, hs'⟩ := hrun.held_of hsettle_sh hheld
      dsimp only; rw [hs'.eq_of_not_due hnot_due1]; exact hrk1
    have hdef : LinkEffect.deferredAt (shadowLink s1).deferred (shadowLink s1).now = false := by simpa using hheld
    have h0 := hrun.owed_len_of_none hsettle_sh hdef
    have hidle := hrun.idle_of hsettle_sh hdef h0 hnot_due1
    generalize hs'_sh_eq : shadowLink s' = s'_sh at hidle
    cases hidle with
    | quiet => dsimp only; rw [hs'_sh_eq]; exact hrk1
    | request _ hreq =>
      rw [hsh_s1] at hreq; dsimp only; rw [hs'_sh_eq]
      exact Nat.le_trans (deps.rank_request_header_none_le (inv.shadow.tick now1 hle) hreq) (by rw [← hsh_s1]; exact hrk1)
  · intro s l h now s' s'' w hrel hprep hpull hwake hw_ne hhalf
    obtain ⟨cs, body⟩ := hrel
    let deps := LinkLayerNdBridge.topDeps (shadowCfg (effectiveConfig c₀ cs))
    have inv := body.inv
    rw [disabledV6EthConfig_clock_eq_max body.runs inv now] at hhalf ⊢
    obtain ⟨hprep_sh, -⟩ := prepare_shadow_comm inv now none s' hprep
    obtain ⟨o_p, s'_p, es_p, hprep_p, ⟨cs_p, body_p⟩, -⟩ := disabledV6EthConfigRel_prepare now ⟨cs, body⟩
    rw [hprep, ok.injEq, Prod.mk.injEq] at hprep_p
    obtain ⟨-, rfl⟩ := hprep_p
    obtain ⟨hpull_sh, -⟩ := pull_shadow_comm body_p.inv now .Nothing s'' hpull
    have hwake_sh : linkLayer.wake (shadowLink s') = ok w := by rw [← wake_eq_shadow]; exact hwake
    obtain ⟨hlt_w, o'', s3_sh, hprep3_sh, hdisj⟩ :=
      deps.wake_step_progress now (shadowLink s') (shadowLink s'') w inv.shadow inv.solicit_inv
        hprep_sh hpull_sh hwake_sh hw_ne hhalf
    obtain ⟨o3, s3, es3, hprep3, ⟨cs3, body3⟩, -⟩ := disabledV6EthConfigRel_prepare w ⟨cs_p, body_p⟩
    obtain ⟨hprep3_sh', -⟩ := prepare_shadow_comm body_p.inv w o3 s3 hprep3
    rw [hprep3_sh, ok.injEq, Prod.mk.injEq] at hprep3_sh'
    obtain ⟨rfl, hs3_sh_eq⟩ := hprep3_sh'
    refine ⟨hlt_w, o'', s3, hprep3, ?_⟩
    rcases hdisj with hsome | ⟨x, s4_sh, hpull4_sh⟩ | ⟨w'', s4_sh, hw4_sh, hw4_max, hpull4_sh⟩ | hrk
    · exact Or.inl hsome
    · right; left
      obtain ⟨p4, s4, _, hpull4, -⟩ := disabledV6EthConfigRel_pull w ⟨cs3, body3⟩
      obtain ⟨hpull4_sh', -⟩ := pull_shadow_comm body3.inv w p4 s4 hpull4
      rw [← hs3_sh_eq, hpull4_sh, ok.injEq, Prod.mk.injEq] at hpull4_sh'
      obtain ⟨rfl, -⟩ := hpull4_sh'; exact ⟨x, s4, hpull4⟩
    · right; right; left
      obtain ⟨p4, s4, _, hpull4, -⟩ := disabledV6EthConfigRel_pull w ⟨cs3, body3⟩
      obtain ⟨hpull4_sh', -⟩ := pull_shadow_comm body3.inv w p4 s4 hpull4
      rw [← hs3_sh_eq, hpull4_sh, ok.injEq, Prod.mk.injEq] at hpull4_sh'
      obtain ⟨rfl, -⟩ := hpull4_sh'
      exact ⟨w'', s4, by rw [wake_eq_shadow, ← hs3_sh_eq]; exact hw4_sh, hw4_max, hpull4⟩
    · right; right; right; dsimp only; rw [← hs3_sh_eq]; exact hrk
  · intro s l h now hd s' out s'' out' hrel hprep hout hemit
    obtain ⟨cs, body⟩ := hrel
    let deps := LinkLayerNdBridge.topDeps (shadowCfg (effectiveConfig c₀ cs))
    have inv := body.inv
    obtain ⟨hprep_sh, -⟩ := prepare_shadow_comm inv now (some hd) s' hprep
    obtain ⟨o_p, s'_p, _, hprep_p, ⟨cs_p, body_p⟩, -⟩ := disabledV6EthConfigRel_prepare now ⟨cs, body⟩
    rw [hprep, ok.injEq, Prod.mk.injEq] at hprep_p
    obtain ⟨-, rfl⟩ := hprep_p
    obtain ⟨hemit_sh, -⟩ := emit_shadow_comm body_p.inv now out s'' out' hemit
    have hlt := (prepare_some_burst_lt deps now hd inv.shadow inv.solicit_inv hprep_sh).1 out (shadowLink s'') out' hout hemit_sh
    have hb := LinkLayerWakeProgress.dadRetryRank_lt (shadowLink s'')
    rw [show (2 : Nat) ^ 67 = 147573952589676412928 by norm_num] at hb
    dsimp only; omega
  · intro s l h now hd s' f s'' hrel hprep huns
    obtain ⟨cs, body⟩ := hrel
    let deps := LinkLayerNdBridge.topDeps (shadowCfg (effectiveConfig c₀ cs))
    have inv := body.inv
    obtain ⟨hprep_sh, -⟩ := prepare_shadow_comm inv now (some hd) s' hprep
    obtain ⟨o_p, s'_p, _, hprep_p, ⟨cs_p, body_p⟩, -⟩ := disabledV6EthConfigRel_prepare now ⟨cs, body⟩
    rw [hprep, ok.injEq, Prod.mk.injEq] at hprep_p
    obtain ⟨-, rfl⟩ := hprep_p
    obtain ⟨huns_sh, -⟩ := unsent_shadow_comm body_p.inv now f s'' huns
    have hb := LinkLayerWakeProgress.dadRetryRank_lt (shadowLink s'')
    rw [show (2 : Nat) ^ 67 = 147573952589676412928 by norm_num] at hb
    dsimp only
    rcases (prepare_some_burst_lt deps now hd inv.shadow inv.solicit_inv hprep_sh).2.1 f (shadowLink s'') huns_sh with hlt | ⟨hle, hrr, -⟩ <;> omega

/-- `disabledV6EthConfigRel_meets_rfc`, but for what it says of an arrival. -/
theorem disabledV6EthConfigRel_meets_rfc_but_arrive (c₀ : _root_.Link.Calls.Config) :
    Machines.Calls.MeetsRfc linkTakes linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (max 60 (14 + c₀.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (DisabledV6EthConfigRel c₀)
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c₀.station.deviceMtu))
      (arrivalEvidence := some fun _ => False) where
  kept := fun ⟨_, body⟩ => body.kept
  arrive := fun _ _ _ none_ => none_.elim
  call := fun now q _ hrel => by
    obtain ⟨x, s', es, run, rel, at_time, on_time, -⟩ := disabledV6EthConfigRel_call now q hrel
    exact ⟨x, s', es, run, rel, at_time, on_time⟩
  pull := fun now hrel => by
    obtain ⟨p, s', es, pulled, rel, at_time, on_time, refused, -⟩ := disabledV6EthConfigRel_pull now hrel
    exact ⟨p, s', es, pulled, rel, at_time, on_time, fun x up why back => by
      obtain ⟨s'', es', run, rel', at', on', -⟩ := refused x up why back
      exact ⟨s'', es', run, rel', at', on'⟩⟩
  header := fun rq hrel => by
    obtain ⟨o, prepared, run, rel, again, answered, later, never⟩ := disabledV6EthConfigRel_header rq hrel
    refine ⟨o, prepared, run, rel, again, fun hd given => ?_, later, fun f given now => ?_⟩
    · obtain ⟨len, least, wrap, refusal⟩ := answered hd given
      refine ⟨len, least, fun now out fits sized => ?_, fun f selected => ?_⟩
      · obtain ⟨s', out', es, wrapped, same, kept, padded, rel, at_time, on_time, -⟩ := wrap now out fits sized
        exact ⟨s', out', es, wrapped, same, kept, padded, rel, at_time, on_time⟩
      · obtain ⟨g, refused, each⟩ := refusal f selected
        refine ⟨g, refused, fun now => ?_⟩
        obtain ⟨es, rel, at_time, on_time, -⟩ := each now
        exact ⟨es, rel, at_time, on_time⟩
    · obtain ⟨es, rel, at_time, on_time, -⟩ := never f given now
      exact ⟨es, rel, at_time, on_time⟩
  want := fun now rq hrel => by
    obtain ⟨s', es, run, rel, at_time, on_time, -⟩ := disabledV6EthConfigRel_want now rq hrel
    exact ⟨s', es, run, rel, at_time, on_time⟩
  prepare := fun now hrel => by
    obtain ⟨o, s', es, run, rel, at_time, answered, quiet, -⟩ := disabledV6EthConfigRel_prepare now hrel
    refine ⟨o, s', es, run, rel, at_time, fun hd given => ?_, quiet⟩
    obtain ⟨len, sized, on_time, emit, unsent, deferred⟩ := answered hd given
    refine ⟨len, sized, on_time, fun out outLen => ?_, fun f => ?_, ?_⟩
    · obtain ⟨s'', out', es', emitted, length, rel, at_time, on_time, -⟩ := emit out outLen
      exact ⟨s'', out', es', emitted, length, rel, at_time, on_time⟩
    · obtain ⟨s'', es', dropped, rel, at_time, on_time, -⟩ := unsent f
      exact ⟨s'', es', dropped, rel, at_time, on_time⟩
    · obtain ⟨s'', es', marked, after, at_time, on_time, -⟩ := deferred
      exact ⟨s'', es', marked, after, at_time, on_time⟩
  unblocked := fun hrel => disabledV6EthConfigRel_unblocked_spec hrel
  wake := fun hrel => by
    obtain ⟨w, hw, _⟩ := disabledV6EthConfigRel_wake_spec hrel
    obtain ⟨_, body⟩ := hrel
    exact ⟨w, hw, fun _ t hnr => absurd ((disabledV6EthConfig_finishes body.inv t).recoverable body.runs) hnr⟩
  progress := disabledV6EthConfigRel_progress c₀

/-- Ethernet without IPv6 meets the rules, whatever its receive limit. -/
theorem disabledV6EthConfigRel_meets_rfc (c₀ : _root_.Link.Calls.Config) (limit : Usize) :
    Machines.Calls.MeetsRfc linkTakes linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (max 60 (14 + c₀.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (AtLimit limit (DisabledV6EthConfigRel c₀))
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c₀.station.deviceMtu))
      (arrivalEvidence := some fun frame => frame.bytes.length ≤ limit.val) := by
  refine meets_at_limit (disabledV6EthConfigRel_meets_rfc_but_arrive c₀) (fun now b rel fits => ?_) limit
  obtain ⟨a, s', ran, hands, ⟨es, after, at_time, on_time, held, refusal, -⟩ | ⟨done, owes, -, left, es, after, at_time, on_time, -⟩⟩ :=
    disabledV6EthConfigRel_arrive now b rel fits
  · refine ⟨a, s', ran, hands, .inl ⟨es, after, at_time, on_time, held, fun x up why back => ?_⟩⟩
    obtain ⟨s'', es', refused, after', at', on', -⟩ := refusal x up why back
    exact ⟨s'', es', refused, after', at', on'⟩
  · exact ⟨a, s', ran, hands, .inr ⟨done, owes, left, es, after, at_time, on_time⟩⟩

/-- Bundle-aligned `MeetsRfc` matching `ParametricJoinedBundle.m₁` for the
second Ethernet media bundle (`deviceMtu.val < 1280`). -/
theorem disabledV6EthConfigRel_meets_rfc_for_bundle {c₀ : _root_.Link.Calls.Config}
    (deviceMtu : Std.U32) (hmtu : c₀.station.deviceMtu = deviceMtu.val) :
    Machines.Calls.MeetsRfc linkTakes linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) (fun _ _ => True) (Unlimited (DisabledV6EthConfigRel c₀))
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) := by
  have hb : _root_.Link.Calls.linkMaxFrameFor deviceMtu = max 60 (14 + c₀.station.deviceMtu) := by
    simp [_root_.Link.Calls.linkMaxFrameFor, hmtu]
  have hsd : _root_.Link.Calls.linkSizedDownFor deviceMtu =
      (fun _ n => n ≤ max 60 (14 + c₀.station.deviceMtu)) := by
    funext _ n; simp [_root_.Link.Calls.linkSizedDownFor, hb]
  rw [hb, hsd]
  exact meets_unlimited (disabledV6EthConfigRel_meets_rfc c₀)

/-- Constructor start + `MeetsRfc` theorem for `DisabledV6EthConfigRel` under
the explicit IPv6-disabled Ethernet medium scope (`medium = .Ethernet ∧ deviceMtu.val < 1280`). -/
theorem disabledV6EthConfigRel_start_of_new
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
    (s₀ : ArrayLink)
    (hEth : medium = .Ethernet)
    (hLt : deviceMtu.val < 1280)
    (start : fictionet_layer_link.Link.new Mem config arenas medium address sources deviceMtu = ok (some s₀)) :
    let c₀ := _root_.Link.Calls.linkLayerConfig address sources.nd false
      fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
      config.unreachable_ms config.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces
        Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
      deviceMtu
    c₀.station.deviceMtu = deviceMtu.val ∧
    Unlimited (DisabledV6EthConfigRel c₀) s₀ [] [] ∧
    Machines.Calls.MeetsRfc linkTakes linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) (fun _ _ => True) (Unlimited (DisabledV6EthConfigRel c₀))
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) := by
  subst hEth
  have hrouters_eq : max 2
      (_root_.Link.Calls.linkRouterPlaces
        Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6) = 2 := by
    change max 2 (max 2 arenas.routers6.to_slice.val.length) = 2
    simp [Array.val_to_slice, arenas.routers6.property]
  have hrel0 := LinkLayerDisabledV6Eth.new_ok_disabled_v6_eth_rel config arenas address sources _
    hrouters_eq deviceMtu s₀ start hLt
  have hmtu_eq : (_root_.Link.Calls.linkLayerConfig address sources.nd false
      nd.sample_from KEEP_MS config.unreachable_ms config.upward_notices nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces
        Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
      deviceMtu).station.deviceMtu = deviceMtu.val := rfl
  exact ⟨hmtu_eq, ⟨by simpa using DisabledV6EthConfigRel.of_disabledV6EthRel hrel0,
      LinkLayerTop.new_receive_limit start⟩,
    disabledV6EthConfigRel_meets_rfc_for_bundle deviceMtu hmtu_eq⟩

end LinkLayerForm
