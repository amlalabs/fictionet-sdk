import LinkLayer.Top.Form.Ethernet.Calls
import LinkLayer.Top.AtLimit
import LinkLayer.Top.Form.Ethernet.Header
import LinkLayer.Top.Form.Ethernet.Prepare
import TcpProtoSpec.Decide
import LinkLayer.Top.ReceiveLimit

/-! # Ethernet with IPv6 meets the link's form

`linkConfigRel_meets_rfc`: `MeetsRfc` for `LinkConfigRel c₀` over `linkConfigRfc c₀`.
`linkConfigRel_start_of_new`: `Link.new` starts in the relation. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

open LinkReceiveLimit (AtLimit Unlimited meets_at_limit meets_unlimited)

set_option autoImplicit false

namespace LinkLayerForm

/-- `MeetsRfc.wake` for `LinkConfigRel c₀`. -/
theorem linkConfigRel_wake_spec {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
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
    ∃ (rank burst : ArrayLink → Nat),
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
    let s1 : ArrayLink := { s with now := now1 }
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

/-- `linkConfigRel_meets_rfc`, but for what it says of an arrival. -/
theorem linkConfigRel_meets_rfc_but_arrive (c₀ : _root_.Link.Calls.Config) :
    Machines.Calls.MeetsRfc linkTakes linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (max 60 (14 + c₀.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (LinkConfigRel c₀)
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c₀.station.deviceMtu))
      (arrivalEvidence := some fun _ => False) := by
  rw [← linkReading_eq_core]
  exact
    { kept := fun ⟨_, body⟩ => body.kept
      arrive := fun _ _ _ none_ => none_.elim
      call := fun now q hadm hrel => by
        obtain ⟨x, s', es, run, rel, at_time, on_time, -⟩ := linkConfigRel_call_spec now q hadm hrel
        exact ⟨x, s', es, run, rel, at_time, on_time⟩
      pull := fun now hrel => by
        obtain ⟨p, s', es, pulled, rel, at_time, on_time, refused, -⟩ := linkConfigRel_pull_spec now hrel
        exact ⟨p, s', es, pulled, rel, at_time, on_time, fun x up why back => by
          obtain ⟨s'', es', run, rel', at', on', -⟩ := refused x up why back
          exact ⟨s'', es', run, rel', at', on'⟩⟩
      header := fun rq hrel => by
        obtain ⟨o, prepared, run, rel, again, answered, later, never⟩ := linkConfigRel_header_spec LinkLayerNdBridge.topDeps rq hrel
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
        obtain ⟨s', es, run, rel, at_time, on_time, -⟩ := linkConfigRel_want_spec now rq hrel
        exact ⟨s', es, run, rel, at_time, on_time⟩
      prepare := fun now hrel => by
        obtain ⟨o, s', es, run, rel, at_time, answered, quiet, -⟩ := linkConfigRel_prepare_spec LinkLayerNdBridge.topDeps now hrel
        refine ⟨o, s', es, run, rel, at_time, fun hd given => ?_, quiet⟩
        obtain ⟨len, sized, on_time, emit, unsent, deferred⟩ := answered hd given
        refine ⟨len, sized, on_time, fun out outLen => ?_, fun f => ?_, ?_⟩
        · obtain ⟨s'', out', es', emitted, length, rel, at_time, on_time, -⟩ := emit out outLen
          exact ⟨s'', out', es', emitted, length, rel, at_time, on_time⟩
        · obtain ⟨s'', es', dropped, rel, at_time, on_time, -⟩ := unsent f
          exact ⟨s'', es', dropped, rel, at_time, on_time⟩
        · obtain ⟨s'', es', marked, after, at_time, on_time, -⟩ := deferred
          exact ⟨s'', es', marked, after, at_time, on_time⟩
      unblocked := fun hrel => linkConfigRel_unblocked_spec hrel
      wake := fun hrel => linkConfigRel_wake_spec hrel
      progress := linkConfigRel_progress_spec c₀ }

/-- Ethernet with IPv6 meets the rules, whatever its receive limit. -/
theorem linkConfigRel_meets_rfc (c₀ : _root_.Link.Calls.Config) (limit : Usize) :
    Machines.Calls.MeetsRfc linkTakes linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (max 60 (14 + c₀.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (AtLimit limit (LinkConfigRel c₀))
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c₀.station.deviceMtu))
      (arrivalEvidence := some fun frame => frame.bytes.length ≤ limit.val) := by
  have others := linkConfigRel_meets_rfc_but_arrive c₀
  rw [← linkReading_eq_core] at others ⊢
  refine meets_at_limit others (fun now b rel fits => ?_) limit
  obtain ⟨a, s', ran, hands, ⟨es, after, at_time, on_time, held, refusal, -⟩ | ⟨done, owes, -, left, es, after, at_time, on_time, -⟩⟩ :=
    linkConfigRel_arrive_spec now b rel fits
  · refine ⟨a, s', ran, hands, .inl ⟨es, fun _ => after, at_time, on_time, held, fun x up why back => ?_⟩⟩
    obtain ⟨s'', es', refused, after', at', on', -⟩ := refusal x up why back
    exact ⟨s'', es', refused, after', at', on'⟩
  · exact ⟨a, s', ran, hands, .inr ⟨done, owes, left, es, after, at_time, on_time⟩⟩

/-- Bundle-typed `MeetsRfc` adapter matching `ParametricJoinedBundle.m₁`
(`linkApi`, `linkMaxFrameFor deviceMtu`, `linkSizedDownFor deviceMtu`). -/
theorem linkConfigRel_meets_rfc_for_bundle {c₀ : _root_.Link.Calls.Config}
    (deviceMtu : U32) (hmtu : c₀.station.deviceMtu = deviceMtu.val) :
    Machines.Calls.MeetsRfc linkTakes linkApi (linkConfigRfc c₀)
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
    (h1280 : 1280 ≤ deviceMtu.val)
    (start : fictionet_layer_link.Link.new Mem config arenas medium address sources deviceMtu = ok (some s₀)) :
    let c₀ := _root_.Link.Calls.linkLayerConfig address sources.nd false
      fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
      config.unreachable_ms config.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces
        Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
      deviceMtu
    c₀.station.deviceMtu = deviceMtu.val ∧
    Unlimited (LinkConfigRel c₀) s₀ [] [] ∧
    Machines.Calls.MeetsRfc linkTakes linkApi (linkConfigRfc c₀)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) (fun _ _ => True) (Unlimited (LinkConfigRel c₀))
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
  exact ⟨hmtu_eq, ⟨by simpa using LinkConfigRel.of_topRel htop₀,
      LinkLayerTop.new_receive_limit start⟩,
    linkConfigRel_meets_rfc_for_bundle deviceMtu hmtu_eq⟩

/-- `Link.resolving_v6` preserves `LinkConfigRel c₀` and appends the optional resolution token. -/
theorem linkConfigRel_resolving_v6 {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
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

/-- Every `LinkConfigRel c₀` state is Ethernet (`s.medium = .Ethernet`) and `LinkCoherent`. -/
theorem linkConfigRel_linkCoherent {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (hrel : LinkConfigRel c₀ s l h) :
    s.medium = .Ethernet ∧ LinkLayerArp.LinkCoherent s := by
  obtain ⟨_, body⟩ := hrel
  exact ⟨body.inv.medium, LinkLayerArp.LinkCoherent.of_stateInv body.inv⟩

end LinkLayerForm
