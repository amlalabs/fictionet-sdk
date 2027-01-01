import LinkLayer.Lemmas.ResCap.Prepare
import LinkLayer.Effect.Address4
import LinkLayer.Effect.Header
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.ResCap.Preserve
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.PruneOwed
import LinkLayer.Step.Arp.Free
import LinkLayer.Step.Arp.Resolve4
import LinkLayer.Top.Deps.CallRun
import LinkLayer.Top.Deps.CallFinish
import LinkLayer.Top.Deps.Clock
import LinkLayer.Top.Deps.NdReady
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.Takes
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Effect.Constants

/-! # Top-level RFC refinement proof for a host's link

This file: `link_pull_spec`, `link_arrive_spec`, `link_call_spec`, `link_want_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `MeetsRfc.pull` for `lm.State`. -/
theorem link_pull_spec {c : _root_.Link.Calls.Config} (deps : TopDeps (lm := lm) c)
    {s : lm.State} {l h} (now : U64) (hrel : TopRel c s l h) :
    ∃ p s' es, lm.takes.pull s now = ok (p, s') ∧
      TopRel c s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
      ∀ x, p = .Up x → ∀ why, True → ∃ s'' es', lm.takes.refused s' now why = ok s'' ∧
        TopRel c s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
          ((_root_.Link.Calls.rfc c).clock (l ++ es) now) := by
  obtain ⟨q, hrun, hkept, inv, hsol, ⟨hcap, hfresh⟩, hquiet, hlate, hqn⟩ := hrel
  by_cases hfast : (s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)
  · refine ⟨.Nothing, s, [], ?_, ⟨q, by simpa using hrun, by simpa [Machines.Calls.pulled] using hkept, inv, hsol, ⟨hcap, hfresh⟩, hquiet, hlate, hqn⟩,
      by simp [Machines.Rfc.At], fun hrec => by simpa using hrec, fun _ hc => by cases hc⟩
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull lm.mem s now = _
    exact LinkEffect.pull_quiet lm.mem hfast
  · obtain ⟨p, s', es, q', pull_owed_post⟩ :=
      pull_owed_spec deps inv hsol now
    have hpo := pull_owed_post.run
    have hp_cases := pull_owed_post.cases
    have hrun_es := pull_owed_post.runs
    have hb := pull_owed_post.below_nil
    have ha := pull_owed_post.above_nil
    have hu := pull_owed_post.up_out
    have hd := pull_owed_post.down_nil
    have htime := pull_owed_post.time_ok
    have inv' := pull_owed_post.inv
    have hsol' := pull_owed_post.solicit_at
    have hs'_now := pull_owed_post.now_eq
    have hclean := pull_owed_post.clean
    have hpull : lm.takes.pull s now = ok (p, s') := by
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull lm.mem s now = _
      rw [LinkEffect.pull_busy lm.mem hfast]
      exact hpo
    have hclk_q' : q'.arp.clock = max s.now.val (min now.val (U64.max - 1)) := by
      rw [inv'.clock_eq, hs'_now]
    obtain ⟨es_all, qf, finish_topRel_post⟩ :=
      finish_topRel (quiet := hquiet) (late := hlate) (qnext := hqn) hrun hkept inv hrun_es
        (xs := Machines.Calls.pulled p)
        (by rcases hp_cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.pulled, Machines.Calls.tookBelow] using hb)
        (by rcases hp_cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.pulled, Machines.Calls.tookAbove] using ha)
        (by rcases hp_cases with rfl | ⟨x, rfl⟩
            · rw [hu]; exact .nil
            · rw [hu]; exact .cons rfl .nil)
        (by rcases hp_cases with rfl | ⟨x, rfl⟩ <;> (rw [hd]; exact .nil))
        htime inv' hsol' (LinkLayerWakeProgress.pull_preserves_resolution_capacity inv hcap hpull)
        hclk_q' hclean pull_owed_post.puts
    have hrun_all := finish_topRel_post.runs
    have hrel' := finish_topRel_post.rel
    have hat := finish_topRel_post.at_time
    have hon := finish_topRel_post.on_time
    have invf := finish_topRel_post.inv
    have hsolf := finish_topRel_post.solicit_at
    have hfreshf := finish_topRel_post.table_fresh
    refine ⟨p, s', es_all, hpull, hrel', hat, hon, ?_⟩
    intro x hp_up why _
    subst hp_up
    obtain ⟨q_r, hrun_r, hkept_r, inv_r, hsol_r, ⟨hcap_r, hfresh_r⟩, hquiet_r, hlate_r, hqn_r⟩ := hrel'
    obtain ⟨href, hst_t, hbt, hat', hut, hdt, htt, -⟩ := refused_spec inv_r now why
    have hrun_t : Machines.Rfc.Runs (fun x => x = q_r) (_root_.Link.Calls.Step c) [.station .taken] q_r :=
      runs_single hst_t
    have hkept'' : Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading
        (l ++ es_all ++ [.station .taken]) (h ++ [.up (.record x), .above (.refusal why)]) := by
      have hxs : h ++ [.up (.record x), .above (.refusal why)] =
          (h ++ Machines.Calls.pulled (.Up x)) ++ [.above (.refusal why)] := by
        simp [Machines.Calls.pulled, List.append_assoc]
      rw [hxs]
      exact kept_extend hrun_r hrun_t hkept_r (by simp [Machines.Calls.tookBelow, hbt])
        (by simp [Machines.Calls.tookAbove, hat', linkReading])
        (by simp [Machines.Calls.ups, hut]) (by simp [Machines.Calls.downs, hdt])
    have hon' : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) [.station .taken]
        ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) := by
      rw [clock_eq_max hrun_r inv_r now]
      exact onTime_of_cleanAt hrun_r hrun_t inv_r inv_r hquiet_r (le_max_left _ _)
        (by rw [inv_r.clock_eq]; exact le_max_left _ _) id
    exact ⟨s', [.station .taken], href,
      ⟨q_r, runs_append hrun_r hrun_t, hkept'', inv_r, hsol_r, ⟨hcap_r, hfresh_r⟩, hquiet_r, hlate_r, hqn_r⟩,
      at_of_time_eq (by simp [htt]), hon'⟩

/-- `MeetsRfc.arrive` for `lm.State`. -/
theorem link_arrive_spec {c : _root_.Link.Calls.Config} (deps : TopDeps (lm := lm) c)
    {s : lm.State} {l h} (now : U64) (below : fictionet_interface_frames.Wire (Slice U8))
    (hrel : TopRel c s l h) (fits : below.bytes.length ≤ s.receive_limit.val) :
    ∃ a s', lm.takes.arrive s now below = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => True) below a ∧
      ((∃ es, TopRel c s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
        (a = .Held → Machines.Calls.HeldThen lm.takes (_root_.Link.Calls.rfc c)
          (fun _ _ => True) (TopRel c) s' (l ++ es) (h ++ [.below below]) now) ∧
        ∀ x, a = .Up x → ∀ why, True → ∃ s'' es', lm.takes.refused s' now why = ok s'' ∧
          TopRel c s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∨
       (a = .Done ∧ (Machines.Calls.OwesPrepare lm.takes s now ∨ Machines.Calls.HeldBack lm.takes s now) ∧
        (_root_.Link.Calls.rfc c).controlOnly l (linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        ∃ es, TopRel c s' (l ++ es) (h ++ [.offered below]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
            ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now))) := by
  obtain ⟨q, hrun, hkept, inv, hsol, ⟨hcap, hfresh⟩, hquiet, hlate, hqn⟩ := hrel
  obtain ⟨a, s', es, q', arrive_dispatch_post⟩ :=
    deps.arrive_dispatch_spec inv now below fits
  have harr := arrive_dispatch_post.run
  have ha_cases := arrive_dispatch_post.cases
  have hrun_es := arrive_dispatch_post.runs
  have ha := arrive_dispatch_post.above_nil
  have hd := arrive_dispatch_post.down_nil
  have htime := arrive_dispatch_post.time_ok
  have inv' := arrive_dispatch_post.inv
  have hnow_eq := arrive_dispatch_post.now_eq
  have hclean := arrive_dispatch_post.clean
  have hbranch := arrive_dispatch_post.below_eq
  have hsol' : SolicitAtInv s' := arrive_preserves_solicitAtInv harr inv.medium hsol
  have hcap' : ResolutionCapacity s' := LinkLayerResCap.arrive_preserves_resolution_capacity inv hcap harr
  have hhands : Machines.Calls.Hands (fun _ _ => True) below a := by cases a <;> trivial
  have hclk_q' : q'.arp.clock = max s.now.val (min now.val (U64.max - 1)) := by
    rw [inv'.clock_eq, hnow_eq]
  refine ⟨a, s', harr, hhands, ?_⟩
  rcases hbranch with ⟨hb, hu⟩ | ⟨rfl, howes, -, -, hctrl, hb, hu⟩
  · left
    obtain ⟨es_all, qf, finish_topRel_post⟩ :=
      finish_topRel (quiet := hquiet) (late := hlate) (qnext := hqn) hrun hkept inv hrun_es
        (xs := .below below :: Machines.Calls.answer a)
        (by rcases ha_cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.answer, Machines.Calls.tookBelow, linkReading] using hb)
        (by rcases ha_cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.answer, Machines.Calls.tookAbove] using ha)
        (by rcases ha_cases with rfl | ⟨x, rfl⟩
            · rw [hu]; exact .nil
            · rw [hu]; exact .cons rfl .nil)
        (by rcases ha_cases with rfl | ⟨x, rfl⟩ <;> (rw [hd]; exact .nil))
        htime inv' hsol' hcap' hclk_q' hclean arrive_dispatch_post.puts
    have hrel' := finish_topRel_post.rel
    have hat := finish_topRel_post.at_time
    have hon := finish_topRel_post.on_time
    refine ⟨es_all, hrel', hat, hon, ?_, ?_⟩
    · intro hheld; rcases ha_cases with h | ⟨_, h⟩ <;> rw [h] at hheld <;> cases hheld
    · intro x ha_up why _
      subst ha_up
      obtain ⟨q_r, hrun_r, hkept_r, inv_r, hsol_r, ⟨hcap_r, hfresh_r⟩, hquiet_r, hlate_r, hqn_r⟩ := hrel'
      obtain ⟨href, hst_t, hbt, hat', hut, hdt, htt, -⟩ := refused_spec inv_r now why
      have hrun_t : Machines.Rfc.Runs (fun x => x = q_r) (_root_.Link.Calls.Step c) [.station .taken] q_r :=
        runs_single hst_t
      have hkept'' : Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading
          (l ++ es_all ++ [.station .taken])
          (h ++ .below below :: Machines.Calls.answer (.Up x) ++ [.above (.refusal why)]) := by
        have hxs : h ++ .below below :: Machines.Calls.answer (.Up x) ++ [.above (.refusal why)] =
            (h ++ .below below :: Machines.Calls.answer (.Up x)) ++ [.above (.refusal why)] := by
          simp [List.append_assoc]
        rw [hxs]
        exact kept_extend hrun_r hrun_t hkept_r (by simp [Machines.Calls.tookBelow, hbt])
          (by simp [Machines.Calls.tookAbove, hat', linkReading])
          (by simp [Machines.Calls.ups, hut]) (by simp [Machines.Calls.downs, hdt])
      have hon' : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) [.station .taken]
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) := by
        rw [clock_eq_max hrun_r inv_r now]
        exact onTime_of_cleanAt hrun_r hrun_t inv_r inv_r hquiet_r (le_max_left _ _)
          (by rw [inv_r.clock_eq]; exact le_max_left _ _) id
      exact ⟨s', [.station .taken], href,
        ⟨q_r, runs_append hrun_r hrun_t, hkept'', inv_r, hsol_r, ⟨hcap_r, hfresh_r⟩, hquiet_r, hlate_r, hqn_r⟩,
        at_of_time_eq (by simp [htt]), hon'⟩
  · right
    obtain ⟨es_all, qf, finish_topRel_post⟩ :=
      finish_topRel (quiet := hquiet) (late := hlate) (qnext := hqn) hrun hkept inv hrun_es
        (xs := [.offered below])
        (by simpa [Machines.Calls.tookBelow] using hb)
        (by simpa [Machines.Calls.tookAbove] using ha)
        (by rw [hu]; exact .nil)
        (by rw [hd]; exact .nil)
        htime inv' hsol' hcap' hclk_q' hclean arrive_dispatch_post.puts
    have hrel' := finish_topRel_post.rel
    have hat := finish_topRel_post.at_time
    have hon := finish_topRel_post.on_time
    exact ⟨rfl, howes, hctrl, es_all, hrel', hat, hon⟩

/-- `MeetsRfc.call` for `lm.State` (all 5 `LinkCall` constructors). -/
theorem link_call_spec {c : _root_.Link.Calls.Config} (deps : TopDeps (lm := lm) c)
    {s : lm.State} {l h} (now : U64) (call : fictionet_interface_packets.LinkCall)
    (hrel : TopRel c s l h) :
    ∃ x s' es, linkApi.call s now call = ok (x, s') ∧
      TopRel c s' (l ++ es) (h ++ [.above (.call call), .up (.answer x)]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, rel⟩ := hrel
  have clock := advance_now_val s now
  obtain ⟨q1, _, start⟩ := call_start rel.inv ((le_max_left _ _).trans clock.ge)
  obtain ⟨x, s', _, _, did⟩ := call_run deps rfl start.inv rel.solicit_at call
  obtain ⟨es, _, post⟩ := finish_call (xs := [.above (.call call), .up (.answer x)]) rel start clock did.runs
    did.below_nil did.above_eq (did.up_eq ▸ .cons rfl .nil) (did.down_nil ▸ .nil) did.time_ok did.inv did.solicit_at
    (LinkLayerWakeProgress.call_preserves_resolution_capacity rel.inv rel.cap_fresh.1 did.run) did.clean
  exact ⟨x, s', es, did.run, post.rel, post.at_time, post.on_time⟩

/-- `MeetsRfc.want` for `lm.State`. -/
theorem link_want_spec {c : _root_.Link.Calls.Config} (deps : TopDeps (lm := lm) c)
    {s : lm.State} {l h} (now : U64) (rq : fictionet_interface_packets.Frame U32)
    (hrel : TopRel c s l h) :
    ∃ s' es, lm.layer.want s now rq = ok s' ∧
      TopRel c s' (l ++ es) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, rel⟩ := hrel
  have clock := advance_now_val s now
  obtain ⟨q1, _, start⟩ := call_start rel.inv ((le_max_left _ _).trans clock.ge)
  have solicit := solicitAtInv_tick rel.solicit_at (if callNow now > s.now then callNow now else s.now)
  have capacity := rel.cap_fresh.1.frame (after := { s with now := if callNow now > s.now then callNow now else s.now })
    rfl rfl (le_refl _)
  cases hop : rq.next_hop with
  | V4 a =>
    obtain ⟨s', es_r4, q_r4, did⟩ := resolve4_spec start.inv (core.num.U32.from_be_bytes a)
    have hclean : CleanAt c { s with now := if callNow now > s.now then callNow now else s.now } q1
        (if callNow now > s.now then callNow now else s.now).val →
        CleanAt c s' q_r4 (if callNow now > s.now then callNow now else s.now).val := fun hcl => by
      have hnd := did.nd_stable hcl.1 hcl.settled.2.1
      exact cleanAt_of_not_overdue did.inv (by rw [did.frame]) (by rw [hnd]; exact hcl.1) (by rw [hnd]; exact hcl.2.1)
    obtain ⟨es, _, post⟩ := finish_call (xs := []) rel start clock did.runs
      (List.flatMap_eq_nil_iff.mpr fun e he => (did.silent e he).below_nil)
      (List.flatMap_eq_nil_iff.mpr fun e he => (did.silent e he).above_nil)
      (by rw [List.flatMap_eq_nil_iff.mpr fun e he => (did.silent e he).up_nil]; exact .nil)
      (by rw [List.flatMap_eq_nil_iff.mpr fun e he => (did.silent e he).down_nil]; exact .nil)
      (fun e he => (did.silent e he).time_eq) did.inv
      (by rw [did.frame]; exact solicit) (LinkLayerResCap.resolve4_preserves_resolution_capacity capacity start.inv.notice_places.room did.run)
      hclean
    exact ⟨s', es, want_v4 rel.inv.medium rfl hop did.run, by simpa using post.rel, post.at_time, post.on_time⟩
  | V6 a =>
    obtain ⟨s', _, _, did⟩ := deps.resolve6_spec start.inv (core.num.U128.from_be_bytes a)
    obtain ⟨es, _, post⟩ := finish_call (xs := []) rel start clock did.runs did.below_nil did.above_nil
      (did.up_nil ▸ .nil) (did.down_nil ▸ .nil) did.time_ok did.inv ((resolve6_now_solicit did.run).2 solicit)
      (LinkLayerResCap.resolve6_preserves_resolution_capacity start.inv capacity did.run) did.clean
    exact ⟨s', es, want_v6 rel.inv.medium rfl hop did.run, by simpa using post.rel, post.at_time, post.on_time⟩

theorem later_v4_guards {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 4#usize)
    (hop : rq.next_hop = .V4 a) (later : LinkEffect.headerAnswer lm.mem s rq = ok .Later) :
    Link.arp_group4 lm.mem s (core.num.U32.from_be_bytes a) = ok false ∧
      Link.failed4 lm.mem s s.now (core.num.U32.from_be_bytes a) = ok false := by
  change LinkEffect.headerAnswer lm.mem s rq = ok .Later at later
  have hused_le : s.neighbours_used.val ≤ s.neighbours.to_slice.length := by
    rw [nb_slice_length]
    exact inv.nb_used_bound.1
  have hhint_ok : s.neighbour_hint.until ≠ 0#u64 →
      ∃ n, s.neighbours.to_slice.val[s.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s.neighbour_hint.address ∧ n.link = s.neighbour_hint.link ∧
        n.until = s.neighbour_hint.until := by
    intro hnz
    obtain ⟨_, n, hget, hres, hna, hnl, hnu⟩ := inv.nb_hint_valid hnz
    exact ⟨n, by rw [nb_slice_val]; exact hget, hres, hna, hnl, hnu⟩
  obtain ⟨dest, read, _⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.destination_v4_spec lm.mem s s.neighbours.to_slice (by simp [link_places])
      s.ipv4_broadcasts.to_slice rfl hused_le hhint_ok a)
  obtain ⟨failure, failureRead, _⟩ := resolution_failed4_read s a
  obtain ⟨noDestination, notFailed⟩ : Link.destination lm.mem s (.V4 a) = ok none ∧
      Link.resolution_failed lm.mem s (.V4 a) = ok false := by
    cases (LinkEffect.header_effect lm.mem s rq _).mp later with
    | v4 _ _ hop' send =>
      rw [hop] at hop'
      cases hop'
      cases send with
      | waiting dest failed _ => exact ⟨dest, failed⟩
    | v6 _ _ _ hop' _ => rw [hop] at hop'; cases hop'
  rw [noDestination] at read
  cases Result.ok_injective read
  rw [notFailed] at failureRead
  cases Result.ok_injective failureRead
  obtain ⟨-, -, group, -⟩ := destination_v4_none_group_spec s a inv.nb_nodup inv.nb_used_bound inv.nb_hint_valid noDestination
  have failedRead := notFailed
  unfold Link.resolution_failed at failedRead
  exact ⟨group, by simpa only [lift, Std.bind_ok] using failedRead⟩

end LinkLayerTop
