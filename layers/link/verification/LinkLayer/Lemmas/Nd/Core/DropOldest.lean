import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Nd.NudStep

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `pendingFor`, `pendingFor_nd`, `drop_oldest_unresolved_loop_spec`, `drop_oldest_unresolved_pure`, `replace_pending_reply_spec`, `drop_oldest_unresolved_step`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-- What `confirm6_spec_with_capacity` gives about `s'`, `es`, `q'`. -/
structure Confirm6SpecWithCapacityPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (confirm : fictionet_interface_packets.Confirm) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.confirm6 Mem s s.now confirm = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
      (.confirm s.now.val (readConfirm confirm) :: es) q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  solicit : RsFieldsUnchangedOrCleared s s'
  inv : StateInv c s' q'
  capacity : (ResolutionCapacity s → ResolutionCapacity s')

/-- Upper-layer reachability confirmation (`discovery.Link.confirm6`) refines `Step.confirm`
followed by silent internal steps, preserving `StateInv` and all 5 RS fields. -/
theorem confirm6_spec_with_capacity {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (confirm : fictionet_interface_packets.Confirm) :
    ∃ s' es q', Confirm6SpecWithCapacityPost c s q confirm s' es q' := by
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  obtain ⟨before, hbefore, hbef_eq⟩ := entry_eq_cache inv confirm.neighbor
  obtain ⟨before_f, hbefore_f, hbef_find⟩ := entry_spec s.nd confirm.neighbor
  rw [hbefore, ok.injEq] at hbefore_f; subst hbefore_f
  obtain ⟨after1, hnud, hafter1⟩ := nud_step_upperConfirm_spec before
  have hrfc := LinkStationSend.ok_of_spec (LinkNdHostRfc.nud_step_rfc before nd.Event.UpperConfirm)
  obtain ⟨r_rfc, hr_eq, hr_prop⟩ := hrfc
  rw [hnud, ok.injEq] at hr_eq; subst hr_eq
  have hread_en : (after1.map readEntry, readActions nd.NO_ACTIONS) =
      _root_.Link.Nd.Host.nudStep (q.nd.cache (ip6Of confirm.neighbor)) .upperConfirm := by
    have h1 : ∀ o : Option nd.Entry, o.map readEntry =
        o.map (fun en =>
          { reach := match en.reach with
              | nd.Reach.Incomplete => _root_.Link.Nd.Host.Reach.incomplete
              | nd.Reach.Reachable => _root_.Link.Nd.Host.Reach.reachable
              | nd.Reach.Stale => _root_.Link.Nd.Host.Reach.stale
              | nd.Reach.Delay => _root_.Link.Nd.Host.Reach.delay
              | nd.Reach.Probe => _root_.Link.Nd.Host.Reach.probe
            linkAddr := match en.reach with
              | nd.Reach.Incomplete => none
              | _ => some (Vector.ofFn fun i => _root_.Link.ofWire (en.link.val.getD i.val 0#u8))
            isRouter := match en.router with | nd.IsRouter.No => false | nd.IsRouter.Yes => true }) := by
      intro o; cases o with | none => rfl | some e => cases e.reach <;> cases e.router <;> rfl
    rw [← hbef_eq, h1 after1, h1 before]; exact hr_prop
  have ha_list : (ip6Of confirm.neighbor).toList = (readConfirm confirm).neighbor :=
    ip6Of_toList confirm.neighbor
  have hstep_cf : _root_.Link.Calls.Step c q (.confirm s.now.val (readConfirm confirm))
      (apply6QBase s q confirm.neighbor after1 nd.NO_ACTIONS discovery.Confirmed.Yes m true) := by
    refine ⟨by rw [inv.clock_eq], m, hm, Or.inl ⟨ip6Of confirm.neighbor, ha_list, ?_⟩⟩
    dsimp only [_root_.Link.Nd.Host.Confirm.event, apply6QBase, readConfirmed, _root_.Link.Calls.NdState.setObservedEntry]
    rw [state_at_self q s.now.val inv.clock_eq, ← hread_en]
    have hcap_none : (if nd.NO_ACTIONS.queued = .Unreachable then some 32 else none) = none := by
      simp [LinkEffect.no_actions_eq]
    rw [hcap_none]
    simp [LinkEffect.no_actions_eq, readActions, _root_.Link.Calls.NdState.act,
      _root_.Link.Calls.NdState.setEntry]
  cases hbef : before with
  | none =>
    subst hbef
    have ha1_none : after1 = none := by simpa using hafter1
    subst ha1_none
    cases hfind_none : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of confirm.neighbor)) with
    | some nb =>
      -- Confirmation clears the retained cooldown even though the entry is hidden.
      have hnb_mem : nb ∈ s.nd.cache.val := List.mem_of_find?_eq_some hfind_none
      have hnb_pred := List.find?_some hfind_none
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hnb_pred
      have hnb_addr : nb.address = confirm.neighbor := ip6Of_inj hnb_pred.2
      have haddr_nz : confirm.neighbor ≠ 0#u128 := hnb_addr ▸ hnb_pred.1
      have haddr_nm : confirm.neighbor.val / 2 ^ 120 ≠ 0xff :=
        hnb_addr ▸ inv.cache_nonmcast nb hnb_mem (hnb_addr ▸ haddr_nz)
      obtain ⟨s', es, q', happly, hs'_eq, post, hruns, hsil, _, hinv'⟩ :=
        apply6_spec inv confirm.neighbor none nd.NO_ACTIONS discovery.Confirmed.Yes m hm
          haddr_nz haddr_nm (fun _ h => by cases h)
          ⟨by simp [LinkEffect.no_actions_eq], by simp [LinkEffect.no_actions_eq]⟩
          (fun _ h => by cases h) (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq])
          (fun _ h => by cases h) (fun _ h => by cases h) true (by simp) (by simp)
      have hruns := hruns.resolve_right Apply6Refusal.no_proposal
      have hconfirm_exec : discovery.Link.confirm6 Mem s s.now confirm = ok s' := by
        have hdis_f : Link.ipv6_disabled Mem s = ok false := by
          unfold Link.ipv6_disabled
          have h1280 : 1280 ≤ s.device_mtu.val := Nat.le_trans inv.mtu_bounds.1 inv.mtu_bounds.2
          have : ¬ (s.device_mtu < nd.MIN_LINK_MTU) := by
            intro hlt; have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [nd.MIN_LINK_MTU] at this; omega
          simp [this]
        unfold discovery.Link.confirm6
        rw [hdis_f, Std.bind_ok, ite_eq_right_of_eq_false _ _ (by decide), hbefore, Std.bind_ok, hnud, Std.bind_ok]; simp only [uncurry_apply_pair]; exact happly
      exact ⟨s', es, q', { run := hconfirm_exec,
                           runs := runs_append (runs_single_step hstep_cf) hruns,
                           silent := fun e he => (hsil e he).1,
                           solicit := ⟨by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], Or.inl (by rw [hs'_eq])⟩,
                           inv := hinv',
                           capacity := confirm_apply_preserves_resolution_capacity hinv' (by rw [hs'_eq]) post
                               (fun _ found => by cases found) }⟩
    | none =>
      obtain ⟨pl, place_post⟩ := place_spec s.nd confirm.neighbor
      have hpl := place_post.run
      have hpl_le := place_post.idx_le
      have hpl_hz := place_post.zero_full
      have hpl_lt := place_post.found
      have hpl_ne := place_post.no_dup
      have hpl8 : nd.Nd.place Mem s.nd confirm.neighbor = ok 8#usize := by
        have hcf := cache_find_iff_place s.nd confirm.neighbor pl hpl_le hpl_hz hpl_lt hpl_ne
        rw [hfind_none] at hcf
        by_cases hlt : pl.val < 8
        · rw [ite_eq_left hlt] at hcf
          obtain ⟨_, nb, hnb_get, _⟩ := hpl_lt hlt
          rw [hnb_get] at hcf; cases hcf
        · have h8 : pl = 8#usize := UScalar.eq_of_val_eq (by have : (8#usize).val = 8 := rfl; omega)
          rwa [h8] at hpl
      have happly_id : discovery.Link.apply6 Mem s s.now confirm.neighbor none nd.NO_ACTIONS discovery.Confirmed.Yes = ok s := by
        unfold discovery.Link.apply6
        simp only [LinkEffect.no_actions_eq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hpl8, cache_len_eq]
        rw [ite_eq_right_of_eq_false _ _ (by decide)]
      have hconfirm_exec : discovery.Link.confirm6 Mem s s.now confirm = ok s := by
        have hdis_f : Link.ipv6_disabled Mem s = ok false := by
          unfold Link.ipv6_disabled
          have h1280 : 1280 ≤ s.device_mtu.val := Nat.le_trans inv.mtu_bounds.1 inv.mtu_bounds.2
          have : ¬ (s.device_mtu < nd.MIN_LINK_MTU) := by
            intro hlt; have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [nd.MIN_LINK_MTU] at this; omega
          simp [this]
        unfold discovery.Link.confirm6
        rw [hdis_f, Std.bind_ok, ite_eq_right_of_eq_false _ _ (by decide), hbefore, Std.bind_ok, hnud, Std.bind_ok]; simp only [uncurry_apply_pair]; exact happly_id
      have hq_none : q.nd.cache (ip6Of confirm.neighbor) = none := by simpa using hbef_eq.symm
      have hq_not_ns : ∀ p ∈ q.nd.owedNs, p.1 ≠ ip6Of confirm.neighbor := by
        intro p hp heq
        have hmem := inv.owedNs_perm.mem_iff.mp hp
        obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hmem
        by_cases hnz : (nb.address == 0#u128) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hnz)] at hfp; cases hfp
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hnz)] at hfp
          have hnb_nz : nb.address ≠ 0#u128 := by simpa using hnz
          cases hwn : nb.want_ns <;> simp only [readSolicit, hwn, Option.map_none, Option.map_some] at hfp
          · cases hfp
          · cases hfp; dsimp only at heq; have hfn := List.find?_eq_none.mp hfind_none nb hnb; simp [hnb_nz, heq] at hfn
          · cases hfp; dsimp only at heq; have hfn := List.find?_eq_none.mp hfind_none nb hnb; simp [hnb_nz, heq] at hfn
      have hno : readActions nd.NO_ACTIONS = [] := by simp [readActions, LinkEffect.no_actions_eq]
      let hop := ip6Of confirm.neighbor
      have hqb_eq : apply6QBase s q confirm.neighbor none nd.NO_ACTIONS discovery.Confirmed.Yes m true =
          { q with nd := { q.nd with missedDeadline := m, failedUntil := fun a =>
              if a = hop then none else q.nd.failedUntil a } } := by
        dsimp only [apply6QBase]; rw [hno]
        dsimp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
        simp only [Option.map_none, Option.any_none, Bool.and_false, List.contains_nil, List.filter_nil, List.map_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
        have hch : ¬ (q.nd.cache (ip6Of confirm.neighbor)).map (·.reach) ≠ none := by simp [hq_none]
        have hch_f : decide ((q.nd.cache (ip6Of confirm.neighbor)).map (·.reach) ≠ none) = false := decide_eq_false hch
        have hcf : (fun x => if x = ip6Of confirm.neighbor then none else q.nd.cache x) = q.nd.cache := by
          funext x; split_ifs with hx
          · subst hx; exact hq_none.symm
          · rfl
        have hns : q.nd.owedNs.filter (fun p => if p.1 = ip6Of confirm.neighbor then false else true) = q.nd.owedNs := by
          rw [List.filter_eq_self]; intro p hp; simp [hq_not_ns p hp]
        simp only [hch_f, Bool.or_false, Bool.false_eq_true, LinkEffect.no_actions_eq, ne_eq, not_true_eq_false, and_false, ↓reduceIte, hcf, hns, _root_.Link.Calls.pushOwedUp_nil, hop]
      have hinv_m : StateInv c s (apply6QBase s q confirm.neighbor none nd.NO_ACTIONS discovery.Confirmed.Yes m true) := by
        rw [hqb_eq]
        refine { inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h)) with nd_cooldown := ?_ }
        refine NdCooldownInv.clearWithoutFailure (key := confirm.neighbor) inv.nd_cooldown ?_ ?_
        · intro row member valid same _
          have h := List.find?_eq_none.mp hfind_none row member
          have hvalid : (row.address != 0#u128) = true := bne_iff_ne.mpr valid
          have haddress : decide (ip6Of row.address = ip6Of confirm.neighbor) = true :=
            decide_eq_true (congrArg ip6Of same)
          simp only [hvalid, haddress, Bool.and_true] at h
          exact (h True.intro).elim
        · intro addr
          by_cases same : addr = confirm.neighbor
          · subst addr; simp [hop]
          · have hip : ip6Of addr ≠ ip6Of confirm.neighbor := fun h => same (ip6Of_inj h)
            simp [hop, same, hip]
      exact ⟨s, [], _, { run := hconfirm_exec,
                         runs := runs_single_step hstep_cf,
                         silent := by simp,
                         solicit := rsFieldsUnchangedOrCleared_refl s,
                         inv := hinv_m,
                         capacity := id }⟩
  | some en =>
    subst hbef
    cases hfd : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of confirm.neighbor)) with
    | none => rw [hfd] at hbef_find; simp at hbef_find
    | some nb =>
      rw [hfd] at hbef_find
      have hnb_live : nb.failed = false := by
        cases h : nb.failed
        · rfl
        · simp [h] at hbef_find
      have hnb_en : nb.entry = en := by simpa [hnb_live] using hbef_find.symm
      have hnb_mem : nb ∈ s.nd.cache.val := List.mem_of_find?_eq_some hfd
      have hnb_pred := List.find?_some hfd
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hnb_pred
      have hnb_addr : nb.address = confirm.neighbor := ip6Of_inj hnb_pred.2
      have haddr_nz : confirm.neighbor ≠ 0#u128 := hnb_addr ▸ hnb_pred.1
      have haddr_nm : confirm.neighbor.val / 2 ^ 120 ≠ 0xff :=
        hnb_addr ▸ inv.cache_nonmcast nb hnb_mem (hnb_addr ▸ haddr_nz)
      have hnb_cf := inv.cache_fields nb hnb_mem (hnb_addr ▸ haddr_nz)
      have haddr_active : ∀ en', after1 = some en' →
          (en'.reach = .Incomplete ∨ en'.reach = .Delay ∨ en'.reach = .Probe) → confirm.neighbor ≠ 1#u128 := by
        intro en' ha' hrc
        rw [hafter1] at ha'; simp only [Option.map_some, Option.some.injEq] at ha'; subst ha'
        cases hrc0 : en.reach <;> simp [hrc0] at hrc
        rw [← hnb_addr]; exact hnb_cf.not_loopback (Or.inl (hnb_en ▸ hrc0))
      have hinc_sol : ∀ en', after1 = some en' → (en'.reach = .Incomplete ∨ en'.reach = .Probe) →
          (∀ nb' ∈ s.nd.cache.val, nb'.address = confirm.neighbor →
            nb'.failed = true ∨ nb'.entry.reach ≠ en'.reach) →
          nd.NO_ACTIONS.solicit ≠ .Nothing := by
        intro en' ha' hrc hall
        rw [hafter1] at ha'; simp only [Option.map_some, Option.some.injEq] at ha'; subst ha'
        cases hrc0 : en.reach <;> simp [hrc0] at hrc
        exact absurd (by rw [hnb_en]; simp only [hrc0])
          ((hall nb hnb_mem hnb_addr).resolve_left (by simp [hnb_live]))
      obtain ⟨s', es, q', happly, hs'_eq, post, hruns, hsil, _, hinv'⟩ :=
        apply6_spec inv confirm.neighbor after1 nd.NO_ACTIONS discovery.Confirmed.Yes m hm
          haddr_nz haddr_nm haddr_active
          ⟨by simp [LinkEffect.no_actions_eq], by simp [LinkEffect.no_actions_eq]⟩
          hinc_sol (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq])
          (fun _ _ hall => absurd hnb_addr (hall nb hnb_mem))
          (fun _ _ hall => absurd hnb_addr (hall nb hnb_mem)) true (by simp)
          (fun en' proposal incomplete => by
            rw [hafter1] at proposal
            simp only [Option.map_some, Option.some.injEq] at proposal
            subst en'
            have beforeIncomplete : en.reach = .Incomplete := by
              cases reach : en.reach <;> simp [reach] at incomplete ⊢
            exact Or.inr ⟨nb, hnb_mem, hnb_addr, hnb_live, by rw [hnb_en]; exact beforeIncomplete⟩)
      have hruns := hruns.resolve_right (fun refused => refused.fresh nb hnb_mem hnb_addr)
      have hconfirm_exec : discovery.Link.confirm6 Mem s s.now confirm = ok s' := by
        have hdis_f : Link.ipv6_disabled Mem s = ok false := by
          unfold Link.ipv6_disabled
          have h1280 : 1280 ≤ s.device_mtu.val := Nat.le_trans inv.mtu_bounds.1 inv.mtu_bounds.2
          have : ¬ (s.device_mtu < nd.MIN_LINK_MTU) := by
            intro hlt; have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [nd.MIN_LINK_MTU] at this; omega
          simp [this]
        unfold discovery.Link.confirm6
        rw [hdis_f, Std.bind_ok, ite_eq_right_of_eq_false _ _ (by decide), hbefore, Std.bind_ok, hnud, Std.bind_ok]; simp only [uncurry_apply_pair]; exact happly
      exact ⟨s', es, q', { run := hconfirm_exec,
                           runs := runs_append (runs_single_step hstep_cf) hruns,
                           silent := fun e he => (hsil e he).1,
                           solicit := ⟨by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], Or.inl (by rw [hs'_eq])⟩,
                           inv := hinv',
                           capacity := confirm_apply_preserves_resolution_capacity hinv' (by rw [hs'_eq]) post (by
                               intro entry found incomplete
                               rw [hafter1] at found
                               simp only [Option.map_some, Option.some.injEq] at found
                               subst found
                               have earlier : en.reach = .Incomplete := by
                                 cases reach : en.reach <;> simp [reach] at incomplete ⊢
                               exact ⟨nb, hnb_mem, (pending_nd_fields nb).mpr
                                 ⟨hnb_pred.1, hnb_live, by rw [hnb_en, earlier]⟩, hnb_addr⟩) }⟩

/-- What `confirm6_spec` gives about `s'`, `es`, `q'`. -/
structure Confirm6SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (confirm : fictionet_interface_packets.Confirm) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.confirm6 Mem s s.now confirm = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
      (.confirm s.now.val (readConfirm confirm) :: es) q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  solicit : RsFieldsUnchangedOrCleared s s'
  inv : StateInv c s' q'

theorem confirm6_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (confirm : fictionet_interface_packets.Confirm) :
    ∃ s' es q', Confirm6SpecPost c s q confirm s' es q' := by
  obtain ⟨s', es, q', confirm6_spec_with_capacity_post⟩ := confirm6_spec_with_capacity inv confirm
  have run := confirm6_spec_with_capacity_post.run
  have steps := confirm6_spec_with_capacity_post.runs
  have silent := confirm6_spec_with_capacity_post.silent
  have solicit := confirm6_spec_with_capacity_post.solicit
  have valid := confirm6_spec_with_capacity_post.inv
  exact ⟨s', es, q', { run := run,
                       runs := steps,
                       silent := silent,
                       solicit := solicit,
                       inv := valid }⟩

/-- What `neighbour_timer_aged_spec` gives about `s'`, `es`, `q'`, `nb'`. -/
structure NeighbourTimerAgedSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (place : Usize) (n : nd.Neighbour6) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) (nb' : fictionet_layer_link.nd.Neighbour6) : Prop where
  run : discovery.Link.neighbour_timer Mem s s.now n = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  shapes : (∀ e ∈ es, DestFreeEv e)
  frame : s' = { s with
      nd := { s.nd with
        cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
        generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
      owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
      due := s'.due }
  due_le : s'.due.val ≤ s.due.val
  cache_set : s'.nd.cache.val = s.nd.cache.val.set place.val nb'
  address_eq : nb'.address = n.address
  entry_stale : nb'.entry = { n.entry with reach := .Stale }
  inv : StateInv c s' q'

/-- RFC 4861 7.3.3: the timer of a `Reachable` entry whose ReachableTime has run out moves it to
`Stale`. `neighbour_timer` does it in place: the slot `place` of the new cache holds the `Stale`
entry, the log is the `.nud … .reachableTimeout` event and what `apply6` adds to it. -/
theorem neighbour_timer_aged_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hrc : n.entry.reach = .Reachable) (hel : n.since.val + s.nd.reachable_ms.val ≤ s.now.val) :
    ∃ s' es q' nb', NeighbourTimerAgedSpecPost c s q place n s' es q' nb' := by
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
  have hlive : n.failed = false := live_of_not_incomplete inv hn_mem hnz (by rw [hrc]; decide)
  have hn_cf := inv.cache_fields n hn_mem hnz
  have hn_nm := inv.cache_nonmcast n hn_mem hnz
  have hq_cache_n := neighbour_cache_read inv place hpl n hn hnz hlive
  have hel_t : elapsed s.now n.since s.nd.reachable_ms = ok true := by
    rw [elapsed_spec, decide_eq_true hel]
  let after1 : Option nd.Entry := some { n.entry with reach := .Stale }
  have hnud : nd.nud_step (some n.entry) nd.Event.ReachableTimeout = ok (after1, nd.NO_ACTIONS) := by
    exact LinkEffect.nud_step_reachable_timeout hrc
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hstep_nud : _root_.Link.Calls.Step c q (.nud s.now.val (ip6Of n.address) .reachableTimeout)
      (apply6QBase s q n.address after1 nd.NO_ACTIONS discovery.Confirmed.No m) := by
    refine LinkStep.nud_iff.mpr ⟨m, { clock_le := by rw [inv.clock_eq], kind := Or.inl rfl, timer := ?_, missed := hm, selects := (fun hp => by rw [_root_.Link.Calls.NdState.passesRouter_reachableTimeout] at hp; cases hp), next := ?_ }⟩
    · dsimp only [_root_.Link.Nd.Host.TimerAfter]; rw [inv.vars_eq, ← hn_cf.since_eq hlive]; exact hel
    · rw [_root_.Link.Calls.NdState.afterNud_of_not_passes _ (_root_.Link.Calls.NdState.passesRouter_reachableTimeout _ _ _)]
      dsimp only [apply6QBase, readConfirmed, _root_.Link.Calls.NdState.applyNud]
      rw [state_at_self q s.now.val inv.clock_eq, hq_cache_n]
      have hnud_r : _root_.Link.Nd.Host.nudStep (some (readEntry n.entry)) .reachableTimeout =
          (after1.map readEntry, readActions nd.NO_ACTIONS) := by
        dsimp only [after1]
        cases hne : n.entry with
        | mk rc lk rt =>
          rw [hne] at hrc; dsimp only at hrc; subst hrc
          simp [readEntry, readReach, readActions, LinkEffect.no_actions_eq, _root_.Link.Nd.Host.nudStep]
      rw [hnud_r]; simp only [Bool.false_and, LinkEffect.no_actions_eq, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
        _root_.Link.Calls.NdState.act, readActions, _root_.Link.Calls.pushOwedUp,
        List.contains_nil, List.append_nil]
      simp
  obtain ⟨s', es, q', happly, hs'_eq, hpost, hruns, hsil, _, hinv'⟩ :=
    apply6_spec inv n.address after1 nd.NO_ACTIONS discovery.Confirmed.No m hm
      hnz hn_nm
      (fun en' ha' h => by simp [after1] at ha'; subst ha'; rcases h with h | h | h <;> cases h)
      ⟨by simp [LinkEffect.no_actions_eq], by simp [LinkEffect.no_actions_eq]⟩
      (fun en' ha' h _ => by simp [after1] at ha'; subst ha'; rcases h with h | h <;> cases h)
      (by simp [LinkEffect.no_actions_eq])
      (by simp [LinkEffect.no_actions_eq])
      (fun _ _ hall => absurd rfl (hall n hn_mem))
      (fun _ _ hall => absurd rfl (hall n hn_mem)) false
      (fun _ => cacheRow_failure_due inv hn hnz (by simp [hlive]))
      (fun en proposal incomplete => by simp [after1] at proposal; subst en; cases incomplete)
  have hruns := hruns.resolve_right (fun refused => refused.fresh n hn_mem rfl)
  have baseSerial : (apply6QBase s q n.address after1 nd.NO_ACTIONS discovery.Confirmed.No m).nd.resolutionSerial =
      q.nd.resolutionSerial := by
    simp [after1, _root_.Link.Calls.NdState.setEntry,
      _root_.Link.Calls.NdState.act, readEntry, readReach]
  have serial : s'.resolution_serial = s.resolution_serial := UScalar.eq_of_val_eq
    (hinv'.resolution_serial_eq.symm.trans ((apply6_runs_keep_serial hruns hsil).trans
      (baseSerial.trans inv.resolution_serial_eq)))
  have hnt_exec : discovery.Link.neighbour_timer Mem s s.now n = ok s' := by
    unfold discovery.Link.neighbour_timer
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_t, Std.bind_ok]; simp only [↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair]
    exact happly
  obtain ⟨k, hk8, nb', hcache, haddr, hentry, hother⟩ := hpost.target_cache_set _ rfl (Or.inl ⟨n, hn_mem, rfl⟩)
  have hkp : k = place.val := by
    by_contra hne
    exact hother place.val hpl (Ne.symm hne) n hn rfl
  subst hkp
  exact ⟨s', .nud s.now.val (ip6Of n.address) .reachableTimeout :: es, q', nb', { run := hnt_exec,
                                                                                  runs := runs_append (runs_single_step hstep_nud) hruns,
                                                                                  silent := fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩) (fun h => (hsil e h).1),
                                                                                  shapes := fun e he => (List.mem_cons.mp he).elim (fun h => Or.inl ⟨_, _, h⟩)
                                                                                      (fun h => by
                                                                                        rcases (hsil e h).2 with ⟨cl, a, _, ha⟩ | ⟨sol, mac, ha⟩ | ⟨⟨act, ha⟩, _⟩
                                                                                        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, cl, a, ha⟩)))
                                                                                        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨sol, mac, ha⟩)))
                                                                                        · exact Or.inr (Or.inr (Or.inl ⟨_, _, act, ha⟩))),
                                                                                  frame := by simpa only [serial] using hs'_eq,
                                                                                  due_le := hpost.due_le,
                                                                                  cache_set := hcache,
                                                                                  address_eq := haddr,
                                                                                  entry_stale := hentry,
                                                                                  inv := hinv' }⟩

end LinkLayerNdCore
