import LinkLayer.Lemmas.Nd.Core.Apply6.Spec

/-! # Neighbor Discovery `resolve6_now` core proofs for `Link<Arrays>` -/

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

/-! ## Part 4B: `resolve6_now`, `resolve6`, `pull_owed`, `pull`, and `prune_owed` -/

/-- Shared helper for the cache-miss insertion path of `discovery.Link.resolve6_now`. -/
private theorem resolve6_insert_helper {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (address : U128)
    (haddr_nz : address ≠ 0#u128) (haddr_ne1 : address ≠ 1#u128)
    (haddr_nm : address.val / 2 ^ 120 ≠ 0xff)
    (hno_cache_s : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address)
    (hcredit : s.owed_up_len.val < 32)
    (room : s.resolution_serial ≠ core.num.U64.MAX) :
    let listed : Bool := (q.nd.routers (ip6Of address)).isSome
    ∃ s' es q',
      (do
        let claim ← discovery.Link.claim_of Mem s address nd.Solicit.Multicast
        let i4 ← nd.Nd.victim Mem s.nd claim
        if i4 = 8#usize then ok s
        else do
          let router ← if listed then ok nd.IsRouter.Yes else ok nd.IsRouter.No
          let (after1, actions) ← nd.nud_step none (nd.Event.Send router)
          discovery.Link.apply6 Mem s s.now address after1 actions discovery.Confirmed.No) = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      s'.now = s.now ∧
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
      s'.nd.retrans_ms = s.nd.retrans_ms ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      (∀ nb' ∈ s'.nd.cache.val, nb'.address ≠ 0#u128 → nb'.address ≠ address → nb' ∈ s.nd.cache.val) ∧
      (∀ nb' ∈ s'.nd.cache.val, nb'.address = address →
        nb'.entry.reach = .Incomplete ∧ nb'.since = s.now ∧
        ((∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ o.state = .Assigned) →
          nb'.want_ns = .Multicast)) ∧
      (∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 →
        ∃ r0 ∈ s.nd.routers.val, r0.address ≠ 0#u128 ∧ r0.since.val + r0.lifetime_ms.val = r.since.val + r.lifetime_ms.val) ∧
      (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
       s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
       s'.due.val ≤ s.due.val ∧ s'.due.val < U64.max ∧
       RsFieldsUnchangedOrCleared s s' ∧
       s' = { s with resolution_serial := s'.resolution_serial,
                     nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld },
                     owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due } ∧
       ((∃ a, q.nd.assigned a = true) → ∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨
         (∃ cl a, e = .evict s.now.val cl a) ∨ e = .resolve s.now.val (ip6Of address))) ∧
      StateInv c s' q' := by
  intro listed
  let claim := apply6ClaimVal s address nd.Solicit.Multicast
  have hclaim_exec : discovery.Link.claim_of Mem s address nd.Solicit.Multicast = ok claim :=
    claim_of_spec s address nd.Solicit.Multicast
  obtain ⟨v, victim_post⟩ := victim_spec s.nd claim
  have hv_exec := victim_post.run
  have hv_le := victim_post.idx_le
  have hv_full := victim_post.full
  let router : nd.IsRouter := if listed then .Yes else .No
  let after1 : Option nd.Entry := some { reach := .Incomplete, link := nd.NO_NEIGHBOUR6.entry.link, router := router }
  let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Multicast }
  have hnud : nd.nud_step none (nd.Event.Send router) = ok (after1, acts) := by
    dsimp only [after1, acts]
    rw [LinkEffect.nud_step_none_send]
    simp [nd.NO_NEIGHBOUR6]
  have hnone : q.nd.cache (ip6Of address) = none := cache_none_of_absent inv address hno_cache_s
  by_cases hv_lt : v.val < 8
  swap
  · -- No evictable place for this claim: the call keeps `s`.
    have hv8 : v = 8#usize := UScalar.eq_of_val_eq (by have := hv_le; simp; omega)
    have hdue : s.due.val < U64.max := by
      by_contra hge
      have hmax : s.due = core.num.U64.MAX := UScalar.eq_of_val_eq (by
        have hle := s.due.hBounds; rw [u64_max_val]; have := u64_max_nat; simp [UScalarTy.numBits] at hle; omega)
      have hnb0_lt : 0 < s.nd.cache.val.length := by rw [cache_len_8]; omega
      let nb0 := s.nd.cache.val[0]'hnb0_lt
      have hnb0_mem : nb0 ∈ s.nd.cache.val := List.getElem_mem hnb0_lt
      obtain ⟨hnz, hno⟩ := hv_full (by omega) nb0 hnb0_mem
      have hfl : nb0.failed = false := by
        cases hf : nb0.failed with
        | false => rfl
        | true =>
          have hdl := (inv.cache_failed nb0 hnb0_mem hnz hf).2.2
          have hdb := (inv.due_bound.2.2.1 nb0 hnb0_mem hnz).1
          have := u64_max_nat
          omega
      have hrc : nb0.entry.reach = .Stale := by
        have hact0 := activeCount_zero_of_due_max inv hmax
        have hnot_act : (nb0.address != 0#u128 && !nb0.failed && match nb0.entry.reach with
            | .Incomplete | .Delay | .Probe => true | _ => false) = false := by
          unfold activeCount at hact0
          have h0 := List.countP_eq_zero.mp hact0 nb0 hnb0_mem
          exact Bool.eq_false_iff.mpr h0
        cases hrc' : nb0.entry.reach with
        | Stale => rfl
        | Incomplete | Delay | Probe =>
          simp [hnz, hfl, hrc'] at hnot_act
        | Reachable =>
          have hcf := inv.cache_fields nb0 hnb0_mem hnz
          have hdl := hcf.deadline_eq hfl
          unfold cacheDeadline at hdl
          rw [hrc'] at hdl; dsimp only at hdl
          have hact_le : activeAt (nb0.since.val + s.nd.reachable_ms.val) ≤ U64.max - 1 := Nat.min_le_right _ _
          have hdb := (inv.due_bound.2.2.1 nb0 hnb0_mem hnz).1
          have := u64_max_nat; omega
      rcases hno with hrt | hrank
      · have hrt_eq := is_router_iff inv nb0.address
        rw [hrt, router_none_of_due_max inv hmax, ok.injEq] at hrt_eq
        cases hrt_eq
      · have hwn : nb0.want_ns = .Nothing := by
          by_contra hwn
          have hdb := (inv.due_bound.2.2.1 nb0 hnb0_mem hnz).2 hwn
          have hact_le : activeAt (whenReady nb0.ns_spaced_from s.nd.retrans_ms.val) ≤ U64.max - 1 :=
            Nat.min_le_right _ _
          have := u64_max_nat; omega
        have hpr1 : (LinkEffect.placeRankValue nb0).val = 1 := by
          simp [LinkEffect.placeRankValue, hfl, hrc, hwn]
        have hcm_ge1 : 1 ≤ (LinkEffect.claimMostValue claim).val := by
          cases claim <;> decide
        omega
    refine ⟨s, [], q, by rw [hclaim_exec, Std.bind_ok, hv_exec, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hv8)],
      .nil rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun nb hnb _ _ => hnb, fun nb hnb ha => absurd ha (hno_cache_s nb hnb),
      fun r hr hnz => ⟨r, hr, hnz, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, le_refl _, hdue, rsFieldsUnchangedOrCleared_refl s, rfl,
        fun _ e he => by cases he⟩, inv⟩
  have hv_ne8 : v ≠ 8#usize := fun h => by rw [h] at hv_lt; exact absurd hv_lt (by decide)
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have rfcRoom : q.nd.resolutionSerial < 2 ^ 64 - 1 := by
    rw [inv.resolution_serial_eq, ← u64_max_nat, ← u64_max_val]
    have bounded : s.resolution_serial.val ≤ core.num.U64.MAX.val := by
      rw [u64_max_val]
      have h := s.resolution_serial.hBounds
      have maxVal := u64_max_nat
      simp [UScalarTy.numBits] at h
      omega
    exact Nat.lt_of_le_of_ne bounded (fun eq => room (UScalar.eq_of_val_eq eq))
  have hstep_res : _root_.Link.Calls.Step c q (.resolve s.now.val (ip6Of address))
      (apply6QBase s q address after1 acts discovery.Confirmed.No m) := by
    refine LinkStep.resolve_iff.mpr ⟨m, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, ipv6_on := inv.ipv6_enabled, uncached := hnone, not_cooling := ?_, resolution_room := rfcRoom, specified := Bool.eq_false_iff.mpr (fun h => haddr_nz ((isUnspecified_ip6Of_iff address).mp h)), not_loopback := Bool.eq_false_iff.mpr (fun h => haddr_ne1 ((isLoopback_ip6Of_iff address).mp h)), not_multicast := isMulticast_ip6Of_false address haddr_nm, missed := hm, next := ?_ }⟩
    · intro cooling
      obtain ⟨row, member, same, _, _⟩ := (inv.nd_coolingDown_iff address haddr_nz).mp cooling
      exact hno_cache_s row member same
    dsimp only [apply6QBase, readConfirmed]
    rw [state_at_self q s.now.val inv.clock_eq]
    have hnud_r : _root_.Link.Nd.Host.nudStep none (.send (q.nd.routers (ip6Of address)).isSome) =
        (after1.map readEntry, readActions acts) := by
      dsimp only [after1, acts, router]
      change _root_.Link.Nd.Host.nudStep none (.send listed) = _
      cases listed <;> simp [readEntry, readReach, readActions, LinkEffect.no_actions_eq, _root_.Link.Nd.Host.nudStep]
    rw [hnud_r]; simp only [Bool.false_and]
    have hcap_none : (if acts.queued = .Unreachable then some 32 else none) = none := by
      simp [acts, LinkEffect.no_actions_eq]
    rw [hcap_none]
    have hsince_eq : (fun x => if x = ip6Of address ∧ acts.solicit ≠ .Nothing then s.now.val
        else ((q.nd.setEntry s.now.val (ip6Of address) (after1.map readEntry) false).act (ip6Of address) (readActions acts)).since x) =
        ((q.nd.setEntry s.now.val (ip6Of address) (after1.map readEntry) false).act (ip6Of address) (readActions acts)).since := by
      funext x; split_ifs with hx
      · rw [hx.1]; simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hnone, after1]
      · rfl
    simp only [hsince_eq, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨s', es, q', happly, hs'_eq, hpost, hruns, hsil, ⟨hinc_ev, _⟩, hinv'⟩ :=
    apply6_spec inv address after1 acts discovery.Confirmed.No m hm
      haddr_nz haddr_nm
      (fun _ _ _ => haddr_ne1)
      ⟨fun _ => ⟨_, rfl, rfl⟩, by simp [acts]⟩
      (fun _ _ _ _ => by simp [acts])
      (by simp [acts, LinkEffect.no_actions_eq])
      (fun _ nb hnb hna _ => absurd hna (hno_cache_s nb hnb))
      (fun _ _ _ => by simp [acts, LinkEffect.no_actions_eq])
      (fun _ _ _ => Or.inr ⟨⟨v, hv_exec, hv_lt⟩, hcredit⟩) false
      (fun _ row member same => (hno_cache_s row member same).elim)
      (fun _ _ _ => Or.inl room) (by simp [acts, LinkEffect.no_actions_eq])
  have hruns := hruns.resolve_right (fun refused => by
    obtain ⟨nb, present, addressEq⟩ := hpost.target_cache_exists _ rfl
      (Or.inr ⟨⟨v, hv_exec, hv_lt⟩, hcredit⟩)
    rw [refused.nativeEq] at present
    exact refused.fresh nb present addressEq)
  have hexec : (do
      let claim_ ← discovery.Link.claim_of Mem s address nd.Solicit.Multicast
      let i4 ← nd.Nd.victim Mem s.nd claim_
      if i4 = 8#usize then ok s
      else do
        let router_ ← if listed then ok nd.IsRouter.Yes else ok nd.IsRouter.No
        let (after1_, actions_) ← nd.nud_step none (nd.Event.Send router_)
        discovery.Link.apply6 Mem s s.now address after1_ actions_ discovery.Confirmed.No) = ok s' := by
    rw [hclaim_exec, Std.bind_ok, hv_exec, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hv_ne8)]
    have hr_bind : (if listed then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok router := by
      dsimp only [router]; cases listed <;> rfl
    rw [hr_bind, Std.bind_ok, hnud, Std.bind_ok]; exact happly
  have howed := hpost.owed_unchanged (by simp [acts, LinkEffect.no_actions_eq]) (fun en ha => by simp [after1] at ha; subst ha; rfl)
  have hdue_lt_max : s'.due.val < U64.max := by
    obtain ⟨nb', hnb'_mem, hnb'_addr⟩ := hpost.target_cache_exists _ rfl (Or.inr ⟨⟨v, hv_exec, hv_lt⟩, hcredit⟩)
    have hnb'_nz : nb'.address ≠ 0#u128 := hnb'_addr ▸ haddr_nz
    obtain ⟨_, ha1, hnb'_en, _, _⟩ := hpost.target_cache_entry nb' hnb'_mem hnb'_addr
    simp only [after1, Option.some.injEq] at ha1; subst ha1
    have hnb'_cf := hinv'.cache_fields nb' hnb'_mem hnb'_nz
    have hdb := hinv'.due_bound.2.2.1 nb' hnb'_mem hnb'_nz
    by_cases hfl' : nb'.failed = true
    · have := (hinv'.cache_failed nb' hnb'_mem hnb'_nz hfl').2.2
      have := hdb.1; have := u64_max_nat; omega
    have hlive' : nb'.failed = false := by simpa using hfl'
    cases hwn : nb'.want_ns with
    | Nothing =>
      have hdl := hnb'_cf.deadline_eq hlive'
      unfold cacheDeadline at hdl
      rw [hnb'_en, hwn] at hdl; dsimp only at hdl
      have hact_le : activeAt (nb'.since.val + s'.nd.retrans_ms.val) ≤ U64.max - 1 := Nat.min_le_right _ _
      have := hdb.1; have := u64_max_nat; omega
    | Multicast | Unicast =>
      have hdb2 := hdb.2 (by simp [hwn])
      have hact_le : activeAt (whenReady nb'.ns_spaced_from s'.nd.retrans_ms.val) ≤ U64.max - 1 :=
        Nat.min_le_right _ _
      have := u64_max_nat; omega
  have hno_mut := hpost.routers_kept (by simp [acts, LinkEffect.no_actions_eq]) (by simp [acts, LinkEffect.no_actions_eq])
  have hs'_struct : s' = { s with
      resolution_serial := s'.resolution_serial
      nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due } := by
    conv_lhs => rw [hs'_eq]
    rw [howed.1, howed.2.1, howed.2.2, hno_mut.routers, hno_mut.dests, hno_mut.generation]
  refine ⟨s', .resolve s.now.val (ip6Of address) :: es, q', hexec,
    runs_append (runs_single_step hstep_res) hruns,
    fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩) (fun h => (hsil e h).1),
    by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq],
    howed.1, howed.2.1, howed.2.2, hpost.other_cache_mem, ?_, hpost.routers_preserved,
    ⟨by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq],
      hpost.due_le, hdue_lt_max,
      ⟨by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], Or.inl (by rw [hs'_eq])⟩,
      hs'_struct,
      fun hass e he => (List.mem_cons.mp he).elim (fun h => Or.inr (Or.inr h)) fun h =>
        (hinc_ev _ rfl rfl e h).elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (fun ⟨_, hna⟩ => absurd hass hna))⟩, hinv'⟩
  intro nb' hnb' hna
  obtain ⟨en, ha1, hen, hcases, hwant⟩ := hpost.target_cache_entry nb' hnb' hna
  simp only [after1, Option.some.injEq] at ha1; subst ha1
  have hsn : nb'.since = s.now := by
    rcases hcases with ⟨nb, hnb_s, hnb_a, _⟩ | hsn
    · exact absurd hnb_a (hno_cache_s nb hnb_s)
    · exact hsn
  exact ⟨by rw [hen], hsn, fun hass => hwant hass (by simp [acts])⟩

/-- What `resolve6_now_spec_full` gives about `s'`, `es`, `q'`. -/
structure Resolve6NowSpecFullPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (address : U128) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.resolve6_now Mem s s.now address = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  now_eq : s'.now = s.now
  owed_eq : s'.owed = s.owed
  owed_start_eq : s'.owed_start = s.owed_start
  owed_len_eq : s'.owed_len = s.owed_len
  cache_incomplete : (q.nd.cache (ip6Of address) = none → (q'.nd.cache (ip6Of address)).all (·.reach == .incomplete) = true)
  fields_kept : (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
      s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
      RsFieldsUnchangedOrCleared s s' ∧
      s'.due.val ≤ s.due.val ∧
       (s'.due = core.num.U64.MAX →
         s' = s ∧
         (s'.owed_up_len = 0#usize →
           s.resolution_serial ≠ core.num.U64.MAX →
           address ≠ 0#u128 → address ≠ 1#u128 → address.val / 2 ^ 120 ≠ 0xff →
           (∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned) →
           ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = address)) ∧
       s' = { s with resolution_serial := s'.resolution_serial,
                     nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld },
                     owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due } ∧
       ((∃ a, q.nd.assigned a = true) → ∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨
         (∃ cl a, e = .evict s.now.val cl a) ∨ e = .resolve s.now.val (ip6Of address)))
  inv : StateInv c s' q'
  fresh : (∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 → nb ∈ s.nd.cache.val ∨ nb.since = s.now)

/-- Full spec for `discovery.Link.resolve6_now`: resolves `address` at `s.now` without re-entering
`timers` (so `s.owed`, `s.owed_start`, `s.owed_len` are untouched), optionally collecting a stale
entry and starting resolution (`.collect` + `.resolve` + `apply6`), or starting resolution on a
cache miss when an assigned address and active slot exist. -/
theorem resolve6_now_spec_full {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) :
    ∃ s' es q', Resolve6NowSpecFullPost c s q address s' es q' := by
  have hmcast := (is_multicast_spec address).1
  by_cases exhausted : s.resolution_serial = core.num.U64.MAX
  · refine ⟨s, [], q, {
      run := LinkEffect.resolve6_now_exhausted s s.now address exhausted
      runs := .nil rfl
      silent := by simp
      now_eq := rfl
      owed_eq := rfl
      owed_start_eq := rfl
      owed_len_eq := rfl
      cache_incomplete := fun h => by rw [h]; rfl
      fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s,
        le_refl _, fun _ => ⟨rfl, fun _ room => (room exhausted).elim⟩, rfl, by simp⟩
      inv := inv
      fresh := fun _ h _ => Or.inl h }⟩
  have serialRead : decide (s.resolution_serial = core.num.U64.MAX) = false :=
    decide_eq_false exhausted
  by_cases hskip : address = 0#u128 ∨ address = 1#u128 ∨ address.val / 2 ^ 120 = 0xff
  · have hcond : (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff))) = true := by
      rcases hskip with h | h | h
      · simp only [h, decide_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true, Bool.true_or]
      · have hd : decide (address.val / 2 ^ 120 = 0xff) = true := decide_eq_true h
        simp only [hd, Bool.or_true]
    refine ⟨s, [], q, { run := ?_,
                        runs := .nil rfl,
                        silent := by simp,
                        now_eq := rfl,
                        owed_eq := rfl,
                        owed_start_eq := rfl,
                        owed_len_eq := rfl,
                        cache_incomplete := fun h => by rw [h]; rfl,
                        fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _, fun _ => ⟨rfl, fun _ _ h0 h1 hm _ => by
                            rcases hskip with h | h | h
                            · exact absurd h h0
                            · exact absurd h h1
                            · exact absurd h hm⟩, rfl, by simp⟩,
                        inv := inv,
                        fresh := fun _ h _ => Or.inl h }⟩
    unfold discovery.Link.resolve6_now; rw [hmcast, Std.bind_ok]; simp only [serialRead, Bool.false_or, hcond, ↓reduceIte]
  · push Not at hskip
    obtain ⟨haddr_nz, haddr_ne1, haddr_nm⟩ := hskip
    have hcond_f : (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff))) = false := by
      have hd0 : decide (address = 0#u128) = false := decide_eq_false haddr_nz
      have hd1 : decide (address = 1#u128) = false := decide_eq_false haddr_ne1
      have hdm : decide (address.val / 2 ^ 120 = 0xff) = false := decide_eq_false haddr_nm
      simp only [hd0, hd1, hdm, Bool.or_self]
    let s1 : ArrayLink := s
    have serialRead1 : decide (s1.resolution_serial = core.num.U64.MAX) = false := serialRead
    let q1 : _root_.Link.Calls.State := q
    have hinv1 : StateInv c s1 q1 := inv
    have hs1_now : s1.now = s.now := rfl
    obtain ⟨pl, place_post⟩ := place_spec s1.nd address
    have hpl := place_post.run
    have hpl_le := place_post.idx_le
    have hpl_lt := place_post.found
    have hpl_ne := place_post.no_dup
    by_cases hpl8 : pl < 8#usize
    · have hpl8_nat : pl.val < 8 := hpl8
      obtain ⟨en0, hen0, hen0v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s1.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice]; omega))
      obtain ⟨_, nb_p, hnb_p_get, hnb_p_addr⟩ := hpl_lt hpl8_nat
      have hen0_eq : en0 = nb_p := by
        have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8_nat : pl.val < s1.nd.cache.val.length)
        rw [hnb_p_get] at h; simp only [Array.val_to_slice] at hen0v; rw [hen0v]; exact Option.some.inj h.symm
      rw [hen0_eq] at hen0
      obtain ⟨ac, hac, hac_v⟩ := active_count_spec s1.nd
      have hac_le8 : ac.val ≤ 8 := by rw [hac_v.1]; exact hinv1.active_count_le
      obtain ⟨ac1, hac1, hac1_v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
      have hac1_val : ac1.val = ac.val + 1 := by simpa using hac1_v
      by_cases hcol_cond : nb_p.entry.reach = .Stale ∧ s1.due = core.num.U64.MAX ∧ s1.owed_up_len = 0#usize ∧ ac1 < 8#usize
      · obtain ⟨hrc_st, hdue_max, hup0, hac1_lt8⟩ := hcol_cond
        have hac1_lt8_nat : ac1.val < 8 := hac1_lt8
        have hnb_mem : nb_p ∈ s1.nd.cache.val := List.mem_of_getElem? hnb_p_get
        have credit : Link.has_resolution_credit Mem s1 true = ok true := by
          have available := pending_nd_count_lt_of_available_slot hnb_mem
            (by simp [isPendingNd, hrc_st])
          have arp := pending_arp_count_le s1
          rw [has_resolution_credit_spec s1 true hinv1.owed_up_len_le, ok.injEq, decide_eq_true_eq]
          refine ⟨by simp; omega, ?_⟩
          rw [hup0]
          change 0 + pendingArpCount s1 + pendingNdCount s1 + _ < 32
          simp; omega
        have hnb_nz : nb_p.address ≠ 0#u128 := hnb_p_addr ▸ haddr_nz
        have hnb_cf := hinv1.cache_fields nb_p hnb_mem hnb_nz
        have hnb_wn : nb_p.want_ns = .Nothing := by
          by_contra hne; have h := (hnb_cf.want_ns_sent hne).2; rw [hrc_st] at h; rcases h with h | h <;> cases h
        have hnb_el : s1.nd.cache.val[pl.val]'(by rw [cache_len_8]; exact hpl8_nat) = nb_p := by
          have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8_nat : pl.val < s1.nd.cache.val.length)
          rw [hnb_p_get] at h; exact Option.some.inj h.symm
        let s2 : ArrayLink := { s1 with nd := { s1.nd with ns_unheld := whenMax s1.nd.ns_unheld nb_p.ns_spaced_from } }
        have hs2_note : discovery.Link.note_ns_evicted Mem s1 nb_p.ns_spaced_from = ok s2 := note_ns_evicted_spec s1 nb_p.ns_spaced_from
        have hs2_eq : s2 = { s1 with nd := { s1.nd with ns_unheld := whenMax s1.nd.ns_unheld nb_p.ns_spaced_from } } := rfl
        obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec s2.nd.cache.to_slice pl nd.NO_NEIGHBOUR6 (by simp [Slice.length, Array.val_to_slice]; omega))
        let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s2.nd.cache sl2
        have hc_val : c_arr.val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
          have hb : sl2.val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
            rw [hsl2v, slice_set_val, Array.val_to_slice]
          exact (arrayMutBack_val s2.nd.cache sl2 (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
        let s_col : ArrayLink := { s2 with nd := { s2.nd with cache := c_arr } }
        have hscol_eq : s_col = { s1 with nd := { s1.nd with cache := c_arr, ns_unheld := whenMax s1.nd.ns_unheld nb_p.ns_spaced_from } } := rfl
        -- Emit silent `Step.collect` for `nb_p`
        obtain ⟨m_c, hm_c⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s1.now.val
        let q_col : _root_.Link.Calls.State :=
          { q1 with nd := { q1.nd.setEntry s1.now.val (ip6Of address) none false with missedDeadline := m_c } }
        have hq1_cache_a : q1.nd.cache (ip6Of address) = some (readEntry nb_p.entry) := by
          rw [hinv1.cache_eq]
          have hcf := cache_find_iff_place s1.nd address pl hpl_le (fun h => absurd h haddr_nz) hpl_lt hpl_ne
          rw [ite_eq_left hpl8_nat, hnb_p_get] at hcf; rw [hcf]
          simp [live_of_not_incomplete hinv1 (List.mem_of_getElem? hnb_p_get) (hnb_p_addr ▸ haddr_nz)
            (by rw [hrc_st]; decide)]
        have hstep_col : _root_.Link.Calls.Step c q1 (.collect s1.now.val (ip6Of address)) q_col := by
          refine LinkStep.collect_iff.mpr ⟨readEntry nb_p.entry, m_c,
            { clock_le := by rw [hinv1.clock_eq]
              not_router := by rw [router_none_of_due_max hinv1 hdue_max (ip6Of address)]; rfl
              cache_eq := hq1_cache_a
              collectable := Or.inl (by simp [readEntry, readReach, hrc_st])
              missed := hm_c
              next := ?_ }⟩
          dsimp only [q_col]; rw [state_at_self q1 s1.now.val hinv1.clock_eq]
        have hact_col : activeCount c_arr.val = activeCount s1.nd.cache.val := by
          rw [hc_val]
          have h1 := activeCount_set s1.nd.cache.val pl.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hpl8_nat)
          rw [hnb_el] at h1
          have hno : (nd.NO_NEIGHBOUR6.address != 0#u128 && !nd.NO_NEIGHBOUR6.failed && match nd.NO_NEIGHBOUR6.entry.reach with
              | .Incomplete | .Delay | .Probe => true | _ => false) = false := by simp [nd.NO_NEIGHBOUR6]
          have hnb_inact : (nb_p.address != 0#u128 && !nb_p.failed && match nb_p.entry.reach with
              | .Incomplete | .Delay | .Probe => true | _ => false) = false := by simp [hrc_st]
          simp only [hno, hnb_inact, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
          exact h1
        have hcol_cache_eq : ∀ a, q_col.nd.cache a =
            (c_arr.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = a))).bind (fun x => if x.failed then none else some (readEntry x.entry)) := by
          intro a; rw [hc_val]
          rw [cache_find?_set_other s1.nd.cache.val pl.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hpl8_nat)
            (fun i j hi hj hij x y hx hy h1 h2 => hinv1.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
            (fun h => by simp [nd.NO_NEIGHBOUR6] at h) a, hnb_el, hnb_p_addr]
          have hno0 : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [nd.NO_NEIGHBOUR6]
          rw [hno0]; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, haddr_nz]
          by_cases ha : a = ip6Of address
          · subst ha; simp [q_col, _root_.Link.Calls.NdState.setEntry]
          · simp [q_col, _root_.Link.Calls.NdState.setEntry, ha, hinv1.cache_eq a]
        have hinv_col : StateInv c s_col q_col := by
          have hinv_m := hinv1.with_missedDeadline m_c (fun h => hm_c.mpr (Or.inl h))
          exact
            (LinkStateFrame.inv_frame hinv_m [.ndCache, .ndNsUnheld] [.ndCache, .ndSince, .ndSent, .ndOwedNs]
              (by frame_same [hscol_eq])
              (by
                have serial : q_col.nd.resolutionSerial = q1.nd.resolutionSerial := by
                  simp [q_col, _root_.Link.Calls.NdState.setEntry]
                frame_same [serial])
              (by
                state_frame_rest
                case owedNdRel =>
                  obtain ⟨dr, lv, hp, hd, hl⟩ := hinv1.owed_nd_rel
                  refine ⟨dr, lv, hp, fun x hx => Or.inl (missedAt_of_dropped_mem hinv1 hm_c hp hd hx), ?_⟩
                  rw [hscol_eq]
                  refine hl.imp fun _ _ hr => ndNaRel_congr (q := q1) (q' := q_col) hr rfl rfl ?_
                  intro a
                  by_cases same : a = ip6Of address
                  · left; simp [q_col, _root_.Link.Calls.NdState.setEntry, same]
                  · right; simp [q_col, _root_.Link.Calls.NdState.setEntry, same]
                case activeCountLt =>
                  rw [hscol_eq]; dsimp only; rw [hact_col]; exact hinv1.active_count_le
                case cacheNodup =>
                  intro i j hi hj hij x y hx hy h1nz h2nz
                  rw [hscol_eq] at hx hy; dsimp only at hx hy; rw [hc_val] at hx hy
                  by_cases hi0 : i = pl.val
                  · subst hi0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8_nat)] at hx; cases hx; simp [nd.NO_NEIGHBOUR6] at h1nz
                  · rw [List.getElem?_set_ne (Ne.symm hi0)] at hx
                    by_cases hj0 : j = pl.val
                    · subst hj0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8_nat)] at hy; cases hy; simp [nd.NO_NEIGHBOUR6] at h2nz
                    · rw [List.getElem?_set_ne (Ne.symm hj0)] at hy
                      exact hinv1.cache_nodup i j hi hj hij x y hx hy h1nz h2nz
                case cacheNonmcast =>
                  intro nb hnb hnbz; rw [hscol_eq] at hnb; dsimp only at hnb; rw [hc_val] at hnb
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                  by_cases hjp : j = pl.val
                  · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                  · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
                    exact hinv1.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnbz
                case cacheEq =>
                  intro a; rw [hscol_eq]; exact hcol_cache_eq a
                case cacheFields =>
                  intro nb hnb hnbz; rw [hscol_eq] at hnb; dsimp only at hnb; rw [hc_val] at hnb
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                  have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
                  by_cases hjp : j = pl.val
                  · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                  · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
                    have hne_a : (s1.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ address := by
                      rw [← hnb_p_addr]
                      exact hinv1.cache_nodup j pl.val hj8 hpl8_nat hjp _ _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)) hnb_p_get hnbz hnb_nz
                    have hne_ip : ip6Of (s1.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of address :=
                      fun e => hne_a (ip6Of_inj e)
                    have hdl : cacheDeadline s_col.nd (s1.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) =
                        cacheDeadline s1.nd (s1.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) := by
                      unfold cacheDeadline; rw [hscol_eq]
                    have hnow_c : s_col.now = s1.now := by rw [hscol_eq]
                    simpa [q_col, _root_.Link.Calls.NdState.setEntry, hne_ip, hdl, hnow_c] using
                      hinv1.cache_fields _ (List.getElem_mem (by rw [cache_len_8]; exact hj8)) hnbz
                case cacheTokens =>
                  rw [hscol_eq]; dsimp only; rw [hc_val]
                  exact cacheTokens_set _ _ _ hinv1.cache_tokens (fun nz _ _ => by
                    exact (nz (by simp [nd.NO_NEIGHBOUR6])).elim)
                case cacheFailed =>
                  rw [hscol_eq]; dsimp only; rw [hc_val]
                  exact cacheFailed_set _ _ _ hinv1.cache_failed (fun h => (h (by simp [nd.NO_NEIGHBOUR6])).elim)
                case ndCooldown =>
                  rw [hscol_eq]
                  change NdCooldownInv c_arr.val s1.now.val q_col.nd
                  rw [hc_val]
                  have live := live_of_not_incomplete hinv1 hnb_mem hnb_nz (by rw [hrc_st]; decide)
                  exact hinv1.nd_cooldown.writeWithoutFailure hnb_p_get (by simp [live])
                    (by simp [nd.NO_NEIGHBOUR6]) rfl
                case owedNsPerm =>
                  rw [hscol_eq]; dsimp only; rw [hc_val]
                  let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
                    fun x => if x.address == 0#u128 then none else (readSolicit x.want_ns).map (ip6Of x.address, ·)
                  have hfm := filterMap_set_perm f s1.nd.cache.val pl.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hpl8_nat)
                  have hf0 : f (s1.nd.cache.val[pl.val]'(by rw [cache_len_8]; exact hpl8_nat)) = none := by
                    rw [hnb_el]; simp [f, hnb_wn, readSolicit]
                  have hf1 : f nd.NO_NEIGHBOUR6 = none := by simp [f, nd.NO_NEIGHBOUR6]
                  have heq : (s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6).filterMap f = s1.nd.cache.val.filterMap f := by
                    rw [hfm.1, hfm.2, hf0, hf1]
                  have hq_ns : q_col.nd.owedNs = q1.nd.owedNs := by
                    dsimp only [q_col, _root_.Link.Calls.NdState.setEntry]
                    have hfilt : q1.nd.owedNs.filter (fun p => if p.1 = ip6Of address then false else true) = q1.nd.owedNs := by
                      rw [List.filter_eq_self]; intro p hp
                      have hmem := hinv1.owedNs_perm.subset hp
                      obtain ⟨nb0, hnb0_m, hnb0_f⟩ := List.mem_filterMap.mp hmem
                      obtain ⟨j0, hj0, rfl⟩ := List.getElem_of_mem hnb0_m
                      have hj08 : j0 < 8 := by rw [cache_len_8] at hj0; exact hj0
                      by_cases hj0p : j0 = pl.val
                      · subst hj0p; rw [hnb_el] at hnb0_f; simp [hnb_wn, readSolicit] at hnb0_f
                      · by_cases hz0 : ((s1.nd.cache.val[j0]'(by rw [cache_len_8]; exact hj08)).address == 0#u128) = true
                        · simp [hz0] at hnb0_f
                        · simp only [hz0, Bool.false_eq_true, ↓reduceIte] at hnb0_f
                          rw [Option.map_eq_some_iff] at hnb0_f
                          obtain ⟨_, _, hpair⟩ := hnb0_f
                          have hne_a : (s1.nd.cache.val[j0]'(by rw [cache_len_8]; exact hj08)).address ≠ address := by
                            rw [← hnb_p_addr]
                            exact hinv1.cache_nodup j0 pl.val hj08 hpl8_nat hj0p _ _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj08)) hnb_p_get (by simpa using hz0) hnb_nz
                          have hne_ip : ip6Of (s1.nd.cache.val[j0]'(by rw [cache_len_8]; exact hj08)).address ≠ ip6Of address :=
                            fun e => hne_a (ip6Of_inj e)
                          rw [← hpair]; simp [hne_ip]
                    simp only [Option.any_none, Bool.and_false, Bool.or_self]; exact hfilt
                  have hop : q1.nd.owedNs.Perm (s1.nd.cache.val.filterMap f) := hinv1.owedNs_perm
                  change q_col.nd.owedNs.Perm ((s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6).filterMap f)
                  rw [hq_ns, heq]; exact hop
                case nsTimesBound =>
                  intro a t ht; rw [hscol_eq]; dsimp only; rw [hc_val]
                  rcases hinv1.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
                  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                    by_cases hjp : j = pl.val
                    · subst hjp; rw [hnb_el] at hnl hnba
                      obtain ⟨u', hu', hle'⟩ := whenMax_ge_right s1.nd.ns_unheld nb_p.ns_spaced_from l hnl
                      refine Or.inr ⟨?_, u', hu', by omega⟩
                      rw [← hnba]
                      exact uncached_of_replaced (cache_len_8 _) hnb_p_get hnb_nz hinv1.cache_nodup
                        (fun h => by simp [nd.NO_NEIGHBOUR6] at h)
                    · left; refine ⟨s1.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
                      have hms : (s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6)[j]'(by rw [List.length_set]; exact hj) = s1.nd.cache.val[j]'hj :=
                        List.getElem_set_ne (Ne.symm hjp) _
                      exact hms ▸ List.getElem_mem (by rw [List.length_set]; exact hj)
                  · obtain ⟨u', hu', hle'⟩ := whenMax_ge_left s1.nd.ns_unheld nb_p.ns_spaced_from u hu
                    exact Or.inr ⟨uncached_set hnc (fun h => by simp [nd.NO_NEIGHBOUR6] at h), u', hu', by omega⟩
                case nsUnheldLe =>
                  intro u hu; rw [hscol_eq] at hu ⊢; dsimp only at hu ⊢
                  exact whenMax_le_bound s1.nd.ns_unheld nb_p.ns_spaced_from s1.now.val hinv1.ns_unheld_le
                    hnb_cf.spaced_le u hu
                case cacheSpacedLeSince =>
                  intro nb hnb hnbz l hl; rw [hscol_eq] at hnb; dsimp only at hnb; rw [hc_val] at hnb
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                  by_cases hjp : j = pl.val
                  · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                  · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hl ⊢
                    exact hinv1.cache_spaced_le_since _ (List.getElem_mem (by simpa using hj)) hnbz l hl
                case dueBoundFld =>
                  obtain ⟨d1, d2, d3, d4⟩ := hinv1.due_bound
                  refine ⟨by rw [hscol_eq]; exact d1, by rw [hscol_eq]; exact d2, ?_, by rw [hscol_eq]; exact d4⟩
                  intro nb hnb hnbz; rw [hscol_eq] at hnb ⊢; dsimp only at hnb ⊢; rw [hc_val] at hnb
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                  by_cases hjp : j = pl.val
                  · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                  · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
                    obtain ⟨da, db⟩ := d3 _ (List.getElem_mem (by simpa using hj)) hnbz
                    exact ⟨da, db⟩))
        have hcol_credit : s_col.owed_up_len.val < 32 := by rw [hscol_eq]; dsimp only; rw [hup0]; simp
        have hno_col : ∀ nb ∈ s_col.nd.cache.val, nb.address ≠ address := by
          intro nb hnb ha
          rw [hscol_eq] at hnb; dsimp only at hnb; rw [hc_val] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
          by_cases hjp : j = pl.val
          · subst hjp; rw [List.getElem_set_self] at ha
            exact haddr_nz (by rw [← ha]; simp [nd.NO_NEIGHBOUR6])
          · rw [List.getElem_set_ne (Ne.symm hjp)] at ha
            exact hinv1.cache_nodup j pl.val hj8 hpl8_nat hjp _ nb_p
              (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)) hnb_p_get
              (by rw [ha]; exact haddr_nz) hnb_nz (ha.trans hnb_p_addr.symm)
        obtain ⟨s', es_ins, q', hins_exec, hruns_ins, hsil_ins, hs'_now, hs'_own, hs'_own_len, _, hs'_ow, hs'_ost, hs'_olen, hcache_other, hcache_a, _, ⟨insAddresses, insNeighbours, insKeep, insArpDue, insDueLe, insDueLt, insRs, insShape, insEvents⟩, hinv'⟩ :=
          resolve6_insert_helper hinv_col address haddr_nz haddr_ne1 haddr_nm hno_col hcol_credit (by rw [hscol_eq]; exact exhausted)
        have hscol_now : s_col.now = s.now := by rw [hscol_eq]
        have hscol_ow : s_col.owed = s.owed ∧ s_col.owed_start = s.owed_start ∧ s_col.owed_len = s.owed_len := by
          rw [hscol_eq]; exact ⟨rfl, rfl, rfl⟩
        obtain ⟨colAddresses, colNeighbours, colKeep, colArpDue, colOwn, colOwnLen, colDue⟩ : s_col.addresses_len = s.addresses_len ∧ s_col.neighbours = s.neighbours ∧
            s_col.keep_ms = s.keep_ms ∧ s_col.arp_due = s.arp_due ∧
            s_col.nd.own = s.nd.own ∧ s_col.nd.own_len = s.nd.own_len ∧ s_col.due = s.due := by
          rw [hscol_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hlisted_c : nd.Nd.is_router Mem s_col.nd address = ok (q_col.nd.routers (ip6Of address)).isSome :=
          is_router_iff hinv_col address
        obtain ⟨ac_c, hac_c, hac_c_v⟩ := active_count_spec s_col.nd
        have hac_c_eq : ac_c = ac := UScalar.eq_of_val_eq (by rw [hac_c_v.1, hac_v.1, hscol_eq]; dsimp only; exact hact_col)
        rw [hac_c_eq] at hac_c
        have hnot_ge : ¬ (ac1 ≥ 8#usize) := fun h => by have : ac1.val ≥ 8 := h; omega
        have unlisted : q_col.nd.routers (ip6Of address) = none :=
          router_none_of_due_max hinv1 hdue_max (ip6Of address)
        have hguard_f : (decide (¬ (q_col.nd.routers (ip6Of address)).isSome = true) && decide (ac1 ≥ 8#usize)) = false := by
          simp [unlisted, hnot_ge]
        have hscol_rs : RsFieldsUnchangedOrCleared s s_col := {
          solicitations := by rw [hscol_eq]
          enabled_at := by rw [hscol_eq]
          rs_delay := by rw [hscol_eq]
          last_rs := by rw [hscol_eq]
          solicit_at := Or.inl (by rw [hscol_eq]) }
        refine ⟨s', .collect s1.now.val (ip6Of address) :: es_ins, q', { run := ?_,
                                                                         runs := runs_append (runs_single_step hstep_col) hruns_ins,
                                                                         silent := fun e he => (List.mem_cons.mp he).elim
                                                                             (fun h1 => h1 ▸ hs1_now ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩) (fun h2 => hscol_now ▸ hsil_ins e h2),
                                                                         now_eq := hs'_now.trans hscol_now,
                                                                         owed_eq := hs'_ow.trans hscol_ow.1,
                                                                         owed_start_eq := hs'_ost.trans hscol_ow.2.1,
                                                                         owed_len_eq := hs'_olen.trans hscol_ow.2.2,
                                                                         cache_incomplete := fun (h : q.nd.cache (ip6Of address) = none) => absurd (hq1_cache_a.symm.trans h) (Option.some_ne_none _),
                                                                         fields_kept := ⟨insAddresses.trans colAddresses, insNeighbours.trans colNeighbours,
                                                                             insKeep.trans colKeep,
                                                                             insArpDue.trans colArpDue,
                                                                             hs'_own.trans colOwn, hs'_own_len.trans colOwnLen,
                                                                             rsFieldsUnchangedOrCleared_trans hscol_rs insRs,
                                                                             by have hle := insDueLe; rw [colDue] at hle; exact hle,
                                                                             fun hmax => by
                                                                               exfalso
                                                                               have hlt := insDueLt
                                                                               rw [hmax, u64_max_val] at hlt; exact Nat.lt_irrefl _ hlt,
                                                                             by rw [insShape, hscol_eq],
                                                                             fun hass e he => (List.mem_cons.mp he).elim (fun h => Or.inl ⟨ip6Of address, h⟩) fun h =>
                                                                               insEvents (by simpa [q_col, q1, _root_.Link.Calls.NdState.assigned, _root_.Link.Calls.NdState.setEntry] using hass) e h⟩,
                                                                         inv := hinv',
                                                                         fresh := ?_ }⟩
        · change discovery.Link.resolve6_now Mem s1 s1.now address = ok s'
          unfold discovery.Link.resolve6_now
          rw [hmcast, Std.bind_ok]; simp only [serialRead1, Bool.false_or, hcond_f, Bool.false_eq_true, ↓reduceIte,
            hpl, cache_len_eq, ite_eq_left hpl8, array_as_ref_eq, hen0, hrc_st, hac, hac1, Std.bind_ok]
          have hd_due : decide (s1.due = core.num.U64.MAX) = true := decide_eq_true hdue_max
          have hd_up : decide (s1.owed_up_len = 0#usize) = true := decide_eq_true hup0
          have hd_ac : decide (ac1 < 8#usize) = true := decide_eq_true hac1_lt8
          simp only [hd_due, hd_up, hd_ac, Bool.true_and, ↓reduceIte, credit, hs2_note, Std.bind_ok,
            array_as_mut_eq, uncurry_apply_pair, hsl2]
          change (do
            let listed ← nd.Nd.is_router Mem s_col.nd address
            let i4 ← nd.Nd.active_count Mem s_col.nd
            let i5 ← i4 + 1#usize
            if (¬ listed) && (i5 >= 8#usize) then ok s_col
            else do
              let claim ← discovery.Link.claim_of Mem s_col address nd.Solicit.Multicast
              let i7 ← nd.Nd.victim Mem s_col.nd claim
              if i7 = 8#usize then ok s_col
              else do
                let router ← if listed then ok nd.IsRouter.Yes else ok nd.IsRouter.No
                let (after1, actions) ← nd.nud_step none (nd.Event.Send router)
                discovery.Link.apply6 Mem s_col s1.now address after1 actions discovery.Confirmed.No) = ok s'
          rw [hlisted_c, Std.bind_ok, hac_c, Std.bind_ok, hac1, Std.bind_ok]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hguard_f]; decide)), ← hs1_now, ← hscol_now]
          exact hins_exec
        · intro nb hnb hnbz
          by_cases hna : nb.address = address
          · exact Or.inr ((hcache_a nb hnb hna).2.1.trans hscol_now)
          · have hmem_col := hcache_other nb hnb hnbz hna
            rw [hscol_eq] at hmem_col; dsimp only at hmem_col; rw [hc_val] at hmem_col
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem_col
            by_cases hjp : j = pl.val
            · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
            · rw [List.getElem_set_ne (Ne.symm hjp)]
              exact Or.inl (List.getElem_mem (by simpa using hj))
      · -- `place < 8`, not eligible for stale eviction: return `s`
        have hcond_col_f : ((((match nb_p.entry.reach with | .Stale => true | _ => false) &&
            decide (s1.due = core.num.U64.MAX)) && decide (s1.owed_up_len = 0#usize)) && decide (ac1 < 8#usize)) = false := by
          cases hrc : nb_p.entry.reach with
          | Incomplete | Reachable | Delay | Probe => simp
          | Stale =>
            by_cases h1 : s1.due = core.num.U64.MAX
            · by_cases h2 : s1.owed_up_len = 0#usize
              · have h3 : ¬ (ac1 < 8#usize) := fun h => hcol_cond ⟨hrc, h1, h2, h⟩
                have hd3 : decide (ac1 < 8#usize) = false := decide_eq_false h3
                simp only [h1, h2, decide_true, Bool.true_and, hd3, Bool.and_false]
              · have hd2 : decide (s1.owed_up_len = 0#usize) = false := decide_eq_false h2
                simp only [h1, decide_true, Bool.true_and, hd2, Bool.and_false, Bool.false_and]
            · have hd1 : decide (s1.due = core.num.U64.MAX) = false := decide_eq_false h1
              simp only [hd1, Bool.true_and, Bool.false_and]
        refine ⟨s, [], q, { run := ?_,
                            runs := .nil rfl,
                            silent := by simp,
                            now_eq := rfl,
                            owed_eq := rfl,
                            owed_start_eq := rfl,
                            owed_len_eq := rfl,
                            cache_incomplete := fun h => by rw [h]; rfl,
                            fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _, fun _ => ⟨rfl, fun _ _ _ _ _ _ =>
                                ⟨nb_p, List.mem_of_getElem? hnb_p_get, hnb_p_addr ▸ haddr_nz, hnb_p_addr⟩⟩, rfl, by simp⟩,
                            inv := inv,
                            fresh := fun _ h _ => Or.inl h }⟩
        change discovery.Link.resolve6_now Mem s1 s1.now address = ok s1
        unfold discovery.Link.resolve6_now
        rw [hmcast, Std.bind_ok]; simp only [serialRead1, Bool.false_or, hcond_f, Bool.false_eq_true, ↓reduceIte,
          hpl, cache_len_eq, ite_eq_left hpl8, array_as_ref_eq, hen0, hac, hac1, Std.bind_ok]
        cases hrc : nb_p.entry.reach <;> simp only [hrc, Std.bind_ok] at hcond_col_f ⊢ <;>
          simp only [hcond_col_f, Bool.false_eq_true, ↓reduceIte]
    · -- `¬ (pl < 8)`: cache miss (`q.nd.cache (ip6Of address) = none`)
      have hpl_eq8 : pl.val = 8 := by have : ¬ (pl.val < 8) := hpl8; omega
      have hno1 : ∀ nb ∈ s1.nd.cache.val, nb.address ≠ address := by
        intro nb hnb ha
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        exact hpl_ne haddr_nz j (by rw [cache_len_8] at hj; omega) _ (List.getElem?_eq_getElem hj) ha
      have hq1_none : q1.nd.cache (ip6Of address) = none := cache_none_of_absent hinv1 address hno1
      obtain ⟨asrc, hasrc, _, hasrc_z⟩ := assigned_source_spec s1.nd hinv1.own_len_le (fun i hi o ho => (hinv1.own_nonzero i hi o ho).1)
      by_cases has0 : asrc = 0#u128
      · refine ⟨s, [], q, { run := ?_,
                            runs := .nil rfl,
                            silent := by simp,
                            now_eq := rfl,
                            owed_eq := rfl,
                            owed_start_eq := rfl,
                            owed_len_eq := rfl,
                            cache_incomplete := fun h => by rw [h]; rfl,
                            fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _, fun _ => ⟨rfl, fun _ _ _ _ _ ⟨o, ho, hasg⟩ =>
                                absurd hasg (hasrc_z has0 o ho)⟩, rfl, by simp⟩,
                            inv := inv,
                            fresh := fun _ h _ => Or.inl h }⟩
        change discovery.Link.resolve6_now Mem s1 s1.now address = ok s1
        unfold discovery.Link.resolve6_now
        rw [hmcast, Std.bind_ok]; simp only [serialRead1, Bool.false_or, hcond_f, Bool.false_eq_true, ↓reduceIte,
          hpl, cache_len_eq, ite_eq_right hpl8, hasrc, ite_eq_left has0, Std.bind_ok]
      · obtain ⟨granted, credit⟩ : ∃ granted, Link.has_resolution_credit Mem s1 true = ok granted :=
          ⟨_, has_resolution_credit_spec s1 true hinv1.owed_up_len_le⟩
        cases granted
        case' false =>
          refine ⟨s, [], q, { run := ?_,
                              runs := .nil rfl,
                              silent := by simp,
                              now_eq := rfl,
                              owed_eq := rfl,
                              owed_start_eq := rfl,
                              owed_len_eq := rfl,
                              cache_incomplete := fun h => by rw [h]; rfl,
                              fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _,
                                  fun max => ⟨rfl, fun quiet _ _ _ _ _ => ?_⟩, rfl, by simp⟩,
                              inv := inv,
                              fresh := fun _ h _ => Or.inl h }⟩
          · change discovery.Link.resolve6_now Mem s1 s1.now address = ok s1
            unfold discovery.Link.resolve6_now
            rw [hmcast, Std.bind_ok]
            simp only [serialRead1, Bool.false_or, hcond_f, Bool.false_eq_true, ↓reduceIte, hpl, cache_len_eq, ite_eq_right hpl8,
              hasrc, ite_eq_right has0, Std.bind_ok, credit]
          · have active := activeCount_zero_of_due_max inv max
            have pending : pendingNdCount s = 0 := by
              have le : pendingNdCount s ≤ activeCount s.nd.cache.val := by
                apply List.countP_mono_left
                intro n _ hn
                cases hfailed : n.failed <;> cases hreach : n.entry.reach <;>
                  simp_all [isPendingNd]
              omega
            have arp := pending_arp_count_le s
            have granted : Link.has_resolution_credit Mem s1 true = ok true := by
              dsimp only [s1]
              rw [has_resolution_credit_spec s true hinv1.owed_up_len_le, ok.injEq, decide_eq_true_eq]
              rw [pending, quiet]
              exact ⟨by simp; omega, by simp; omega⟩
            rw [granted, ok.injEq] at credit
            contradiction
        have hcredit_lt32 : s1.owed_up_len.val < 32 := by
          have h := credit
          rw [has_resolution_credit_spec s1 true hinv1.owed_up_len_le, ok.injEq, decide_eq_true_eq] at h
          have := h.2
          omega
        have hlisted : nd.Nd.is_router Mem s1.nd address = ok (q1.nd.routers (ip6Of address)).isSome :=
          is_router_iff hinv1 address
        obtain ⟨ac, hac, hac_v⟩ := active_count_spec s1.nd
        have hac_le8 : ac.val ≤ 8 := by rw [hac_v.1]; exact hinv1.active_count_le
        obtain ⟨ac1, hac1, hac1_v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
        have hac1_val : ac1.val = ac.val + 1 := by simpa using hac1_v
        by_cases hguard : (decide (¬ (q1.nd.routers (ip6Of address)).isSome = true) && decide (ac1 ≥ 8#usize)) = true
        · have hge : ac1 ≥ 8#usize := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
            exact hguard.2
          refine ⟨s, [], q, { run := ?_,
                              runs := .nil rfl,
                              silent := by simp,
                              now_eq := rfl,
                              owed_eq := rfl,
                              owed_start_eq := rfl,
                              owed_len_eq := rfl,
                              cache_incomplete := fun h => by rw [h]; rfl,
                              fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _, fun hmax => by
                                  exfalso
                                  have hz := activeCount_zero_of_due_max inv hmax
                                  have : ac1.val ≥ 8 := hge
                                  have : ac.val = 0 := by rw [hac_v.1]; exact hz
                                  omega, rfl, by simp⟩,
                              inv := inv,
                              fresh := fun _ h _ => Or.inl h }⟩
          change discovery.Link.resolve6_now Mem s1 s1.now address = ok s1
          unfold discovery.Link.resolve6_now
          rw [hmcast, Std.bind_ok]; simp only [serialRead1, Bool.false_or, hcond_f, Bool.false_eq_true, ↓reduceIte,
            hpl, cache_len_eq, ite_eq_right hpl8, hasrc, ite_eq_right has0, credit, hlisted, hac, hac1, Std.bind_ok]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hguard)]
        · obtain ⟨s', es_ins, q', hins_exec, hruns_ins, hsil_ins, hs'_now, hs'_own, hs'_own_len, _, hs'_ow, hs'_ost, hs'_olen, hcache_other, hcache_a, _, ⟨insAddresses, insNeighbours, insKeep, insArpDue, insDueLe, insDueLt, insRs, insShape, insEvents⟩, hinv'⟩ :=
            resolve6_insert_helper hinv1 address haddr_nz haddr_ne1 haddr_nm hno1 hcredit_lt32 exhausted
          have hinc_q' : (q'.nd.cache (ip6Of address)).all (·.reach == .incomplete) = true := by
            rw [hinv'.cache_eq]
            cases hfd : s'.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of address)) with
            | none => rfl
            | some nb' =>
              have hp := List.find?_some hfd
              simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
              have hrc := (hcache_a nb' (List.mem_of_find?_eq_some hfd) (ip6Of_inj hp.2)).1
              simp only [Option.bind_some]
              split
              · rfl
              · simp [readEntry, readReach, hrc]
          refine ⟨s', es_ins, q', { run := ?_,
                                    runs := hruns_ins,
                                    silent := hsil_ins,
                                    now_eq := hs'_now,
                                    owed_eq := hs'_ow,
                                    owed_start_eq := hs'_ost,
                                    owed_len_eq := hs'_olen,
                                    cache_incomplete := fun _ => hinc_q',
                                    fields_kept := ⟨insAddresses, insNeighbours, insKeep, insArpDue,
                                        hs'_own, hs'_own_len, insRs, insDueLe,
                                        fun hmax => by
                                          exfalso
                                          have hlt := insDueLt
                                          rw [hmax, u64_max_val] at hlt; exact Nat.lt_irrefl _ hlt,
                                        insShape, insEvents⟩,
                                    inv := hinv',
                                    fresh := ?_ }⟩
          · change discovery.Link.resolve6_now Mem s1 s1.now address = ok s'
            unfold discovery.Link.resolve6_now
            rw [hmcast, Std.bind_ok]; simp only [serialRead1, Bool.false_or, hcond_f, Bool.false_eq_true, ↓reduceIte,
              hpl, cache_len_eq, ite_eq_right hpl8, hasrc, ite_eq_right has0, credit, hlisted, hac, hac1, Std.bind_ok]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hguard)]
            exact hins_exec
          · intro nb hnb hnbz
            by_cases hna : nb.address = address
            · exact Or.inr (hcache_a nb hnb hna).2.1
            · exact Or.inl (hcache_other nb hnb hnbz hna)

end LinkLayerNdCore
