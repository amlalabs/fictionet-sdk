import LinkLayer.Lemmas.Nd.Core.Apply6.Spec
import LinkLayer.Effect.Discovery.Resolve6Now
import LinkLayer.Effect.Constants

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

/-- When no row gives way to a lookup, some row still has a timer to wait for. -/
private theorem resolve6_full_due {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {claim : nd.Claim} {v : Usize}
    (run : nd.Nd.victim Mem s.nd claim = ok v) (full : v.val = 8) : s.due.val < U64.max := by
  obtain ⟨_, victim_post⟩ := victim_spec s.nd claim
  obtain rfl := Library.ok_inj (run.symm.trans victim_post.run)
  have hv_full := victim_post.full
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

/-- What the lookup of a hop the cache has no row for does, when row `v` gives way. -/
private theorem resolve6_insert_helper {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (address : U128)
    (haddr_nz : address ≠ 0#u128) (haddr_ne1 : address ≠ 1#u128)
    (haddr_nm : address.val / 2 ^ 120 ≠ 0xff)
    (hno_cache_s : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address)
    (hcredit : s.owed_up_len.val < 32)
    (room : s.resolution_serial ≠ core.num.U64.MAX) {v : Usize}
    (hv_exec : nd.Nd.victim Mem s.nd (apply6ClaimVal s address .Multicast) = ok v)
    (hv_lt : v.val < 8) :
    ∃ s' es q',
      discovery.Link.apply6 Mem s s.now address
        (some (LinkEffect.lookupEntry (q.nd.routers (ip6Of address)).isSome))
        LinkEffect.lookupActions .No = ok s' ∧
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
  let listed : Bool := (q.nd.routers (ip6Of address)).isSome
  let router : nd.IsRouter := if listed then .Yes else .No
  let after1 : Option nd.Entry :=
    some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := router }
  let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Multicast }
  have hnone : q.nd.cache (ip6Of address) = none := cache_none_of_absent inv address hno_cache_s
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
  refine ⟨s', .resolve s.now.val (ip6Of address) :: es, q', happly,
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

/-- Full spec for `discovery.Link.resolve6_now`: it resolves `address` at `s.now` without running
the timers (so `s.owed`, `s.owed_start`, `s.owed_len` are untouched). It starts a lookup for a hop
the cache has no row for, when the interface has an address to ask from and a row gives way. -/
theorem resolve6_now_spec_full {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) :
    ∃ s' es q', Resolve6NowSpecFullPost c s q address s' es q' := by
  have stays (why : LinkEffect.Resolve6NowStays Mem s address)
      (quiet : s.due = core.num.U64.MAX → s.owed_up_len = 0#usize →
        s.resolution_serial ≠ core.num.U64.MAX →
        address ≠ 0#u128 → address ≠ 1#u128 → address.val / 2 ^ 120 ≠ 0xff →
        (∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned) →
        ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = address) :
      ∃ s' es q', Resolve6NowSpecFullPost c s q address s' es q' :=
    ⟨s, [], q, {
      run := (LinkEffect.resolve6_now_effect Mem s s.now address s).mpr (.stays why)
      runs := .nil rfl
      silent := by simp
      now_eq := rfl
      owed_eq := rfl
      owed_start_eq := rfl
      owed_len_eq := rfl
      cache_incomplete := fun h => by rw [h]; rfl
      fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s,
        le_refl _, fun max => ⟨rfl, quiet max⟩, rfl, by simp⟩
      inv := inv
      fresh := fun _ h _ => Or.inl h }⟩
  have hmcast := (is_multicast_spec address).1
  by_cases exhausted : s.resolution_serial = core.num.U64.MAX
  · exact stays (.unaskable hmcast (.inl exhausted)) (fun _ _ room => (room exhausted).elim)
  by_cases haddr_nz : address = 0#u128
  · exact stays (.unaskable hmcast (.inr (.inl haddr_nz))) (fun _ _ _ h => (h haddr_nz).elim)
  by_cases haddr_ne1 : address = 1#u128
  · exact stays (.unaskable hmcast (.inr (.inr (.inl haddr_ne1))))
      (fun _ _ _ _ h => (h haddr_ne1).elim)
  by_cases haddr_nm : address.val / 2 ^ 120 = 0xff
  · exact stays (.unaskable hmcast (.inr (.inr (.inr (decide_eq_true haddr_nm)))))
      (fun _ _ _ _ _ h => (h haddr_nm).elim)
  have unicast : nd.is_multicast address = ok false := by rw [hmcast, decide_eq_false haddr_nm]
  obtain ⟨pl, place_post⟩ := place_spec s.nd address
  by_cases hpl8 : pl < 8#usize
  · obtain ⟨_, nb, hnb, hnb_a⟩ := place_post.found hpl8
    exact stays (.held unicast place_post.run (cache_len_eq _) hpl8)
      (fun _ _ _ _ _ _ _ => ⟨nb, List.mem_of_getElem? hnb, hnb_a ▸ haddr_nz, hnb_a⟩)
  have hno : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address := by
    intro nb hnb ha
    have hpl_ge : ¬ pl.val < 8 := hpl8
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    exact place_post.no_dup haddr_nz j (by rw [cache_len_8] at hj; omega) _
      (List.getElem?_eq_getElem hj) ha
  have wanted : LinkEffect.Resolve6Wanted Mem s address 8#usize :=
    ⟨exhausted, haddr_nz, haddr_ne1, unicast, cache_len_eq _, pl, place_post.run, hpl8⟩
  obtain ⟨asrc, hasrc, _, hasrc_z⟩ := assigned_source_spec s.nd inv.own_len_le
    (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
  by_cases has0 : asrc = 0#u128
  · exact stays (.noSource wanted (has0 ▸ hasrc))
      (fun _ _ _ _ _ _ ⟨o, ho, hasg⟩ => absurd hasg (hasrc_z has0 o ho))
  have credit := has_resolution_credit_spec s true inv.owed_up_len_le
  obtain ⟨granted, credit_run⟩ : ∃ granted, Link.has_resolution_credit Mem s true = ok granted :=
    ⟨_, credit⟩
  cases granted with
  | false =>
    refine stays (.noCredit wanted hasrc has0 credit_run) (fun max quiet => ?_)
    have active := activeCount_zero_of_due_max inv max
    have pending : pendingNdCount s = 0 := by
      have le : pendingNdCount s ≤ activeCount s.nd.cache.val := by
        apply List.countP_mono_left
        intro n _ hn
        cases hfailed : n.failed <;> cases hreach : n.entry.reach <;>
          simp_all [isPendingNd]
      omega
    have arp := pending_arp_count_le s
    rw [credit, ok.injEq, decide_eq_false_iff_not] at credit_run
    refine (credit_run ?_).elim
    rw [pending, quiet]
    exact ⟨by simp; omega, by simp; omega⟩
  | true =>
    have hcredit : s.owed_up_len.val < 32 := by
      rw [credit, ok.injEq, decide_eq_true_eq] at credit_run
      have := credit_run.2
      omega
    have allowed : LinkEffect.Resolve6Allowed Mem s address 8#usize
        (q.nd.routers (ip6Of address)).isSome :=
      ⟨wanted, ⟨asrc, hasrc, has0⟩, credit_run, is_router_iff inv address⟩
    obtain ⟨ac, count, hac_v⟩ := active_count_spec s.nd
    have hac_le8 : ac.val ≤ 8 := by rw [hac_v.1]; exact inv.active_count_le
    obtain ⟨ac1, step, hac1_v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
    have hac1_val : ac1.val = ac.val + 1 := by simpa using hac1_v
    by_cases crowd : (q.nd.routers (ip6Of address)).isSome = false ∧ ac1 ≥ 8#usize
    · rw [crowd.1] at allowed
      refine stays (.crowded allowed count step crowd.2) (fun hmax => ?_)
      have := activeCount_zero_of_due_max inv hmax
      have : ac1.val ≥ 8 := crowd.2
      have := hac_v.1
      omega
    obtain ⟨v, victim_post⟩ := victim_spec s.nd (apply6ClaimVal s address .Multicast)
    have victim := victim_post.run
    by_cases full : v = 8#usize
    · refine stays (.full allowed count step crowd (claim_of_spec s address .Multicast)
        (full ▸ victim)) (fun hmax => ?_)
      have := resolve6_full_due inv victim (by rw [full]; rfl)
      rw [hmax, u64_max_val] at this
      exact (Nat.lt_irrefl _ this).elim
    have hv_lt : v.val < 8 := by
      have := victim_post.idx_le
      have : v.val ≠ 8 := fun h => full (UScalar.eq_of_val_eq h)
      omega
    obtain ⟨s', es, q', run, runs, silent, now_eq, own_eq, own_len_eq, _, owed_eq, owed_start_eq,
      owed_len_eq, others, target, _, ⟨addresses_eq, neighbours_eq, keep_eq, arp_due_eq, due_le,
      due_lt, rs_kept, shape, events⟩, inv'⟩ :=
      resolve6_insert_helper inv address haddr_nz haddr_ne1 haddr_nm hno hcredit exhausted victim hv_lt
    refine ⟨s', es, q', {
      run := (LinkEffect.resolve6_now_effect Mem s s.now address s').mpr
        (.asks allowed count step crowd (claim_of_spec s address .Multicast) victim full run)
      runs := runs
      silent := silent
      now_eq := now_eq
      owed_eq := owed_eq
      owed_start_eq := owed_start_eq
      owed_len_eq := owed_len_eq
      cache_incomplete := fun _ => ?_
      fields_kept := ⟨addresses_eq, neighbours_eq, keep_eq, arp_due_eq, own_eq, own_len_eq, rs_kept,
        due_le, fun hmax => ?_, shape, events⟩
      inv := inv'
      fresh := fun nb hnb hnbz => ?_ }⟩
    · rw [inv'.cache_eq]
      cases hfd : s'.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of address)) with
      | none => rfl
      | some nb' =>
        have hp := List.find?_some hfd
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
        have hrc := (target nb' (List.mem_of_find?_eq_some hfd) (ip6Of_inj hp.2)).1
        simp only [Option.bind_some]
        split
        · rfl
        · simp [readEntry, readReach, hrc]
    · rw [hmax, u64_max_val] at due_lt
      exact (Nat.lt_irrefl _ due_lt).elim
    · by_cases hna : nb.address = address
      · exact Or.inr (target nb hnb hna).2.1
      · exact Or.inl (others nb hnb hnbz hna)

end LinkLayerNdCore
