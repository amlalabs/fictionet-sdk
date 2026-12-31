import LinkLayer.Inv.State.Awaits
import LinkLayer.Lemmas.Nd.Core.Apply6.Spec
import LinkLayer.Lemmas.OwesFailure
import LinkLayer.Effect.Discovery.Resolve6Now
import LinkLayer.Effect.Constants

/-! # Neighbor Discovery `resolve6_now` core proofs for a host's link -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-! ## Part 4B: `resolve6_now`, `resolve6`, `pull_owed`, `pull`, and `prune_owed` -/

/-- What the lookup of a hop the cache has no row for does, when row `v` gives way. -/
private theorem resolve6_insert_helper {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (address : U128)
    (haddr_nz : address ≠ 0#u128) (haddr_ne1 : address ≠ 1#u128)
    (haddr_nm : address.val / 2 ^ 120 ≠ 0xff)
    (hno_cache_s : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address)
    (hcredit : s.owed_up_len.val < s.owed_up.val.length)
    (told : ∀ silent, _root_.Link.Calls.Up.unreachable (ip6Of address).toList silent ∉ q.nd.owedUp) {v : Usize}
    (hv_exec : nd.Nd.victim lm.mem s.nd (apply6ClaimVal s address .Multicast) = ok v)
    (hv_lt : v.val < s.nd.cache.val.length) :
    ∃ s' es q',
      discovery.Link.apply6 lm.mem s s.now address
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
       s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld },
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
  have hstep_res : _root_.Link.Calls.Step c q (.resolve s.now.val (ip6Of address))
      (apply6QBase s q address after1 acts discovery.Confirmed.No m) := by
    refine LinkStep.resolve_iff.mpr ⟨m, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, ipv6_on := inv.ipv6_enabled, uncached := hnone, not_cooling := ?_, told := told, specified := Bool.eq_false_iff.mpr (fun h => haddr_nz ((isUnspecified_ip6Of_iff address).mp h)), not_loopback := Bool.eq_false_iff.mpr (fun h => haddr_ne1 ((isLoopback_ip6Of_iff address).mp h)), not_multicast := isMulticast_ip6Of_false address haddr_nm, missed := hm, next := ?_ }⟩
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
    have hcap_none : (if acts.queued = .Unreachable then some s.owed_up.val.length else none) = none := by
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
      (by simp [acts, LinkEffect.no_actions_eq])
  have hruns := hruns.resolve_right (fun refused => by
    obtain ⟨nb, present, addressEq⟩ := hpost.target_cache_exists _ rfl
      (Or.inr ⟨⟨v, hv_exec, hv_lt⟩, hcredit⟩)
    rw [refused.nativeEq] at present
    exact refused.fresh nb present addressEq)
  have howed := hpost.owed_unchanged (by simp [acts, LinkEffect.no_actions_eq]) (fun en ha => by simp [after1] at ha; subst ha; rfl)
  have hdue_lt_max : s'.due.val < U64.max := by
    obtain ⟨nb', hnb'_mem, hnb'_addr⟩ := hpost.target_cache_exists _ rfl (Or.inr ⟨⟨v, hv_exec, hv_lt⟩, hcredit⟩)
    have hnb'_nz : nb'.address ≠ 0#u128 := hnb'_addr ▸ haddr_nz
    have hlive' := hpost.target_cache_live _ rfl nb' hnb'_mem hnb'_addr
    obtain ⟨_, ha1, hnb'_en, _, _⟩ := hpost.target_cache_entry nb' hnb'_mem hnb'_addr hlive'
    simp only [after1, Option.some.injEq] at ha1; subst ha1
    have hnb'_cf := hinv'.cache_fields nb' hnb'_mem hnb'_nz
    have hdb := hinv'.due_bound.2.2.1 nb' hnb'_mem hnb'_nz
    cases hwn : nb'.want_ns with
    | Nothing =>
      have hdl := hnb'_cf.deadline_eq hlive'
      unfold cacheDeadline at hdl
      rw [hnb'_en, hwn] at hdl; dsimp only at hdl
      have hact_le : activeAt (nb'.since.val + s'.nd.retrans_ms.val) ≤ U64.max - 1 := Nat.min_le_right _ _
      have := hdb.1; have := u64_max_nat; omega
    | Multicast | Unicast =>
      have hdb2 := hdb.2 (by simp [hwn])
      refine Nat.lt_of_le_of_ne (by clear * -; scalar_tac) fun idle => ?_
      rw [nsDueAt_sends (hinv'.sends_of_no_timer (UScalar.eq_of_val_eq (idle.trans u64_max_val.symm)))] at hdb2
      have hact_le : activeAt (whenReady nb'.ns_spaced_from s'.nd.retrans_ms.val) ≤ U64.max - 1 := Nat.min_le_right _ _
      have := u64_max_nat; omega
  have hno_mut := hpost.routers_kept (by simp [acts, LinkEffect.no_actions_eq]) (by simp [acts, LinkEffect.no_actions_eq])
  have hs'_struct : s' = { s with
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
      fun _ e he => (List.mem_cons.mp he).elim (fun h => Or.inr (Or.inr h)) fun h =>
        (hinc_ev _ rfl rfl e h).imp_right Or.inl⟩, hinv'⟩
  intro nb' hnb' hna
  obtain ⟨en, ha1, hen, hcases, hwant⟩ := hpost.target_cache_entry nb' hnb' hna (hpost.target_cache_live _ rfl nb' hnb' hna)
  simp only [after1, Option.some.injEq] at ha1; subst ha1
  have hsn : nb'.since = s.now := by
    rcases hcases with ⟨nb, hnb_s, hnb_a, _⟩ | hsn
    · exact absurd hnb_a (hno_cache_s nb hnb_s)
    · exact hsn
  exact ⟨by rw [hen], hsn, fun hass => hwant hass (by simp [acts])⟩

/-- What `resolve6_now_spec_full` gives about `s'`, `es`, `q'`. -/
structure Resolve6NowSpecFullPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (address : U128) (s' : lm.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.resolve6_now lm.mem s s.now address = ok s'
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
           address ≠ 0#u128 → address ≠ 1#u128 → address.val / 2 ^ 120 ≠ 0xff →
           (∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned ∧ o.anycast = false) →
           ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = address)) ∧
       s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld },
                     owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due } ∧
       ((∃ a, q.nd.assigned a = true) → ∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨
         (∃ cl a, e = .evict s.now.val cl a) ∨ e = .resolve s.now.val (ip6Of address)))
  inv : StateInv c s' q'
  fresh : (∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 → nb ∈ s.nd.cache.val ∨ nb.since = s.now)

/-- Full spec for `discovery.Link.resolve6_now`: it resolves `address` at `s.now` without running
the timers (so `s.owed`, `s.owed_start`, `s.owed_len` are untouched). It starts a lookup for a hop
the cache has no row for, when the interface has an address to ask from and a row gives way. -/
theorem resolve6_now_spec_full {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) :
    ∃ s' es q', Resolve6NowSpecFullPost c s q address s' es q' := by
  have stays (why : LinkEffect.Resolve6NowStays lm.mem s address)
      (quiet : s.due = core.num.U64.MAX → s.owed_up_len = 0#usize →
        address ≠ 0#u128 → address ≠ 1#u128 → address.val / 2 ^ 120 ≠ 0xff →
        (∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned ∧ o.anycast = false) →
        ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = address) :
      ∃ s' es q', Resolve6NowSpecFullPost c s q address s' es q' :=
    ⟨s, [], q, {
      run := (LinkEffect.resolve6_now_effect lm.mem s s.now address s).mpr (.stays why)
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
  by_cases haddr_nz : address = 0#u128
  · exact stays (.unaskable hmcast (.inl haddr_nz)) (fun _ _ h => (h haddr_nz).elim)
  by_cases haddr_ne1 : address = 1#u128
  · exact stays (.unaskable hmcast (.inr (.inl haddr_ne1)))
      (fun _ _ _ h => (h haddr_ne1).elim)
  by_cases haddr_nm : address.val / 2 ^ 120 = 0xff
  · exact stays (.unaskable hmcast (.inr (.inr (decide_eq_true haddr_nm))))
      (fun _ _ _ _ h => (h haddr_nm).elim)
  have unicast : nd.is_multicast address = ok false := by rw [hmcast, decide_eq_false haddr_nm]
  obtain ⟨pl, place_post⟩ := place_spec s.nd address
  by_cases hpl8 : pl < s.nd.cache.to_slice.len
  · obtain ⟨_, nb, hnb, hnb_a⟩ := place_post.found (by simpa using hpl8)
    exact stays (.held unicast place_post.run (cache_len_eq _) hpl8)
      (fun _ _ _ _ _ _ => ⟨nb, List.mem_of_getElem? hnb, hnb_a ▸ haddr_nz, hnb_a⟩)
  have hno : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address := by
    intro nb hnb ha
    have hpl_ge : ¬ pl.val < s.nd.cache.val.length := by simpa using hpl8
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    exact place_post.no_dup haddr_nz j (by omega) _
      (List.getElem?_eq_getElem hj) ha
  obtain ⟨owes, told_run, owes_iff⟩ := LinkLayerOwesFailure.owes_failure6 inv address
  cases owes with
  | true =>
    exact stays (.owed haddr_nz haddr_ne1 unicast place_post.run (cache_len_eq _) hpl8 told_run)
      (fun _ quiet => absurd (LinkLayerOwesFailure.owes_failure_waits told_run) (by simp [quiet]))
  | false =>
  have wanted : LinkEffect.Resolve6Wanted lm.mem s address s.nd.cache.to_slice.len :=
    ⟨haddr_nz, haddr_ne1, unicast, cache_len_eq _, ⟨pl, place_post.run, hpl8⟩, told_run⟩
  obtain ⟨asrc, hasrc, _, hasrc_z⟩ := assigned_source_spec s.nd inv.own_len_le
    (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
  by_cases has0 : asrc = 0#u128
  · exact stays (.noSource wanted (has0 ▸ hasrc))
      (fun _ _ _ _ _ ⟨o, ho, hasg, huni⟩ => absurd ⟨hasg, huni⟩ (hasrc_z has0 o ho))
  have credit := has_resolution_credit_spec s true inv.owed_up_len_le inv.notice_places.room
  obtain ⟨granted, credit_run⟩ : ∃ granted, Link.has_resolution_credit lm.mem s true = ok granted :=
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
    have some6 := inv.notice_places.room.neighbour6
    have most := inv.notice_places.room.lookups
    rw [credit, ok.injEq, decide_eq_false_iff_not] at credit_run
    refine (credit_run ?_).elim
    rw [pending, quiet]
    simp
    omega
  | true =>
    have hcredit : s.owed_up_len.val < s.owed_up.val.length := by
      rw [credit, ok.injEq, decide_eq_true_eq] at credit_run
      omega
    have allowed : LinkEffect.Resolve6Allowed lm.mem s address s.nd.cache.to_slice.len :=
      ⟨wanted, ⟨asrc, hasrc, has0⟩, credit_run⟩
    obtain ⟨v, victim_post⟩ := victim_spec s.nd (apply6ClaimVal s address .Multicast)
    have victim := victim_post.run
    by_cases full : v = s.nd.cache.to_slice.len
    · refine stays (.full allowed (claim_of_spec s address .Multicast) (full ▸ victim)) (fun hmax => ?_)
      have lookup := lookup_of_no_place inv (apply6ClaimVal_multicast s address) victim_post (by rw [full, cache_slice_len])
      exact absurd (activeCount_zero_of_due_max inv hmax) lookup.ne'
    have hv_lt : v.val < s.nd.cache.val.length := by
      have := victim_post.idx_le
      have : v.val ≠ s.nd.cache.val.length := fun h => full (UScalar.eq_of_val_eq (h.trans (cache_slice_len _).symm))
      omega
    obtain ⟨s', es, q', run, runs, silent, now_eq, own_eq, own_len_eq, _, owed_eq, owed_start_eq,
      owed_len_eq, others, target, _, ⟨addresses_eq, neighbours_eq, keep_eq, arp_due_eq, due_le,
      due_lt, rs_kept, shape, events⟩, inv'⟩ :=
      resolve6_insert_helper inv address haddr_nz haddr_ne1 haddr_nm hno hcredit (not_exists.mp (mt owes_iff.mpr Bool.false_ne_true)) victim hv_lt
    refine ⟨s', es, q', {
      run := (LinkEffect.resolve6_now_effect lm.mem s s.now address s').mpr
        (.asks allowed (claim_of_spec s address .Multicast) victim full (is_router_iff inv address) run)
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
