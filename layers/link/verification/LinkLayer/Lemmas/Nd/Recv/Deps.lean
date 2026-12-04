import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.DropOldest
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Recv.SilentAt

/-! # Link layer Neighbor Discovery receive path

This file: `drop_oldest_unresolved_dep`, `NdRecvDeps`, `RsFieldsPreserved`, `rsFieldsPreserved_refl`, `rsFieldsPreserved_trans`, `IsRecvCleanEv`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdRecv

/-! ## Section 2: Helper-spec dependency bundle `NdRecvDeps` -/

open LinkLayerNdCore in
/-- `NdRecvDeps.drop_oldest_unresolved_spec`: `drop_oldest_unresolved` either leaves the
state alone or removes one queued Resolve advertisement for `destination`; the model side
is the matching `owedNa` element taken out, with no step (the receive path makes its own
`dropUnresolvedNa` step after it has queued the new answer). -/
theorem drop_oldest_unresolved_dep {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (dst : U128) :
    ∃ s', discovery.Link.drop_oldest_unresolved Mem s dst = ok s' ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      (s' = s ∨
        (s'.owed_len.val + 1 = s.owed_len.val ∧
          ∃ sol pre post m, q.nd.owedNa = pre ++ sol :: post ∧
            _root_.Link.Calls.missedAt c q.nd s.now.val m ∧
            _root_.Link.Nd.isUnspecified sol.ip.src = false ∧
            (q.nd.cache sol.ip.src).all (·.reach == .incomplete) = true ∧
            StateInv c s' { q with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } })) := by
  obtain ⟨s', hdrop, hs'_eq, hs'_st, -, hres0⟩ :=
    drop_oldest_unresolved_pure s dst inv.owed_start_lt inv.owed_len_le
  refine ⟨s', hdrop, hs'_eq, ?_⟩
  rcases hres0 with ⟨-, hsame⟩ | hres
  · exact Or.inl hsame
  right
  obtain ⟨off, out, hoff, htl, -, -, hsplit, hring, hs'_len⟩ : ∃ off out, off < s.owed_len.val ∧
      out.target_link = .Resolve ∧ out.destination = dst ∧
      (∀ i < off, ∀ x, (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[i]? = some x →
        pendingFor dst x = false) ∧
      ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off ++
          Owed.Nd out :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1) ∧
      ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off ++
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1) ∧
      s'.owed_len.val = s.owed_len.val - 1 := by
    exact hres
  have harps : owedArps (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
    rw [hring]; conv_rhs => rw [hsplit]
    rw [owedArps_append, owedArps_append]; simp [owedArps, List.filterMap_cons]
  have hnds_s : owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) =
      owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off) ++
        out :: owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1)) := by
    conv_lhs => rw [hsplit]
    rw [owedNds_append]; simp [owedNds, List.filterMap_cons]
  have hnds_s' : owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off) ++
        owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1)) := by
    rw [hring, owedNds_append]
  obtain ⟨dropped, live, hperm, hdrop_inv, hlive⟩ := inv.owed_nd_rel
  rw [hnds_s] at hlive
  obtain ⟨l1, sol, l2, rfl, hl1, hrel_sol, hl2⟩ := list_forall2_split_mid hlive
  have hlive' := list_forall2_append hl1 hl2
  have hsol_mem : sol ∈ q.nd.owedNa :=
    hperm.mem_iff.mpr (List.mem_append_right dropped (List.mem_append_right l1 (List.mem_cons_self ..)))
  obtain ⟨pre, post, hsplit_q⟩ := List.append_of_mem hsol_mem
  have hperm_rem : (pre ++ post).Perm (dropped ++ (l1 ++ l2)) := by
    have h1 : (sol :: (pre ++ post)).Perm q.nd.owedNa := by
      rw [hsplit_q]; exact List.perm_middle.symm
    have h2 : (sol :: (dropped ++ (l1 ++ l2))).Perm (dropped ++ (l1 ++ sol :: l2)) := by
      have ha : dropped ++ (l1 ++ sol :: l2) = (dropped ++ l1) ++ sol :: l2 := by simp [List.append_assoc]
      have hb : dropped ++ (l1 ++ l2) = (dropped ++ l1) ++ l2 := by simp [List.append_assoc]
      rw [ha, hb]; exact List.perm_middle.symm
    exact (List.perm_cons sol).mp ((h1.trans hperm).trans h2.symm)
  obtain ⟨hsrc_nu, hsrc_cache, _⟩ := ndNaRel_resolve_src hrel_sol htl
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  refine ⟨by omega, sol, pre, post, m, hsplit_q, hm, hsrc_nu, hsrc_cache, ?_⟩
  have hnd' : ∃ dropped live,
      (pre ++ post).Perm (dropped ++ live) ∧
      (∀ x ∈ dropped, m = true ∨
        ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s.now.val)) ∧
      List.Forall₂ (NdNaRel c { q with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } } s'.address)
        (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live := by
    refine ⟨dropped, l1 ++ l2, hperm_rem, fun x hx => ?_, ?_⟩
    · rcases hdrop_inv x hx with hmd | hrest
      · exact Or.inl (hm.mpr (Or.inl hmd))
      · exact Or.inr hrest
    · have haddr : s'.address = s.address := by rw [hs'_eq]
      rw [hnds_s', haddr]
      exact hlive'.imp fun {o1 o2} h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  have hsf : s'.medium = s.medium ∧ s'.address = s.address ∧ s'.addresses = s.addresses ∧
      s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧ s'.keep_ms = s.keep_ms ∧
      s'.nd = s.nd ∧ s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧
      s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now ∧ s'.due = s.due ∧
      s'.unheld_since = s.unheld_since ∧ s'.arp_due = s.arp_due := by
    rw [hs'_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact
    { hinv_m with
      medium := hsf.1.trans inv.medium
      station_hw := by rw [hsf.2.1]; exact inv.station_hw
      station_mac := by rw [hsf.2.1]; exact inv.station_mac
      station_timeout := by rw [hsf.2.2.2.2.2.1]; exact inv.station_timeout
      station_broadcasts := by rw [hs'_eq]; exact inv.station_broadcasts
      nb_arp_unresolved_wanted := by rw [hs'_eq]; exact inv.nb_arp_unresolved_wanted
      nb_arp_attempts := by rw [hs'_eq]; exact inv.nb_arp_attempts
      nb_arp_waiting := by rw [hs'_eq]; exact inv.nb_arp_waiting
      nb_arp_cooldown := by rw [hs'_eq]; exact inv.nb_arp_cooldown
      keep_ms_eq := by rw [hsf.2.2.2.2.2.1]; exact inv.keep_ms_eq
      transmits_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.transmits_eq
      dad_one := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dad_one
      loopback_s := by rw [hsf.2.2.2.2.2.2.1]; exact inv.loopback_s
      clock_eq := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.clock_eq
      addrs4_len := by rw [hsf.2.2.2.1]; exact inv.addrs4_len
      addrs4_nodup := by rw [hsf.2.2.1, hsf.2.2.2.1]; exact inv.addrs4_nodup
      addrs4_eq := by rw [hsf.2.2.1, hsf.2.2.2.1]; exact inv.addrs4_eq
      nb_nodup := by rw [hsf.2.2.2.2.1]; exact inv.nb_nodup
      nb_resolved_in_table := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_resolved_in_table
      table_in_nb := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_in_nb
      table_pro := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_pro
      asked_bound := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.asked_bound
      nb_asked_le := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_asked_le
      unheld_le := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.unheld_le
      arp_due_bound := by rw [hsf.2.2.2.1, hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv.arp_due_bound
      nb_want_unicast := by rw [hsf.2.2.2.2.1]; exact inv.nb_want_unicast
      owed_start_lt := hs'_st
      owed_len_le := by have := inv.owed_len_le; omega
      owed_arp_rel := by rw [hsf.2.1, harps]; exact inv.owed_arp_rel
      owed_nd_rel := by simpa [hsf.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1] using hnd'
      owed_up_start_lt := by rw [hsf.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_start_lt
      owed_up_len_le := by rw [hsf.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_len_le
      owed_up_eq := by rw [hsf.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_eq
      own_len_le := by rw [hsf.2.2.2.2.2.2.1]; exact inv.own_len_le
      own_nonzero := by rw [hsf.2.2.2.2.2.2.1]; exact inv.own_nonzero
      own_nodup := by rw [hsf.2.2.2.2.2.2.1]; exact inv.own_nodup
      own_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.own_eq
      dups_mem := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dups_mem
      own_dad_inv := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.own_dad_inv
      own_refused_inv := by (try rw [hsf.2.2.2.2.2.2.1]); (try rw [hsf.2.2.2.2.2.2.2.2.2.2.1]); exact inv.own_refused_inv
      active_count_lt := by rw [hsf.2.2.2.2.2.2.1]; exact inv.active_count_lt
      cache_nodup := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_nodup
      cache_nonmcast := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_nonmcast
      cache_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_eq
      cache_fields := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_fields
      cache_failed := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_failed
      nd_cooldown := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nd_cooldown
      owedNs_perm := by rw [hsf.2.2.2.2.2.2.1]; exact inv.owedNs_perm
      nsTimes_bound := by rw [hsf.2.2.2.2.2.2.1]; exact inv.nsTimes_bound
      ns_unheld_le := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.ns_unheld_le
      cache_spaced_le_since := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_spaced_le_since
      retransChangedAt_le := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.retransChangedAt_le
      routers_nodup := by rw [hsf.2.2.2.2.2.2.1]; exact inv.routers_nodup
      routers_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.routers_eq
      routers_fields := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.routers_fields
      dests_nodup := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dests_nodup
      dests_nonmcast := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dests_nonmcast
      dest_next_lt := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dest_next_lt
      dests_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dests_eq
      vars_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.vars_eq
      mtu_bounds := by rw [hsf.2.2.2.2.2.2.1]; exact inv.mtu_bounds
      retrans_bounds := by rw [hsf.2.2.2.2.2.2.1]; exact inv.retrans_bounds
      reachable_bounds := by rw [hsf.2.2.2.2.2.2.1]; exact inv.reachable_bounds
      enabled_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.enabled_eq
      enabled_inv := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.enabled_inv
      rs_len := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_len
      rs_last := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_last
      rs_solicit_at := by rw [hsf.2.2.2.2.2.2.1]; exact inv.rs_solicit_at
      due_bound := by
        obtain ⟨h1, h2, h3, h4⟩ := inv.due_bound
        exact ⟨by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact h1,
               by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact h2,
               by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact h3,
               by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact h4⟩ }


/-- Exact helper-spec bundle linking `LinkLayerNdCore` and `LinkLayerNdWire`
into `LinkLayerNdRecv`. Every field from `LinkLayerNdCore`/`LinkLayerNdWire`
matches its proved theorem signature directly. -/
structure NdRecvDeps (c : _root_.Link.Calls.Config) : Prop where
  owned_spec :
    ∀ (n : ArrayNd), n.own_len.val ≤ 4 →
      ∃ sl, nd.Nd.owned Mem n = ok sl ∧
        sl.val = n.own.val.take n.own_len.val ∧ sl.length = n.own_len.val
  own_place_spec :
    ∀ (n : ArrayNd) (addr : U128), n.own_len.val ≤ 4 →
      ∃ idx, nd.Nd.own_place Mem n addr = ok idx ∧
        idx.val ≤ n.own_len.val ∧
        (∀ j < idx.val, (n.own.val[j]?).map nd.Own.address ≠ some addr) ∧
        (idx.val < n.own_len.val → ∃ o, n.own.val[idx.val]? = some o ∧ o.address = addr)
  listens_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q → ∀ dst : U128,
        nd.Nd.listens Mem s.nd dst =
          ok (decide (_root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) (ip6Of dst)))
  entry_spec :
    ∀ (n : ArrayNd) (addr : U128),
      ∃ r, nd.Nd.entry Mem n addr = ok r ∧
        r = (n.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
          (fun nb => if nb.failed then none else some nb.entry)
  resolved_spec :
    ∀ (n : ArrayNd) (addr : U128),
      ∃ r, nd.Nd.resolved Mem n addr = ok r ∧
        r = (n.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
          (fun nb => if nb.failed then none else
            match nb.entry.reach with | .Incomplete => none | _ => some nb.entry.link)
  set_dest_pure :
    ∀ (n : ArrayNd) (dst hop : U128),
      n.dest_next.val < 8 → dst ≠ 0#u128 →
      (∀ i j, i < 8 → j < 8 → i ≠ j →
        ∀ d1 d2, n.dests.val[i]? = some d1 → n.dests.val[j]? = some d2 →
          d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination) →
      ∃ (n' : ArrayNd) (at2 : Usize), nd.Nd.set_dest Mem n dst hop = ok n' ∧
        at2.val < 8 ∧
        n' = { n with dests := n'.dests, dest_next := n'.dest_next } ∧
        n'.dest_next.val < 8 ∧
        n'.dests.val = n.dests.val.set at2.val { destination := dst, hop := hop } ∧
        (∀ j < 8, j ≠ at2.val → ∀ d, n.dests.val[j]? = some d → d.destination ≠ dst) ∧
        ((∃ d, n.dests.val[at2.val]? = some d ∧ (d.destination = dst ∨ d.destination = 0#u128)) ∨
          (∃ d, n.dests.val[at2.val]? = some d ∧ d.destination ≠ 0#u128 ∧ d.destination ≠ dst))
  owe_up_spec :
    ∀ (s : ArrayLink) (item : OwedUp),
      s.owed_up_start.val < 32 → s.owed_up_len.val < 16 →
      ∃ s', fictionet_layer_link.Link.owe_up Mem s item = ok (true, s') ∧
        s'.owed_up_start = s.owed_up_start ∧
        s'.owed_up_len.val = s.owed_up_len.val + 1 ∧
        s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
        ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32 =
          ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32 ++ [item]
  owe_up_any_spec :
    ∀ (s : ArrayLink) (item : OwedUp),
      s.owed_up_start.val < 32 → s.owed_up_len.val ≤ 32 →
      ∃ b s', fictionet_layer_link.Link.owe_up Mem s item = ok (b, s') ∧
        s'.owed_up_start = s.owed_up_start ∧
        s'.owed_up_len.val ≤ 32 ∧
        s.owed_up_len.val ≤ s'.owed_up_len.val ∧
        s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
        (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32).map readOwedUp =
          _root_.Link.Calls.pushOwedUp (some 16)
            ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
            [readOwedUp item]
  drop_oldest_unresolved_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q → ∀ (destination : U128),
      ∃ s', discovery.Link.drop_oldest_unresolved Mem s destination = ok s' ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        (s' = s ∨
          (s'.owed_len.val + 1 = s.owed_len.val ∧
            ∃ sol pre post m, q.nd.owedNa = pre ++ sol :: post ∧
              _root_.Link.Calls.missedAt c q.nd s.now.val m ∧
              _root_.Link.Nd.isUnspecified sol.ip.src = false ∧
              (q.nd.cache sol.ip.src).all (·.reach == .incomplete) = true ∧
              StateInv c s' { q with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } }))
  next_due_spec :
    ∀ (s : ArrayLink), s.nd.own_len.val ≤ 4 →
      ∃ d, discovery.Link.next_due Mem s = ok d ∧
        dueBound { s with due := d } ∧
        (d = s.nd.solicit_at ∨
          (∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ o.state = .Tentative ∧ d = o.deadline) ∨
          (∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧
            (d = n.deadline ∨ (n.want_ns ≠ .Nothing ∧
              d.val = activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val)))) ∨
          (∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ d = r.until))
  found_duplicate_spec :
    ∀ (s : ArrayLink) (at' : Usize) (o : nd.Own),
      at'.val < 4 → s.nd.own.val[at'.val]? = some o →
      s.owed_up_start.val < 32 → s.owed_up_len.val ≤ 32 →
      ∃ s', discovery.Link.found_duplicate Mem s at' = ok s' ∧
        s' = { s with
          nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
          owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
        s'.nd.own.val = s.nd.own.val.set at'.val { o with state := .Duplicate, deadline := core.num.U64.MAX } ∧
        s'.owed_up_len.val ≤ 32 ∧
        (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32).map readOwedUp =
          _root_.Link.Calls.pushOwedUp (some 16)
            ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
            [readOwedUp (OwedUp.Address (.Duplicate o.address false))]
  refresh_deadlines_spec :
    ∀ (s : ArrayLink), s.nd.own_len.val ≤ 4 →
      ∃ s', discovery.Link.refresh_deadlines Mem s = ok s' ∧
        s' = { s with nd := { s.nd with own := s'.nd.own, cache := s'.nd.cache } } ∧
        (∀ j < 4, ∀ o, s.nd.own.val[j]? = some o →
          ∃ o', s'.nd.own.val[j]? = some o' ∧
            o' = { o with deadline := o'.deadline } ∧
            (j < s.nd.own_len.val ∧ o.state = .Tentative →
              o'.deadline.val = dadDeadlineVal o s.nd.retrans_ms) ∧
            (¬ (j < s.nd.own_len.val ∧ o.state = .Tentative) → o' = o)) ∧
        (∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n →
          ∃ n', s'.nd.cache.val[j]? = some n' ∧
            n' = { n with deadline := n'.deadline } ∧
            (n.address ≠ 0#u128 ∧ n.failed = false → n'.deadline.val = cacheDeadline s.nd n) ∧
            (n.address = 0#u128 ∨ n.failed = true → n' = n))
  router_lifetime_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q → ∀ (router : U128) (seconds : U16),
      router ≠ 0#u128 →
      (∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val) →
      let q_ra : _root_.Link.Calls.State :=
        if seconds = 0#u16 then
          { q with nd := { q.nd with
              routers := fun x => if x = ip6Of router then none else q.nd.routers x
              dest := if (q.nd.routers (ip6Of router)).isSome then q.nd.dest.dropRouter (ip6Of router) else q.nd.dest } }
        else
          { q with nd := { q.nd with
              routers := fun x => if x = ip6Of router then some (s.now.val + 1000 * seconds.val) else q.nd.routers x } }
      ∃ s' es q',
        discovery.Link.router_lifetime Mem s s.now router seconds = ok s' ∧
        s' = { s with
          nd := { s.nd with routers := s'.nd.routers, dests := s'.nd.dests, generation := s'.nd.generation }
          due := s'.due } ∧
        Machines.Rfc.Runs (fun x => x = q_ra) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, ∃ a, e = .collectRouter s.now.val a) ∧
        (∃ m, (q_ra.nd.missedDeadline = true → m = true) ∧
          q' = { q_ra with nd := { q_ra.nd with routers := q'.nd.routers, dest := q'.nd.dest, missedDeadline := m } }) ∧
        StateInv c s' q'
  group_link_spec :
    ∀ (g : U128), ∃ m, nd.group_link g = ok m ∧ macOf m = _root_.Link.Nd.multicastMac (ip6Of g)
  owe_nd_na_writable :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q → ∀ (out : ndwire.NdOut) (sol : _root_.Link.Calls.Solicited),
        NdNaRel c q s.address out sol →
        ndwire.writable out s.address = ok true
  apply6_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q →
      (q.nd.Overdue c s.now.val → q.nd.missedDeadline = true) →
      ∀ (addr : U128) (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed),
      (after.isSome → addr ≠ 0#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff) →
      (∀ en, after = some en →
        (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) → addr ≠ 1#u128) →
      actions.queued ≠ .Unreachable →
      actions.solicit = .Nothing →
      (∀ en, after = some en →
        (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
        ∃ nb ∈ s.nd.cache.val, nb.address = addr ∧ nb.failed = false ∧ nb.entry.reach = en.reach) →
      (∀ en, after = some en → (∀ nb ∈ s.nd.cache.val, nb.address ≠ addr) → actions = nd.NO_ACTIONS) →
      let confBool : Bool := (match confirmed with | .Yes => true | .No => false) &&
        after.any (fun e => match e.reach with | .Reachable => true | _ => false)
      let q_app : _root_.Link.Calls.State :=
        { q with nd :=
            ((q.nd.setObservedEntry s.now.val (ip6Of addr) (after.map readEntry) confBool).act
              (ip6Of addr) (readActions actions)) }
      ∃ s' es q',
        discovery.Link.apply6 Mem s s.now addr after actions confirmed = ok s' ∧
        s' = { s with
          nd := { s.nd with
            cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
            generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
          owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len,
          owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due } ∧
        (actions = nd.NO_ACTIONS →
          s'.nd.routers = s.nd.routers ∧ s'.nd.dests = s.nd.dests ∧
          s'.nd.generation = s.nd.generation ∧
          s'.owed_up = s.owed_up ∧ s'.owed_up_len = s.owed_up_len ∧
          s'.owed_len.val ≤ s.owed_len.val ∧
          (TimersQuiescent s →
            (∀ en, after = some en → en.reach = .Stale ∨
              ∃ en0, (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
                (fun nb => if nb.failed then none else some nb.entry) = some en0 ∧
                en0.reach = en.reach) →
            TimersQuiescent s')) ∧
        Machines.Rfc.Runs (fun x => x = q_app) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ (∃ act, e = .nsUnsendable s.now.val (ip6Of addr) act)) ∧
        StateInv c s' q'
  resolve6_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q →
      TimersQuiescent s →
      (∃ a, q.nd.assigned a = true) →
      ∀ (addr : U128),
      (q.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true →
      ∃ s' es q',
        discovery.Link.resolve6 Mem s s.now addr = ok s' ∧
        s' = { s with
          nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld, solicit_at := s'.nd.solicit_at }
          due := s'.due } ∧
        (s'.nd.solicit_at = s.nd.solicit_at ∨ s'.nd.solicit_at = core.num.U64.MAX) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ e = .resolve s.now.val (ip6Of addr)) ∧
        (q'.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true ∧
        StateInv c s' q'
  timers_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q →
      s.due.val ≤ s.now.val →
      ∃ s' es q',
        discovery.Link.timers Mem s s.now = ok s' ∧
        s'.now = s.now ∧
        s'.nd.solicitations = s.nd.solicitations ∧
        s'.nd.enabled_at = s.nd.enabled_at ∧
        s'.nd.rs_delay = s.nd.rs_delay ∧
        s'.nd.last_rs = s.nd.last_rs ∧
        (s'.nd.solicit_at = s.nd.solicit_at ∨ s'.nd.solicit_at = core.num.U64.MAX) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
          q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val) ∧
        StateInv c s' q' ∧
        TimersQuiescent s'
  expire_anycast_owed_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q →
      ∃ s' es q',
        discovery.Link.expire_anycast_owed Mem s s.now = ok s' ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_len.val ≤ s.owed_len.val ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        q'.nd.own = q.nd.own ∧ q'.nd.cache = q.nd.cache ∧ q'.nd.routers = q.nd.routers ∧
        q'.nd.dest = q.nd.dest ∧ q'.nd.vars = q.nd.vars ∧ q'.nd.ipv6Disabled = q.nd.ipv6Disabled ∧
        (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
          q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val) ∧
        StateInv c s' q' ∧
        NoExpiredAnycast s'

/-- Preservation of the 5 Router Solicitation fields needed by `SolicitAtInv`. -/
def RsFieldsPreserved (s s' : ArrayLink) : Prop :=
  s'.nd.solicitations = s.nd.solicitations ∧
  s'.nd.enabled_at = s.nd.enabled_at ∧
  s'.nd.rs_delay = s.nd.rs_delay ∧
  s'.nd.last_rs = s.nd.last_rs ∧
  (s'.nd.solicit_at = s.nd.solicit_at ∨ s'.nd.solicit_at = core.num.U64.MAX)

theorem rsFieldsPreserved_refl (s : ArrayLink) : RsFieldsPreserved s s :=
  ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩

theorem rsFieldsPreserved_trans {s₁ s₂ s₃ : ArrayLink}
    (h1 : RsFieldsPreserved s₁ s₂) (h2 : RsFieldsPreserved s₂ s₃) :
    RsFieldsPreserved s₁ s₃ :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.elim (fun h => h1.2.2.2.2.elim (fun h' => Or.inl (h.trans h')) (fun h' => Or.inr (h.trans h'))) Or.inr⟩

/-- Events produced during ND packet receive/dispatch that preserve `missedDeadline = false`,
`¬ Overdue c t`, and non-expired anycast NAs at `t`. -/
def IsRecvCleanEv (t : Nat) : _root_.Link.Calls.Ev → Prop
  | .nd _ _ t' _ _ _ _ => t' = t
  | .collect t' _ => t' = t
  | .nsUnsendable t' _ _ => t' = t
  | .collectRouter t' _ => t' = t
  | .resolve t' _ => t' = t
  | .dropUnresolvedNa t' _ => t' = t
  | .expireUnresolvedAnycastNa t' _ => t' = t
  | _ => False

theorem own_any_anycast_of_setTest (own : List _root_.Link.Nd.Host.OwnAddress)
    (a target : _root_.Link.Nd.Ip6) (d : _root_.Link.Nd.Host.Dad)
    (h : ((own.map fun o => if o.address = a then
        match o.status with | .tentative _ => { o with status := .tentative d } | .assigned _ => o
      else o).any fun o => o.address == target && o.anycast) = true) :
    (own.any fun o => o.address == target && o.anycast) = true := by
  simp only [List.any_eq_true, List.mem_map] at h ⊢
  obtain ⟨_, ⟨o, ho, rfl⟩, hpred⟩ := h
  refine ⟨o, ho, ?_⟩
  split at hpred
  · cases hst : o.status <;> rw [hst] at hpred <;> exact hpred
  · exact hpred

theorem overdue_of_ends_step {c : _root_.Link.Calls.Config} {n n' : _root_.Link.Calls.NdState}
    {a : _root_.Link.Nd.Ip6} {v : _root_.Link.Nd.Host.DadVerdict} {t : Nat}
    (hends : n.Ends c a v n') (hnod : ¬ n.Overdue c t)
    (hnoexp : ∀ sol ∈ n.owedNa, (n.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000) :
    ¬ n'.Overdue c t ∧
    (∀ sol ∈ n'.owedNa, (n'.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000) := by
  obtain ⟨own', reports, hte, rfl⟩ := hends
  have hown_sub : ∀ o ∈ own', o ∈ n.own ∨
      ∃ o0 ∈ n.own, o0.address = o.address ∧ o0.anycast = o.anycast ∧
        (∀ d, o.status ≠ .tentative d) := by
    intro o ho
    obtain ⟨_, -, -, hown'⟩ := hte
    cases v with
    | unique =>
      dsimp only at hown'; subst hown'
      simp only [List.mem_map] at ho
      obtain ⟨o0, ho0, rfl⟩ := ho
      split
      · exact Or.inr ⟨o0, ho0, rfl, rfl, fun _ h => by cases h⟩
      · exact Or.inl ho0
    | duplicate =>
      dsimp only at hown'; subst hown'
      rw [_root_.Link.Nd.Host.without, List.mem_filter] at ho
      exact Or.inl ho.1
    | pending =>
      dsimp only at hown'; subst hown'
      exact Or.inl ho
  have hnoexp' : ∀ sol ∈ (if (n.ipv6Disabled || reports.any fun | .duplicate _ d => d | _ => false) then [] else n.owedNa),
      ((if (n.ipv6Disabled || reports.any fun | .duplicate _ d => d | _ => false) then
          own'.filter (fun o => match o.status with | .assigned _ => true | .tentative _ => false)
        else own').any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000 := by
    intro sol hsol hany
    split at hsol
    · cases hsol
    · rename_i hndis
      simp only [hndis, ↓reduceIte, List.any_eq_true] at hany
      obtain ⟨o, ho, hpred⟩ := hany
      apply hnoexp sol hsol
      rw [List.any_eq_true]
      rcases hown_sub o ho with hm | ⟨o0, ho0, ha0, hany0, -⟩
      · exact ⟨o, hm, hpred⟩
      · exact ⟨o0, ho0, by rw [ha0, hany0]; exact hpred⟩
  refine ⟨?_, hnoexp'⟩
  intro hov
  obtain ⟨hdis_f, hbody⟩ := hov
  dsimp only at hdis_f
  have hn_en : n.ipv6Disabled = false := by cases h : n.ipv6Disabled <;> simp [h] at hdis_f ⊢
  apply hnod
  refine ⟨hn_en, ?_⟩
  rcases _root_.Link.Calls.or5_last hbody with h5 | ⟨x, d, htx, hdt⟩ | ⟨x, en, hcx, hor⟩ | ⟨x, act, hm, hlt⟩ | ⟨sol, hsol, hany, -, hgt⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  · left
    have htx' : ({ n with own := own' }.test x) = some d := by
      simpa [_root_.Link.Calls.NdState.test, hdis_f] using htx
    have hmem_o : ∃ o ∈ own', o.address = x ∧ o.status = .tentative d := by
      unfold _root_.Link.Calls.NdState.test at htx'
      dsimp only at htx'
      rw [List.findSome?_eq_some_iff] at htx'
      obtain ⟨_, o, _, hsp, hs, -⟩ := htx'
      split at hs
      · rename_i hax
        cases hst : o.status with
        | assigned _ => rw [hst] at hs; cases hs
        | tentative d' => rw [hst] at hs; cases hs; exact ⟨o, by rw [hsp]; simp, hax, hst⟩
      · cases hs
    obtain ⟨o, ho, hox, host⟩ := hmem_o
    have htest_n : n.test x = some d := by
      obtain ⟨_, -, -, hown'⟩ := hte
      cases v with
      | unique =>
        dsimp only at hown'; subst hown'
        unfold _root_.Link.Calls.NdState.test at htx' ⊢
        have hxa : x ≠ a := by
          intro h; subst h
          simp only [List.mem_map] at ho
          obtain ⟨o0, -, ho0_eq⟩ := ho
          by_cases h0a : o0.address = x
          · simp only [h0a, ↓reduceIte] at ho0_eq; rw [← ho0_eq] at host; cases host
          · simp only [h0a, ↓reduceIte] at ho0_eq; rw [← ho0_eq] at hox; exact h0a hox
        dsimp only at htx'
        rw [List.findSome?_map] at htx'
        rw [← htx']
        congr 1; funext o; simp only [Function.comp]
        by_cases hoa : o.address = a
        · simp [hoa, hxa.symm]
        · simp [hoa]
      | duplicate =>
        dsimp only at hown'; subst hown'
        unfold _root_.Link.Calls.NdState.test at htx' ⊢
        have hxa : x ≠ a := by
          rw [_root_.Link.Nd.Host.without, List.mem_filter] at ho
          intro h; subst h; simp [hox] at ho
        dsimp only at htx'
        have hfilt : ∀ (l : List _root_.Link.Nd.Host.OwnAddress)
            (f : _root_.Link.Nd.Host.OwnAddress → Option _root_.Link.Nd.Host.Dad),
            (∀ y, y.address = a → f y = none) →
            (_root_.Link.Nd.Host.without l a).findSome? f = l.findSome? f := by
          intro l f hf
          induction l with
          | nil => rfl
          | cons y ys ih =>
            simp only [_root_.Link.Nd.Host.without, List.filter_cons, List.findSome?_cons]
            by_cases hya : y.address = a
            · simp only [hya, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hf y hya]
              exact ih
            · have hbn : (y.address != a) = true := bne_iff_ne.mpr hya
              simp only [hbn, ↓reduceIte, List.findSome?_cons]
              unfold _root_.Link.Nd.Host.without at ih
              rw [ih]
        rw [hfilt] at htx'
        · exact htx'
        · intro y hya; have : y.address ≠ x := fun e => hxa (e.symm.trans hya); simp [this]
      | pending =>
        dsimp only at hown'; subst hown'
        exact htx'
    exact ⟨x, d, htest_n, hdt⟩
  · dsimp only at hcx hor
    simp only [hdis_f, Bool.false_eq_true, ↓reduceIte] at hcx hor
    exact Or.inr (Or.inl ⟨x, en, hcx, hor⟩)
  · dsimp only at hm
    simp only [hdis_f, Bool.false_eq_true, ↓reduceIte] at hm
    exact Or.inr (Or.inr (Or.inl ⟨x, act, hm, hlt⟩))
  · exfalso
    have hle := hnoexp' sol hsol hany
    have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
    omega

def OwedNsReachCompat (n : _root_.Link.Calls.NdState) : Prop :=
  ∀ a act, (a, act) ∈ n.owedNs →
    (act = .multicastNs → (n.cache a).any (·.reach == .incomplete) = true) ∧
    (act = .unicastNs → (n.cache a).any (·.reach == .probe) = true)

theorem owedNsReachCompat_setEntry {n : _root_.Link.Calls.NdState} {t : Nat}
    {a : _root_.Link.Nd.Ip6} {after : Option _root_.Link.Nd.Host.Entry} {conf : Bool}
    (h : OwedNsReachCompat n) :
    OwedNsReachCompat (n.setEntry t a after conf) := by
  intro x act hmem
  simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem ⊢
  by_cases hxa : x = a
  · subst hxa
    simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmem ⊢
    constructor
    · intro hact; subst hact
      rcases hmem.2 with ⟨-, hinc⟩ | ⟨habs, -⟩
      · exact hinc
      · cases habs
    · intro hact; subst hact
      rcases hmem.2 with ⟨habs, -⟩ | ⟨-, hpr⟩
      · cases habs
      · exact hpr
  · simp only [hxa, ↓reduceIte]
    exact h x act hmem.1

theorem naUpdate_actions_mem (router solicited overrides : Bool)
    (tlla : Option _root_.Link.Eth.Mac) (before : Option _root_.Link.Nd.Host.Entry)
    (x : _root_.Link.Nd.Host.Action)
    (hx : x ∈ (_root_.Link.Nd.Host.naUpdate router solicited overrides tlla before).2) :
    x ≠ .multicastNs ∧ x ≠ .unicastNs ∧ x ≠ .addressUnreachable := by
  cases before with
  | none => simp [_root_.Link.Nd.Host.naUpdate] at hx
  | some en0 =>
    obtain ⟨r0, la0, ir0⟩ := en0
    unfold _root_.Link.Nd.Host.naUpdate at hx
    have hdisj : x = .sendQueued ∨ x = .removeRouter := by
      cases r0 <;> cases tlla <;> cases solicited <;> cases overrides <;> cases router <;> cases ir0 <;>
        dsimp only at hx <;> (try split at hx) <;> (try split at hx) <;> simp at hx <;>
        first | exact Or.inl hx | exact Or.inr hx | exact hx | exact hx.symm
    rcases hdisj with rfl | rfl <;> decide

theorem naUpdate_reach_stable (router solicited overrides : Bool)
    (tlla : Option _root_.Link.Eth.Mac) (before : Option _root_.Link.Nd.Host.Entry)
    (en : _root_.Link.Nd.Host.Entry)
    (h : (_root_.Link.Nd.Host.naUpdate router solicited overrides tlla before).1 = some en) :
    en.reach = .stale ∨ en.reach = .reachable ∨ ∃ en0, before = some en0 ∧ en0.reach = en.reach := by
  cases before with
  | none => simp [_root_.Link.Nd.Host.naUpdate] at h
  | some en0 =>
    obtain ⟨r0, la0, ir0⟩ := en0
    unfold _root_.Link.Nd.Host.naUpdate at h
    have hreach : en.reach = .stale ∨ en.reach = .reachable ∨ en.reach = r0 := by
      have h1 := congrArg (Option.map _root_.Link.Nd.Host.Entry.reach) h
      simp only [Option.map_some] at h1
      cases r0 <;> cases tlla <;> cases solicited <;> cases overrides <;> cases router <;>
        simp only [Bool.false_eq_true, Bool.and_false, Bool.and_true, Bool.true_and,
          Bool.false_and, Bool.not_true, Bool.not_false, ↓reduceIte, Option.isSome_none,
          Option.isSome_some, Option.map_some, Option.some.injEq] at h1 <;>
        (try split at h1) <;> (try split at h1) <;>
        (try simp only [Option.map_some, Option.some.injEq] at h1) <;>
        (try (rw [← h1]; simp))
    rcases hreach with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨⟨r0, la0, ir0⟩, rfl, h3.symm⟩)

theorem overdue_after_setEntry_stable {c : _root_.Link.Calls.Config}
    {n : _root_.Link.Calls.NdState} {t : Nat} {a : _root_.Link.Nd.Ip6}
    {after : Option _root_.Link.Nd.Host.Entry} {conf : Bool}
    (hnod : ¬ n.Overdue c t) (hcomp : OwedNsReachCompat n)
    (hnoexp : ∀ sol ∈ n.owedNa, (n.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000)
    (hstable : ∀ en, after = some en → en.reach = .stale ∨ en.reach = .reachable ∨
      ∃ en0, n.cache a = some en0 ∧ en0.reach = en.reach) :
    ¬ (n.setEntry t a after conf).Overdue c t := by
  intro hov
  obtain ⟨hen, hbody⟩ := hov
  rcases _root_.Link.Calls.or5_last hbody with h5 | h1 | ⟨x, en, hcx, hor⟩ | ⟨x, act, hmem, hlt⟩ | ⟨sol, hsol, hany, -, hgt⟩
  · exact hnod ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  · exact hnod ⟨hen, Or.inl h1⟩
  · simp only [_root_.Link.Calls.NdState.setEntry] at hcx hor
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte] at hcx
      rcases hstable en hcx with hst | hrch | ⟨en0, hca0, hr0⟩
      · rcases hor with ⟨h, -⟩ | ⟨h | h, -⟩ <;> rw [hst] at h <;> cases h
      · rcases hor with ⟨h, -⟩ | ⟨h | h, -⟩ <;> rw [hrch] at h <;> cases h
      · apply hnod; refine ⟨hen, Or.inr (Or.inl ⟨x, en0, hca0, ?_⟩)⟩
        have hmv_eq : (n.cache x).map (·.reach) = after.map (·.reach) := by
          rw [hca0, hcx, Option.map_some, Option.map_some, hr0]
        rcases hor with ⟨hd, hlt⟩ | ⟨hact, hnm, hnu, hlt⟩
        · left
          refine ⟨hr0.trans hd, ?_⟩
          cases hc : conf
          · simpa [hmv_eq, hc] using hlt
          · simp [hmv_eq, hc] at hlt; omega
        · right
          have hnm0 : (x, _root_.Link.Nd.Host.Action.multicastNs) ∉ n.owedNs := by
            intro hm
            rcases hact with hinc | hpr
            · apply hnm; rw [List.mem_filter]; exact ⟨hm, by simp [hcx, hinc]⟩
            · have := (hcomp x .multicastNs hm).1 rfl; rw [hca0] at this; simp [hr0, hpr] at this
          have hnu0 : (x, _root_.Link.Nd.Host.Action.unicastNs) ∉ n.owedNs := by
            intro hm
            rcases hact with hinc | hpr
            · have := (hcomp x .unicastNs hm).2 rfl; rw [hca0] at this; simp [hr0, hinc] at this
            · apply hnu; rw [List.mem_filter]; exact ⟨hm, by simp [hcx, hpr]⟩
          refine ⟨hr0 ▸ hact, hnm0, hnu0, ?_⟩
          cases hc : conf
          · simpa [hmv_eq, hc] using hlt
          · simp [hmv_eq, hc] at hlt; omega
    · simp only [hxa, ↓reduceIte, false_and] at hcx hor
      apply hnod; refine ⟨hen, Or.inr (Or.inl ⟨x, en, hcx, ?_⟩)⟩
      rcases hor with ⟨hd, hlt⟩ | ⟨hact, hnm, hnu, hlt⟩
      · exact Or.inl ⟨hd, hlt⟩
      · refine Or.inr ⟨hact, fun hm => hnm (List.mem_filter.mpr ⟨hm, by simp [hxa]⟩),
          fun hm => hnu (List.mem_filter.mpr ⟨hm, by simp [hxa]⟩), hlt⟩
  · simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem hlt
    apply hnod; refine ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hmem.1, ?_⟩))⟩
    by_cases hxa : x = a
    · subst hxa
      by_cases hmv : ¬ (n.cache x).map (·.reach) = after.map (·.reach) ∨ conf = true
      · simp [hmv] at hlt; omega
      · simpa [hmv] using hlt
    · simp [hxa] at hlt; exact hlt
  · have hle := hnoexp sol hsol hany
    have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
    omega

theorem test_setTest_ne (n : _root_.Link.Calls.NdState) (target x : _root_.Link.Nd.Ip6)
    (d' : _root_.Link.Nd.Host.Dad) (hne : x ≠ target) :
    (n.setTest target d').test x = n.test x := by
  unfold _root_.Link.Calls.NdState.test _root_.Link.Calls.NdState.setTest
  dsimp only
  rw [List.findSome?_map]
  congr 1; funext o; simp only [Function.comp]
  by_cases hot : o.address = target
  · cases o.status <;> simp [hot, hne.symm]
  · simp [hot]

theorem test_setTest_eq (n : _root_.Link.Calls.NdState) (target : _root_.Link.Nd.Ip6)
    (d d' : _root_.Link.Nd.Host.Dad) (htest : n.test target = some d) :
    (n.setTest target d').test target = some d' := by
  unfold _root_.Link.Calls.NdState.test at htest ⊢
  unfold _root_.Link.Calls.NdState.setTest
  dsimp only
  have hgen : ∀ l : List _root_.Link.Nd.Host.OwnAddress,
      (l.findSome? fun o => if o.address = target then match o.status with | .tentative d => some d | .assigned _ => none else none) = some d →
      ((l.map fun o => if o.address = target then match o.status with | .tentative _ => { o with status := .tentative d' } | .assigned _ => o else o).findSome?
        fun o => if o.address = target then match o.status with | .tentative d => some d | .assigned _ => none else none) = some d' := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons y ys ih =>
      intro h
      simp only [List.map_cons, List.findSome?_cons] at h ⊢
      by_cases hy : y.address = target
      · cases hys : y.status with
        | assigned _ => simp only [hy, hys, ↓reduceIte] at h ⊢; exact ih h
        | tentative _ => simp [hy, hys]
      · simp only [hy, ↓reduceIte] at h ⊢; exact ih h
  exact hgen n.own htest

theorem dadOnNs_sent_eq (lb : Bool) (src : _root_.Link.Nd.Ip6) (d : _root_.Link.Nd.Host.Dad) :
    (_root_.Link.Nd.Host.dadOnNs lb src d).1.sent = d.sent := by
  unfold _root_.Link.Nd.Host.dadOnNs
  split
  · rfl
  · dsimp only; split <;> (split <;> rfl)

end LinkLayerNdRecv
