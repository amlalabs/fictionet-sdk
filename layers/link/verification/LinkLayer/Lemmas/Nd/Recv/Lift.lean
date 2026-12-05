import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Record.Clause.Calls

/-! # Link layer Neighbor Discovery receive path

This file: `filterMap_set_duplicate`, `found_duplicate_stateInv`, `overdue_dest_irrel`, `overdue_of_act_quiet`, `overdue_append_fresh_sol`, `lift_runs_dest`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdRecv

theorem filterMap_set_duplicate (l : List nd.Own) (idx : Nat) (o : nd.Own) (dad' : nd.Dad)
    (hget : l[idx]? = some o) (hnodup : (l.map nd.Own.address).Nodup) :
    ((l.set idx { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX }).filterMap fun x =>
      match x.state with
      | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
      | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
      | .Duplicate => none) =
    _root_.Link.Nd.Host.without
      (l.filterMap fun x =>
        match x.state with
        | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
        | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
        | .Duplicate => none)
      (ip6Of o.address) := by
  let fm : nd.Own → Option _root_.Link.Nd.Host.OwnAddress := fun x =>
    match x.state with
    | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
    | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
    | .Duplicate => none
  change (l.set idx { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX }).filterMap fm =
    _root_.Link.Nd.Host.without (l.filterMap fm) (ip6Of o.address)
  induction l generalizing idx with
  | nil => simp at hget
  | cons a tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [List.set_cons_zero, List.filterMap_cons, _root_.Link.Nd.Host.without]
      have htl : (tl.filterMap fm).filter (fun y => y.address != ip6Of a.address) = tl.filterMap fm := by
        rw [List.filter_eq_self]
        intro y hy
        rw [List.mem_filterMap] at hy
        obtain ⟨x, hx, hfx⟩ := hy
        have hne : x.address ≠ a.address := fun e => hnodup.1 (e ▸ List.mem_map_of_mem hx)
        have hne' : ip6Of x.address ≠ ip6Of a.address := fun e => hne (ip6Of_inj e)
        cases hxst : x.state <;> simp [fm, hxst] at hfx <;> cases hfx <;> simp [hne']
      cases host : a.state <;> simp [fm, host, htl]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.map_cons, List.nodup_cons] at hnodup
      have hne : a.address ≠ o.address := by
        intro e
        have hmem : o ∈ tl := List.mem_of_getElem? hget
        exact hnodup.1 (e ▸ List.mem_map_of_mem hmem)
      have hne' : ip6Of a.address ≠ ip6Of o.address := fun e => hne (ip6Of_inj e)
      simp only [List.set_cons_succ, List.filterMap_cons, _root_.Link.Nd.Host.without]
      have hrec := ih k hget hnodup.2
      unfold _root_.Link.Nd.Host.without at hrec
      cases hast : a.state <;> simp [fm, hast, hne', hrec]

/-- Shared StateInv preservation when `found_duplicate` transitions a tentative
address `o` at `at'` to `Duplicate` under `Step.nd`. -/
theorem found_duplicate_stateInv {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (at' : Usize) (o : nd.Own) (dad' : nd.Dad)
    (hat_lt : at'.val < s.nd.own_len.val)
    (ho : s.nd.own.val[at'.val]? = some o)
    (htent : o.state = .Tentative)
    (hs'_eq : s' = { s with
      nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len })
    (hown_val : s'.nd.own.val = s.nd.own.val.set at'.val { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX })
    (hup_len' : s'.owed_up_len.val ≤ 32)
    (hup_ring : (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32).map readOwedUp =
      _root_.Link.Calls.pushOwedUp (some 16)
        ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
        [readOwedUp (OwedUp.Address (.Duplicate o.address false))])
    {m : Bool} (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m) :
    let n' : _root_.Link.Calls.NdState :=
      { q.nd with
        own := _root_.Link.Nd.Host.without q.nd.own (ip6Of o.address)
        owedUp := _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp
          [.report (.duplicate (ip6Of o.address).toList false)] }
    let q' : _root_.Link.Calls.State :=
      { q.at s.now.val with
        nd := { n' with missedDeadline := n'.missedDeadline || m }
        dups := if q.dups.any (fun p => p.1 == ip6Of o.address) then q.dups
          else q.dups ++ [(ip6Of o.address, false)] }
    q.nd.Ends c (ip6Of o.address) .duplicate n' ∧
    n'.ipv6Disabled = false ∧
    q.nd.tentative (ip6Of o.address) = true ∧
    n'.tentative (ip6Of o.address) = false ∧
    n'.assigned (ip6Of o.address) = false ∧
    StateInv c s' q' := by
  intro n' q'
  have hlen := inv.own_len_le
  have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hat4 : at'.val < 4 := by omega
  have htake_set : s'.nd.own.val.take s'.nd.own_len.val =
      (s.nd.own.val.take s.nd.own_len.val).set at'.val
        { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX } := by
    have h1 : s'.nd.own_len = s.nd.own_len := by rw [hs'_eq]
    rw [h1, hown_val, List.take_set]
  have htake_get : (s.nd.own.val.take s.nd.own_len.val)[at'.val]? = some o := by
    rw [List.getElem?_take_of_lt hat_lt, ho]
  have hown_eq' : n'.own = (s'.nd.own.val.take s'.nd.own_len.val).filterMap fun x =>
      match x.state with
      | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
      | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
      | .Duplicate => none := by
    rw [htake_set, filterMap_set_duplicate _ _ o dad' htake_get inv.own_nodup]
    exact congrArg (fun l => _root_.Link.Nd.Host.without l (ip6Of o.address)) inv.own_eq
  have hmap_addr : (s'.nd.own.val.take s'.nd.own_len.val).map nd.Own.address =
      (s.nd.own.val.take s.nd.own_len.val).map nd.Own.address := by
    rw [htake_set]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map]
      by_cases hi : i = at'.val
      · subst hi
        rw [List.getElem_set_self]
        have h2' : at'.val < (s.nd.own.val.take s.nd.own_len.val).length := by
          simp only [List.length_map] at h2; exact h2
        have hg := List.getElem?_eq_getElem h2'
        rw [htake_get] at hg; cases hg; rfl
      · rw [List.getElem_set_ne (Ne.symm hi)]
  have hnodup' : ((s'.nd.own.val.take s'.nd.own_len.val).map nd.Own.address).Nodup := by
    rw [hmap_addr]; exact inv.own_nodup
  have hends : q.nd.Ends c (ip6Of o.address) .duplicate n' := by
    refine ⟨_root_.Link.Nd.Host.without q.nd.own (ip6Of o.address),
      [.duplicate (ip6Of o.address).toList false], ⟨false, by simp, rfl, rfl⟩, ?_⟩
    simp [n', inv.ipv6_enabled]
  have ht_before : q.nd.tentative (ip6Of o.address) = true := by
    have h := ((own_mem_iff_of_stateInv inv o.address).2 at'.val hat_lt o ho rfl).1 htent
    simp [_root_.Link.Calls.NdState.tentative, h.1]
  have hta_after : n'.tentative (ip6Of o.address) = false ∧ n'.assigned (ip6Of o.address) = false := by
    have hnotmem : ∀ x ∈ n'.own, x.address ≠ ip6Of o.address := by
      intro x hx
      simp only [n', _root_.Link.Nd.Host.without, List.mem_filter, bne_iff_ne] at hx
      exact hx.2
    refine ⟨?_, ?_⟩
    · unfold _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test
      have hfn : n'.own.findSome? (fun x => if x.address = ip6Of o.address then
          match x.status with | .tentative d => some d | .assigned _ => none else none) = none := by
        rw [List.findSome?_eq_none_iff]
        intro x hx; simp [hnotmem x hx]
      exact congrArg Option.isSome hfn
    · unfold _root_.Link.Calls.NdState.assigned
      rw [List.any_eq_false]
      intro x hx; simp [hnotmem x hx]
  have hm_mono : q.nd.missedDeadline = true → m = true := fun h => hm.mpr (Or.inl h)
  have hm_or : (n'.missedDeadline || m) = m := by
    change (q.nd.missedDeadline || m) = m
    cases hq : q.nd.missedDeadline
    · simp
    · simp [hm_mono hq]
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  have hnot_in_dups : q.dups.any (fun p => p.1 == ip6Of o.address) = false := by
    rw [List.any_eq_false]
    intro p hp
    simp only [beq_iff_eq]
    intro heq
    have hmem := (inv.dups_mem (ip6Of o.address)).mp ⟨p.2, heq ▸ hp⟩
    obtain ⟨o2, ho2m, ho2st, ho2a⟩ := hmem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho2m
    have hj' : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
    have hg2 : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
      rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
    have hij := own_nodup_unique inv.own_nodup hlen hj' hat_lt hg2 ho (ip6Of_inj ho2a)
    subst hij; rw [ho] at hg2; cases hg2; rw [htent] at ho2st; cases ho2st
  have hq'_dups : q'.dups = q.dups ++ [(ip6Of o.address, false)] := by
    simp [q', hnot_in_dups]
  have hinv_fields : DuplicateKeptFields s s' := by
    rw [hs'_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hends, inv.ipv6_enabled, ht_before, hta_after.1, hta_after.2, ?_⟩
  refine
    { medium := hinv_fields.medium.trans inv.medium
      bareIp_false := inv.bareIp_false
      maxAddrs4_eq := inv.maxAddrs4_eq
      maxAddrs6_eq := inv.maxAddrs6_eq
      maxOwedUp_eq := inv.maxOwedUp_eq
      maxResolutionOwedUp_eq := inv.maxResolutionOwedUp_eq
      supportsLifetimes_eq := inv.supportsLifetimes_eq
      station_hrd := inv.station_hrd
      station_hw := by rw [hinv_fields.address]; exact inv.station_hw
      station_mac := by rw [hinv_fields.address]; exact inv.station_mac
      station_active := inv.station_active
      station_promisc := inv.station_promisc
      station_timeout := by rw [hinv_fields.keep_ms]; exact inv.station_timeout
      keep_ms_eq := hinv_fields.keep_ms.trans inv.keep_ms_eq
      transmits_eq := by rw [hinv_fields.nd_dad_transmits]; exact inv.transmits_eq
      dad_one := hinv_fields.nd_dad_transmits.trans inv.dad_one
      loopback_c := inv.loopback_c
      loopback_s := hinv_fields.nd_loopback.trans inv.loopback_s
      timerSlack_eq := inv.timerSlack_eq
      clock_eq := by rw [hinv_fields.now]; simp only [q', hqat]; exact inv.clock_eq
      addrs4_len := by rw [hinv_fields.addresses_len]; exact inv.addrs4_len
      addrs4_nodup := by rw [hinv_fields.addresses, hinv_fields.addresses_len]; exact inv.addrs4_nodup
      addrs4_eq := by rw [hinv_fields.addresses, hinv_fields.addresses_len]; simp only [q', hqat]; exact inv.addrs4_eq
      nb_nodup := by rw [hinv_fields.neighbours]; exact inv.nb_nodup
      nb_resolved_in_table := by
        rw [hinv_fields.neighbours, hinv_fields.keep_ms, hinv_fields.now]
        simp only [q', hqat]; exact inv.nb_resolved_in_table
      table_in_nb := by
        rw [hinv_fields.neighbours, hinv_fields.keep_ms, hinv_fields.now,
          hinv_fields.unheld_since]
        simp only [q', hqat]; exact inv.table_in_nb
      table_pro := by rw [hinv_fields.now]; simp only [q', hqat]; exact inv.table_pro
      table_nodup := by simp only [q', hqat]; exact inv.table_nodup
      asked_bound := by
        rw [hinv_fields.neighbours, hinv_fields.now]
        simp only [q', hqat]; exact inv.asked_bound
      asked_spacing := by simp only [q', hqat]; exact inv.asked_spacing
      nb_asked_le := by rw [hinv_fields.neighbours, hinv_fields.now]; exact inv.nb_asked_le
      unheld_le := by
        rw [hinv_fields.now, hinv_fields.unheld_since]; exact inv.unheld_le
      arp_due_bound := by
        rw [hinv_fields.addresses_len, hinv_fields.neighbours, hinv_fields.keep_ms,
          hinv_fields.unheld_since, hinv_fields.arp_due]
        exact inv.arp_due_bound
      nb_want_unicast := by rw [hinv_fields.neighbours]; exact inv.nb_want_unicast
      station_broadcasts := by rw [hs'_eq]; exact inv.station_broadcasts
      nb_arp_unresolved_wanted := by rw [hinv_fields.neighbours]; exact inv.nb_arp_unresolved_wanted
      nb_arp_attempts := by
        rw [hinv_fields.neighbours]; simp only [q', hqat]; exact inv.nb_arp_attempts
      nb_arp_waiting := by
        rw [hinv_fields.neighbours, hinv_fields.keep_ms, hinv_fields.now]
        simp only [q', hqat]; exact inv.nb_arp_waiting
      nb_arp_cooldown := by
        rw [hinv_fields.neighbours, hinv_fields.now]
        simp only [q', hqat]; exact inv.nb_arp_cooldown
      owed_start_lt := by rw [hinv_fields.owed_start]; exact inv.owed_start_lt
      owed_len_le := by rw [hinv_fields.owed_len]; exact inv.owed_len_le
      owed_arp_rel := by
        rw [hinv_fields.address, hinv_fields.owed, hinv_fields.owed_start,
          hinv_fields.owed_len]
        simp only [q', hqat]; exact inv.owed_arp_rel
      owed_nd_rel := by
        obtain ⟨dr, lv, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
        refine ⟨dr, lv, hperm, ?_, ?_⟩
        · intro x hx
          left
          have := missed_of_dropped_mem inv hperm hdrop hm x hx
          simp [q', n', hm_or, this]
        · rw [hinv_fields.address, hinv_fields.owed, hinv_fields.owed_start,
            hinv_fields.owed_len]
          refine hlive.imp fun out sol hrel => ?_
          have hne_tar : sol.target ≠ ip6Of o.address := by
            intro heq
            have ha : q.nd.assigned sol.target = true := hrel.target_assigned
            rw [heq] at ha
            have := ((own_mem_iff_of_stateInv inv o.address).2 at'.val hat_lt o ho rfl).1 htent
            rw [this.2] at ha; cases ha
          have hanyc_eq : (q'.nd.own.any fun x => x.address == sol.target && x.anycast) =
              (q.nd.own.any fun x => x.address == sol.target && x.anycast) := by
            rw [Bool.eq_iff_iff]; simp only [q', n', _root_.Link.Nd.Host.without, List.any_eq_true,
              List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
            constructor
            · rintro ⟨x, ⟨hx, -⟩, h1, h2⟩; exact ⟨x, hx, h1, h2⟩
            · rintro ⟨x, hx, h1, h2⟩; exact ⟨x, ⟨hx, h1.symm ▸ hne_tar⟩, h1, h2⟩
          have hass_eq : q'.nd.assigned sol.target = q.nd.assigned sol.target := by
            rw [Bool.eq_iff_iff]; simp only [q', n', _root_.Link.Calls.NdState.assigned,
              _root_.Link.Nd.Host.without, List.any_eq_true, List.mem_filter, Bool.and_eq_true,
              beq_iff_eq, bne_iff_ne]
            constructor
            · rintro ⟨x, ⟨hx, -⟩, h1, h2⟩; exact ⟨x, hx, h1, h2⟩
            · rintro ⟨x, hx, h1, h2⟩; exact ⟨x, ⟨hx, h1.symm ▸ hne_tar⟩, h1, h2⟩
          have hanyc_n : ndNaAnycastOf q'.nd.own sol = ndNaAnycastOf q.nd.own sol := hanyc_eq
          have hrep_n : ndNaReplyOf q'.nd.own s.address sol = ndNaReplyOf q.nd.own s.address sol := by
            simp only [ndNaReplyOf, hanyc_n]
          exact {
            received_le := by simpa [q', hqat, n'] using hrel.received_le
            header_source := by rw [hrep_n]; exact hrel.header_source
            destination_eq := by rw [hrep_n]; exact hrel.destination_eq
            option_eq := by rw [hrep_n]; exact hrel.option_eq
            target_link_ok := by
              have htl := hrel.target_link_ok
              change match out.target_link with
                | .Known =>
                    if _root_.Link.Nd.isMulticast (ndNaReplyOf q'.nd.own s.address sol).destination then
                      macOf out.to = _root_.Link.Nd.multicastMac (ndNaReplyOf q'.nd.own s.address sol).destination
                    else
                      ∀ en, q.nd.cache (ndNaReplyOf q'.nd.own s.address sol).destination = some en → en.reach ≠ .incomplete →
                        en.linkAddr = some (macOf out.to)
                | .Resolve =>
                    _root_.Link.Nd.isMulticast (ndNaReplyOf q'.nd.own s.address sol).destination = false ∧
                    (q.nd.cache (ndNaReplyOf q'.nd.own s.address sol).destination).all (·.reach == .incomplete) = true
              rw [hrep_n]; exact htl
            anycast_at_ok := by rw [hanyc_n]; exact hrel.anycast_at_ok
            target_assigned := by
              have hass : q.nd.assigned sol.target = true := hrel.target_assigned
              change q'.nd.assigned sol.target = true
              rwa [hass_eq]
            target_nonmcast := hrel.target_nonmcast
            target_nonzero := hrel.target_nonzero
            src_nonloopback := hrel.src_nonloopback
            src_nonmcast := hrel.src_nonmcast
            icmp_type := hrel.icmp_type
            icmp_valid := hrel.icmp_valid
            icmp_target := hrel.icmp_target }
      owed_up_start_lt := by rw [hinv_fields.owed_up_start]; exact inv.owed_up_start_lt
      owed_up_len_le := hup_len'
      owed_up_eq := by
        rw [hup_ring, ← inv.owed_up_eq]
        simp [q', n', inv.maxOwedUp_eq, readOwedUp, readAddressReport, ip6Of_toList]
      ipv6_enabled := inv.ipv6_enabled
      own_len_le := by rw [hinv_fields.nd_own_len]; exact inv.own_len_le
      own_nonzero := by
        intro i hi o' ho'
        rw [hinv_fields.nd_own_len] at hi
        rw [hown_val] at ho'
        by_cases heq : i = at'.val
        · subst heq
          rw [List.getElem?_set_self (by omega)] at ho'; cases ho'
          exact inv.own_nonzero at'.val hat_lt o ho
        · rw [List.getElem?_set_ne (Ne.symm heq)] at ho'
          exact inv.own_nonzero i hi o' ho'
      own_nodup := hnodup'
      own_eq := hown_eq'
      dups_mem := by
        intro a
        rw [hq'_dups]
        constructor
        · rintro ⟨d, hd⟩
          rcases List.mem_append.mp hd with h1 | h2
          · obtain ⟨o2, ho2m, ho2st, ho2a⟩ := (inv.dups_mem a).mp ⟨d, h1⟩
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho2m
            have hj' : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
            have hg2 : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
              rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
            have hne : j ≠ at'.val := by
              intro e; subst e; rw [ho] at hg2; cases hg2; rw [htent] at ho2st; cases ho2st
            have hmem' : (s.nd.own.val.take s.nd.own_len.val)[j]'hj ∈ s'.nd.own.val.take s'.nd.own_len.val := by
              rw [htake_set]
              have hlt' : j < ((s.nd.own.val.take s.nd.own_len.val).set at'.val
                  { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX }).length := by simpa using hj
              have hge := List.getElem_set_ne (l := s.nd.own.val.take s.nd.own_len.val)
                (i := at'.val) (j := j) (a := { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX })
                (Ne.symm hne) hlt'
              rw [← hge]; exact List.getElem_mem hlt'
            exact ⟨_, hmem', ho2st, ho2a⟩
          · simp only [List.mem_singleton, Prod.mk.injEq] at h2
            refine ⟨{ o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX }, ?_, rfl, h2.1.symm⟩
            rw [htake_set]
            have hlt' : at'.val < (s.nd.own.val.take s.nd.own_len.val).length := by
              rw [List.length_take]; omega
            have hmem_s := List.getElem_mem (l := (s.nd.own.val.take s.nd.own_len.val).set at'.val
              { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX })
              (n := at'.val) (by simpa using hlt')
            simpa [List.getElem_set_self] using hmem_s
        · rintro ⟨o2, ho2m, ho2st, ho2a⟩
          rw [htake_set] at ho2m
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ho2m
          have hj_len : j < (s.nd.own.val.take s.nd.own_len.val).length := by simpa using hj
          by_cases hja : j = at'.val
          · subst hja
            rw [List.getElem_set_self] at hjeq
            subst hjeq
            exact ⟨false, List.mem_append_right _ (List.mem_singleton.mpr (Prod.ext ho2a.symm rfl))⟩
          · rw [List.getElem_set_ne (Ne.symm hja)] at hjeq
            subst hjeq
            obtain ⟨d, hd⟩ := (inv.dups_mem a).mpr ⟨_, List.getElem_mem hj_len, ho2st, ho2a⟩
            exact ⟨d, List.mem_append_left _ hd⟩
      dups_false := by
        intro p hp
        rw [hq'_dups] at hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact inv.dups_false p h1
        · simp only [List.mem_singleton] at h2; subst h2; rfl
      own_dad_inv := by
        intro i hi o' ho' htent'
        rw [hinv_fields.nd_own_len] at hi
        rw [hown_val] at ho'
        by_cases hia : i = at'.val
        · subst hia
          rw [List.getElem?_set_self (by omega)] at ho'; cases ho'; cases htent'
        · rw [List.getElem?_set_ne (Ne.symm hia)] at ho'
          rw [hinv_fields.now,
            hinv_fields.nd_retrans_ms]
          exact inv.own_dad_inv i hi o' ho' htent'
      own_refused_inv := by
        intro i hi o' ho' htent'
        rw [hinv_fields.nd_own_len] at hi
        rw [hown_val] at ho'
        by_cases hia : i = at'.val
        · subst hia
          rw [List.getElem?_set_self (by omega)] at ho'; cases ho'; cases htent'
        · rw [List.getElem?_set_ne (Ne.symm hia)] at ho'
          (try rw [hinv_fields.now]);
            (try rw [hinv_fields.nd_retrans_ms])
          exact inv.own_refused_inv i hi o' ho' htent'
      active_count_lt := by rw [hinv_fields.nd_cache]; exact inv.active_count_lt
      cache_nodup := by rw [hinv_fields.nd_cache]; exact inv.cache_nodup
      cache_nonmcast := by rw [hinv_fields.nd_cache]; exact inv.cache_nonmcast
      cache_failed := by rw [hinv_fields.nd_cache]; exact inv.cache_failed
      nd_cooldown := by
        rw [hinv_fields.now, hinv_fields.nd_cache]
        exact inv.nd_cooldown
      cache_eq := by rw [hinv_fields.nd_cache]; exact inv.cache_eq
      cache_fields := by
        rw [hinv_fields.nd_cache, hinv_fields.now]
        intro nb hnb hnz
        have hcf := inv.cache_fields nb hnb hnz
        have hdl : cacheDeadline s'.nd nb = cacheDeadline s.nd nb := by
          simp [cacheDeadline, hinv_fields.nd_reachable_ms,
            hinv_fields.nd_retrans_ms]
        rw [hdl]; exact hcf
      owedNs_perm := by rw [hinv_fields.nd_cache]; exact inv.owedNs_perm
      nsTimes_bound := by
        rw [hinv_fields.nd_cache,
          hinv_fields.nd_ns_unheld]
        exact inv.nsTimes_bound
      ns_unheld_le := by
        rw [hinv_fields.nd_ns_unheld,
          hinv_fields.now]
        exact inv.ns_unheld_le
      cache_spaced_le_since := by
        rw [hinv_fields.nd_cache]; exact inv.cache_spaced_le_since
      retransChangedAt_le := by rw [hinv_fields.now]; exact inv.retransChangedAt_le
      routers_nodup := by rw [hinv_fields.nd_routers]; exact inv.routers_nodup
      routers_eq := by rw [hinv_fields.nd_routers]; exact inv.routers_eq
      routers_fields := by
        rw [hinv_fields.nd_routers, hinv_fields.now]
        exact inv.routers_fields
      dests_nodup := by
        rw [hinv_fields.nd_dests]; exact inv.dests_nodup
      dests_nonmcast := by
        rw [hinv_fields.nd_dests]; exact inv.dests_nonmcast
      dest_next_lt := by
        rw [hinv_fields.nd_dest_next]; exact inv.dest_next_lt
      dests_eq := by
        rw [hinv_fields.nd_dests]; exact inv.dests_eq
      vars_eq := by
        rw [hinv_fields.nd_base_reachable_ms,
          hinv_fields.nd_reachable_ms,
          hinv_fields.nd_retrans_ms,
          hinv_fields.nd_cur_hop_limit,
          hinv_fields.nd_link_mtu]
        exact inv.vars_eq
      mtu_bounds := by
        rw [hinv_fields.nd_link_mtu]; exact inv.mtu_bounds
      retrans_bounds := by
        rw [hinv_fields.nd_retrans_ms]; exact inv.retrans_bounds
      reachable_bounds := by
        rw [hinv_fields.nd_base_reachable_ms,
          hinv_fields.nd_reachable_ms]
        exact inv.reachable_bounds
      enabled_eq := by
        rw [hinv_fields.nd_enabled,
          hinv_fields.nd_enabled_at]
        exact inv.enabled_eq
      enabled_inv := by rw [hs'_eq]; exact inv.enabled_inv
      rs_len := by rw [hs'_eq]; exact inv.rs_len
      rs_last := by rw [hs'_eq]; exact inv.rs_last
      rs_solicit_at := by rw [hs'_eq]; exact inv.rs_solicit_at
      due_bound := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hinv_fields.due,
            hinv_fields.nd_solicit_at]
          exact inv.due_bound.1
        · intro i hi o' ho' htent'
          rw [hinv_fields.nd_own_len] at hi
          rw [hinv_fields.due]
          rw [hown_val] at ho'
          by_cases hia : i = at'.val
          · subst hia; rw [List.getElem?_set_self (by omega)] at ho'; cases ho'; cases htent'
          · rw [List.getElem?_set_ne (Ne.symm hia)] at ho'
            exact inv.due_bound.2.1 i hi o' ho' htent'
        · rw [hinv_fields.due,
            hinv_fields.nd_cache,
            hinv_fields.nd_retrans_ms]
          exact inv.due_bound.2.2.1
        · rw [hinv_fields.due,
            hinv_fields.nd_routers]
          exact inv.due_bound.2.2.2 }

/-! ### Step-lifting helpers for `collect` / `nsUnsendable` / `resolve` / `dropUnresolvedNa` -/

theorem overdue_dest_irrel (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState)
    (t : Nat) (d : _root_.Link.Nd.Host.DestinationCache) :
    ({ n with dest := d } : _root_.Link.Calls.NdState).Overdue c t ↔ n.Overdue c t := by
  rfl

/-- Actions that owe no solicitation and report no unreachable neighbour
(at most removing the router `a`) create no overdue timer. -/
theorem overdue_of_act_quiet {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {a : _root_.Link.Nd.Ip6} {acts : List _root_.Link.Nd.Host.Action} {cap : Option Nat} {t : Nat}
    (hf : acts.filter (fun x => x == .multicastNs || x == .unicastNs) = [])
    (hu : _root_.Link.Nd.Host.Action.addressUnreachable ∉ acts)
    (h : (n.act a acts cap).Overdue c t) : n.Overdue c t := by
  have hcu : acts.contains .addressUnreachable = false := by simpa using hu
  obtain ⟨hen, hb⟩ := h
  refine ⟨hen, ?_⟩
  rcases _root_.Link.Calls.or5_last hb with ⟨b, d, hb', hlt⟩ | h1 | ⟨x, en, hc, hcase⟩ | ⟨x, act, hm, hlt⟩ |
      ⟨s, hs, hany, hr, hlt⟩
  · right; right; right; right
    refine ⟨b, d, ?_, hlt⟩
    simp only [_root_.Link.Calls.NdState.act] at hb'
    split at hb'
    · by_cases hba : b = a
      · subst hba; simp at hb'
      · simpa [hba] using hb'
    · exact hb'
  · exact Or.inl h1
  · right; left
    refine ⟨x, en, hc, ?_⟩
    simpa [_root_.Link.Calls.NdState.act, hf] using hcase
  · right; right; left
    exact ⟨x, act, by simpa [_root_.Link.Calls.NdState.act, hf] using hm, hlt⟩
  · right; right; right; left
    exact ⟨s, by simpa [_root_.Link.Calls.NdState.act, hu] using hs, hany, hr, hlt⟩

theorem overdue_append_fresh_sol (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState)
    (t : Nat) (sol : _root_.Link.Calls.Solicited) (hrec : sol.received = t) :
    ({ n with owedNa := n.owedNa ++ [sol] } : _root_.Link.Calls.NdState).Overdue c t ↔
      n.Overdue c t := by
  unfold _root_.Link.Calls.NdState.Overdue
  constructor
  · rintro ⟨hen, h1 | h2 | h3 | ⟨x, hx, hanyc, hres, hexp⟩ | h5⟩
    · exact ⟨hen, Or.inl h1⟩
    · exact ⟨hen, Or.inr (Or.inl h2)⟩
    · exact ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
    · rcases List.mem_append.mp hx with hm | hm
      · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hm, hanyc, hres, hexp⟩)))⟩
      · simp only [List.mem_singleton] at hm; subst hm
        rw [hrec] at hexp; unfold _root_.Link.Nd.Host.maxAnycastDelayTime at hexp; omega
    · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  · rintro ⟨hen, h1 | h2 | h3 | ⟨x, hx, hanyc, hres, hexp⟩ | h5⟩
    · exact ⟨hen, Or.inl h1⟩
    · exact ⟨hen, Or.inr (Or.inl h2)⟩
    · exact ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
    · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, List.mem_append_left _ hx, hanyc, hres, hexp⟩)))⟩
    · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩

/-- Lift a run of `collect` / `nsUnsendable` steps across a `dest` replacement. -/
theorem lift_runs_dest {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (d : _root_.Link.Nd.Host.DestinationCache)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es, (∃ a, e = .collect t a) ∨ (∃ a act, e = .nsUnsendable t a act)) :
    Machines.Rfc.Runs
      (fun x => x = { q₁ with nd := { q₁.nd with dest := d } })
      (_root_.Link.Calls.Step c) es
      { q₂ with nd := { q₂.nd with dest := d } } := by
  induction hrun with
  | nil h => subst h; exact .nil rfl
  | snoc hpre hstep ih =>
    have hk_pre : ∀ e ∈ _, (∃ a, e = _root_.Link.Calls.Ev.collect t a) ∨
        (∃ a act, e = _root_.Link.Calls.Ev.nsUnsendable t a act) :=
      fun e he => hkind e (List.mem_append_left _ he)
    have hk_e := hkind _ (List.mem_append_right _ (List.mem_singleton_self _))
    refine .snoc (ih hk_pre) ?_
    rcases hk_e with ⟨a, rfl⟩ | ⟨a, act, rfl⟩
    · replace hstep := LinkStep.collect_iff.mp hstep; obtain ⟨en, m, hstep⟩ := hstep; have hclk := hstep.clock_le; have hca := hstep.cache_eq; have hreach := hstep.collectable; have hmiss := hstep.missed; have hq' := hstep.next
      refine LinkStep.collect_iff.mpr ⟨en, m, { clock_le := hclk, cache_eq := hca, collectable := hreach, missed := ?_, next := ?_ }⟩
      · simpa [_root_.Link.Calls.missedAt, overdue_dest_irrel] using hmiss
      · subst hq'; rfl
    · replace hstep := LinkStep.nsUnsendable_iff.mp hstep; obtain ⟨m, hstep⟩ := hstep; have hclk := hstep.clock_le; have hen := hstep.ipv6_on; have hmem := hstep.owed; have hnoa := hstep.unassigned; have hmiss := hstep.missed; have hq' := hstep.next
      refine LinkStep.nsUnsendable_iff.mpr ⟨m, { clock_le := hclk, ipv6_on := hen, owed := hmem, unassigned := hnoa, missed := ?_, next := ?_ }⟩
      · simpa [_root_.Link.Calls.missedAt, overdue_dest_irrel] using hmiss
      · subst hq'; rfl

/-- Lift a run of `collect` / `nsUnsendable` / `resolve` / `dropUnresolvedNa`
steps at time `t` across appending a freshly received `sol` (`sol.received = t`)
to `owedNa`. -/
theorem lift_runs_append_sol {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (sol : _root_.Link.Calls.Solicited) (hrec : sol.received = t)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es,
      (∃ a, e = .collect t a) ∨
      (∃ a act, e = .nsUnsendable t a act) ∨
      (∃ a, e = .resolve t a) ∨
      (∃ s0, e = .dropUnresolvedNa t s0)) :
    Machines.Rfc.Runs
      (fun x => x = { q₁ with nd := { q₁.nd with owedNa := q₁.nd.owedNa ++ [sol] } })
      (_root_.Link.Calls.Step c) es
      { q₂ with nd := { q₂.nd with owedNa := q₂.nd.owedNa ++ [sol] } } := by
  induction hrun with
  | nil h => subst h; exact .nil rfl
  | snoc hpre hstep ih =>
    have hk_pre := fun e he => hkind e (List.mem_append_left _ he)
    have hk_e := hkind _ (List.mem_append_right _ (List.mem_singleton_self _))
    refine .snoc (ih hk_pre) ?_
    rcases hk_e with ⟨a, rfl⟩ | ⟨a, act, rfl⟩ | ⟨a, rfl⟩ | ⟨s0, rfl⟩
    · replace hstep := LinkStep.collect_iff.mp hstep; obtain ⟨en, m, hstep⟩ := hstep; have hclk := hstep.clock_le; have hca := hstep.cache_eq; have hreach := hstep.collectable; have hmiss := hstep.missed; have hq' := hstep.next
      refine LinkStep.collect_iff.mpr ⟨en, m, { clock_le := hclk, cache_eq := hca, collectable := hreach, missed := ?_, next := ?_ }⟩
      · simpa [_root_.Link.Calls.missedAt, overdue_append_fresh_sol c _ t sol hrec] using hmiss
      · subst hq'; rfl
    · replace hstep := LinkStep.nsUnsendable_iff.mp hstep; obtain ⟨m, hstep⟩ := hstep; have hclk := hstep.clock_le; have hen := hstep.ipv6_on; have hmem := hstep.owed; have hnoa := hstep.unassigned; have hmiss := hstep.missed; have hq' := hstep.next
      refine LinkStep.nsUnsendable_iff.mpr ⟨m, { clock_le := hclk, ipv6_on := hen, owed := hmem, unassigned := hnoa, missed := ?_, next := ?_ }⟩
      · simpa [_root_.Link.Calls.missedAt, overdue_append_fresh_sol c _ t sol hrec] using hmiss
      · subst hq'; rfl
    · replace hstep := LinkStep.resolve_iff.mp hstep; obtain ⟨m, hstep⟩ := hstep; have hclk := hstep.clock_le; have hb := hstep.ethernet; have hen := hstep.ipv6_on; have hca := hstep.uncached; have hcool := hstep.not_cooling; have hunsp := hstep.specified; have hlb := hstep.not_loopback; have hmc := hstep.not_multicast; have hmiss := hstep.missed; have hq' := hstep.next
      refine LinkStep.resolve_iff.mpr ⟨m, { clock_le := hclk, ethernet := hb, ipv6_on := hen, uncached := hca, not_cooling := hcool, specified := hunsp, not_loopback := hlb, not_multicast := hmc, missed := ?_, next := ?_ }⟩
      · simpa [_root_.Link.Calls.missedAt, overdue_append_fresh_sol c _ t sol hrec] using hmiss
      · subst hq'; rfl
    · replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep; obtain ⟨pre, post, m, hstep⟩ := hstep; have hclk := hstep.clock_le; have hen := hstep.ipv6_on; have howed := hstep.owed_split; have hmiss := hstep.missed; have hunsp := hstep.src_specified; have hinc := hstep.src_unresolved; obtain ⟨s', hs', hs'u, hs'i⟩ := hstep.other_unresolved; have hq' := hstep.next
      rename_i qm qn
      refine LinkStep.dropUnresolvedNa_iff.mpr ⟨pre, post ++ [sol], m, { clock_le := hclk, ipv6_on := hen, owed_split := ?_, missed := ?_, src_specified := hunsp, src_unresolved := hinc, other_unresolved := ⟨s', by rw [← List.append_assoc]; exact List.mem_append_left [sol] hs', hs'u, hs'i⟩, next := ?_ }⟩
      · simp [howed, List.append_assoc]
      · simpa [_root_.Link.Calls.missedAt, overdue_append_fresh_sol c _ t sol hrec] using hmiss
      · subst hq'; rcases qm with ⟨⟨_, _, _, _⟩, _, _, _⟩; simp [_root_.Link.Calls.State.at, List.append_assoc]

theorem overdue_after_collect {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {a : _root_.Link.Nd.Ip6} {m : Bool}
    (h : ({ n.setEntry t a none false with missedDeadline := m } : _root_.Link.Calls.NdState).Overdue c t) :
    n.Overdue c t := by
  rcases h with ⟨hen, h1 | ⟨x, ex, hcx, hbody⟩ | ⟨x, act, hmem, hto⟩ | ⟨s0, hs0, hanyc, hres, hexp⟩ | h5⟩
  · exact ⟨hen, Or.inl h1⟩
  · by_cases hxa : x = a
    · subst hxa; simp [_root_.Link.Calls.NdState.setEntry] at hcx
    · simp only [_root_.Link.Calls.NdState.setEntry, hxa, ↓reduceIte, false_and] at hcx hbody
      refine ⟨hen, Or.inr (Or.inl ⟨x, ex, hcx, ?_⟩)⟩
      rcases hbody with hdel | ⟨hreach, hnm, hnu, hto⟩
      · exact Or.inl hdel
      · right
        refine ⟨hreach, ?_, ?_, hto⟩
        · intro hm; apply hnm
          rw [List.mem_filter]; exact ⟨hm, by simp [hxa]⟩
        · intro hu; apply hnu
          rw [List.mem_filter]; exact ⟨hu, by simp [hxa]⟩
  · simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem hto
    have hne : x ≠ a := by
      intro hxa; subst hxa
      simp at hmem
    simp only [hne, false_and, ↓reduceIte] at hto
    exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hmem.1, hto⟩))⟩
  · refine ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨s0, hs0, hanyc, ?_, hexp⟩)))⟩
    rcases hres with hunsp | hca
    · exact Or.inl hunsp
    · right
      by_cases hxa : s0.ip.src = a
      · simp [_root_.Link.Calls.NdState.setEntry, hxa] at hca
      · simpa [_root_.Link.Calls.NdState.setEntry, hxa] using hca
  · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩

theorem overdue_after_nsUnsendable {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {a : _root_.Link.Nd.Ip6} {act : _root_.Link.Nd.Host.Action} {m : Bool}
    (h : ({ n with
        owedNs := n.owedNs.erase (a, act)
        sent := fun x => if x = a then n.sent x + 1 else n.sent x
        since := fun x => if x = a then t else n.since x
        missedDeadline := m } : _root_.Link.Calls.NdState).Overdue c t) :
    n.Overdue c t := by
  rcases h with ⟨hen, h1 | ⟨x, ex, hcx, hbody⟩ | ⟨x, act', hmem, hto⟩ | ⟨s0, hs0, hanyc, hres, hexp⟩ | h5⟩
  · exact ⟨hen, Or.inl h1⟩
  · by_cases hxa : x = a
    · subst hxa
      rcases hbody with ⟨_, hto⟩ | ⟨_, _, _, hto⟩ <;> simp at hto <;> omega
    · simp only [hxa, ↓reduceIte] at hbody
      refine ⟨hen, Or.inr (Or.inl ⟨x, ex, hcx, ?_⟩)⟩
      rcases hbody with hdel | ⟨hreach, hnm, hnu, hto⟩
      · exact Or.inl hdel
      · right
        refine ⟨hreach, ?_, ?_, hto⟩
        · intro hm; apply hnm
          have hne_pair : (x, _root_.Link.Nd.Host.Action.multicastNs) ≠ (a, act) :=
            fun e => hxa (congrArg Prod.fst e)
          exact (List.mem_erase_of_ne hne_pair).mpr hm
        · intro hu; apply hnu
          have hne_pair : (x, _root_.Link.Nd.Host.Action.unicastNs) ≠ (a, act) :=
            fun e => hxa (congrArg Prod.fst e)
          exact (List.mem_erase_of_ne hne_pair).mpr hu
  · have hmem' : (x, act') ∈ n.owedNs := List.mem_of_mem_erase hmem
    by_cases hxa : x = a
    · subst hxa; simp at hto; omega
    · simp only [hxa, ↓reduceIte] at hto
      exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act', hmem', hto⟩))⟩
  · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨s0, hs0, hanyc, hres, hexp⟩)))⟩
  · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩

/-- The 4th (anycast NA) disjunct of `Overdue`, which is independent of `vars`,
`routers`, `dest`, `ras`, `retransChangedAt`, and `owedUp`. -/
def OverdueAnycastNa (n : _root_.Link.Calls.NdState) (t : Nat) : Prop :=
  n.ipv6Disabled = false ∧
  ∃ s0 ∈ n.owedNa, (n.own.any fun o => o.address == s0.target && o.anycast) = true ∧
    (_root_.Link.Nd.isUnspecified s0.ip.src = true ∨
      (n.cache s0.ip.src).any (·.reach != .incomplete) = true) ∧
    s0.received + _root_.Link.Nd.Host.maxAnycastDelayTime < t

theorem overdue_of_anycastNa {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState} {t : Nat}
    (h : OverdueAnycastNa n t) : n.Overdue c t :=
  ⟨h.1, Or.inr (Or.inr (Or.inr (Or.inl h.2)))⟩

theorem owedNs_reach_compat {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {x : _root_.Link.Nd.Ip6} {ex : _root_.Link.Nd.Host.Entry}
    (hcx : q.nd.cache x = some ex) :
    ((x, _root_.Link.Nd.Host.Action.multicastNs) ∈ q.nd.owedNs → ex.reach = .incomplete) ∧
    ((x, _root_.Link.Nd.Host.Action.unicastNs) ∈ q.nd.owedNs → ex.reach = .probe) := by
  have hfind : ∀ act, (x, act) ∈ q.nd.owedNs →
      ∃ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 ∧ ip6Of nb.address = x ∧
        readSolicit nb.want_ns = some act := by
    intro act hmem
    have hm' := inv.owedNs_perm.mem_iff.mp hmem
    rw [List.mem_filterMap] at hm'
    obtain ⟨nb, hnb, hfm⟩ := hm'
    by_cases hnz : nb.address = 0#u128
    · simp [hnz] at hfm
    · simp only [hnz, beq_iff_eq, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hfm
      obtain ⟨a', ha', hx, rfl⟩ := hfm
      exact ⟨nb, hnb, hnz, hx, ha'⟩
  have hnb_eq : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → ip6Of nb.address = x →
      readEntry nb.entry = ex := by
    intro nb hnb hnz hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnb
    have hlen8 : s.nd.cache.val.length = 8 := s.nd.cache.property
    have hi8 : i < 8 := by omega
    rw [inv.cache_eq x] at hcx
    cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = x)) with
    | none => rw [hf] at hcx; cases hcx
    | some nb0 =>
      rw [hf] at hcx; simp only [Option.bind_some] at hcx
      split at hcx
      · cases hcx
      simp only [Option.some.injEq] at hcx
      obtain ⟨hpred, j, hj, hj_eq, _⟩ := List.find?_eq_some_iff_getElem.mp hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpred
      have hj8 : j < 8 := by omega
      have hij : i = j := by
        by_contra hne
        have h1 := inv.cache_nodup i j hi8 hj8 hne _ _
          (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hnz (hj_eq ▸ hpred.1)
        exact h1 (ip6Of_inj (hx.trans (hj_eq ▸ hpred.2).symm))
      subst hij; rw [← hj_eq] at hcx; exact hcx
  refine ⟨?_, ?_⟩
  · intro hm
    obtain ⟨nb, hnb, hnz, hx, hws⟩ := hfind .multicastNs hm
    have hw : nb.want_ns = .Multicast := by cases h : nb.want_ns <;> simp [readSolicit, h] at hws; rfl
    have hcf := inv.cache_fields nb hnb hnz
    have hinc := hcf.2.2.2.2.2.1 hw
    have he := hnb_eq nb hnb hnz hx
    rw [← he]; simp [readEntry, hinc, readReach]
  · intro hu
    obtain ⟨nb, hnb, hnz, hx, hws⟩ := hfind .unicastNs hu
    have hw : nb.want_ns = .Unicast := by cases h : nb.want_ns <;> simp [readSolicit, h] at hws; rfl
    have hcf := inv.cache_fields nb hnb hnz
    have hne_inc := hcf.2.2.2.2.1 hw
    have hip := (hcf.2.2.2.2.2.2.1 (by rw [hw]; intro h; cases h)).2
    have hpr : nb.entry.reach = .Probe := by rcases hip with h | h; exact absurd h hne_inc; exact h
    have he := hnb_eq nb hnb hnz hx
    rw [← he]; simp [readEntry, hpr, readReach]

theorem overdue_after_raLearn_or_na {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {t : Nat} {src : _root_.Link.Nd.Ip6} {slla : Option _root_.Link.Eth.Mac}
    (h : (q.nd.setObservedEntry t src (_root_.Link.Nd.Host.raLearn slla (q.nd.cache src)) false).Overdue c t) :
    q.nd.Overdue c t ∨
    OverdueAnycastNa (q.nd.setObservedEntry t src (_root_.Link.Nd.Host.raLearn slla (q.nd.cache src)) false) t := by
  let e' := _root_.Link.Nd.Host.raLearn slla (q.nd.cache src)
  have he'_reach : ∀ ex, e' = some ex →
      ex.reach = .stale ∨ (∃ ex0, q.nd.cache src = some ex0 ∧ ex0.reach = ex.reach) := by
    intro ex hex
    simp only [e', _root_.Link.Nd.Host.raLearn] at hex
    cases hc : q.nd.cache src with
    | none =>
      rw [hc] at hex
      cases slla with
      | none => simp at hex
      | some m => simp at hex; subst hex; exact Or.inl rfl
    | some en =>
      rw [hc] at hex
      cases slla with
      | none => simp at hex; subst hex; exact Or.inr ⟨en, rfl, rfl⟩
      | some m =>
        simp only at hex
        split at hex
        · cases hex; exact Or.inr ⟨en, rfl, rfl⟩
        · cases hex; exact Or.inl rfl
  rcases h with ⟨hen, h1 | ⟨x, ex, hcx, hbody⟩ | ⟨x, act, hmem, hto⟩ | hna⟩
  · exact Or.inl ⟨hen, Or.inl h1⟩
  · left
    by_cases hxs : x = src
    · subst hxs
      simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, ↓reduceIte, Bool.or_false, true_and] at hcx hbody
      rcases he'_reach ex hcx with hst | ⟨ex0, hcx0, hreq⟩
      · rcases hbody with ⟨hd, _⟩ | ⟨hinc | hpr, _⟩
        · rw [hst] at hd; cases hd
        · rw [hst] at hinc; cases hinc
        · rw [hst] at hpr; cases hpr
      · have hnotmoved : decide ((q.nd.cache x).map (·.reach) ≠ (_root_.Link.Nd.Host.raLearn slla (q.nd.cache x)).map (·.reach)) = false := by
          have hcx'' : _root_.Link.Nd.Host.raLearn slla (some ex0) = some ex := hcx0 ▸ hcx
          simp [hcx0, hcx'', hreq]
        simp only [hnotmoved, ↓reduceIte] at hbody
        refine ⟨hen, Or.inr (Or.inl ⟨x, ex0, hcx0, ?_⟩)⟩
        rcases hbody with ⟨hd, hto⟩ | ⟨hreach, hnm, hnu, hto⟩
        · exact Or.inl ⟨hreq.trans hd, hto⟩
        · right
          have hcompat := owedNs_reach_compat inv hcx0
          refine ⟨by rw [hreq]; exact hreach, ?_, ?_, hto⟩
          · intro hm
            have hinc0 := hcompat.1 hm
            apply hnm; rw [List.mem_filter]; refine ⟨hm, ?_⟩
            simp [hcx, ← hreq, hinc0]
          · intro hu
            have hpr0 := hcompat.2 hu
            apply hnu; rw [List.mem_filter]; refine ⟨hu, ?_⟩
            simp [hcx, ← hreq, hpr0]
    · simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hxs, ↓reduceIte, false_and] at hcx hbody
      refine ⟨hen, Or.inr (Or.inl ⟨x, ex, hcx, ?_⟩)⟩
      rcases hbody with hdel | ⟨hreach, hnm, hnu, hto⟩
      · exact Or.inl hdel
      · right
        refine ⟨hreach, ?_, ?_, hto⟩
        · intro hm; apply hnm; rw [List.mem_filter]; exact ⟨hm, by simp [hxs]⟩
        · intro hu; apply hnu; rw [List.mem_filter]; exact ⟨hu, by simp [hxs]⟩
  · left
    simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem hto
    by_cases hxs : x = src
    · subst hxs
      by_cases hmv : decide ((q.nd.cache x).map (·.reach) ≠ (_root_.Link.Nd.Host.raLearn slla (q.nd.cache x)).map (·.reach)) = true
      · simp only [hmv, Bool.true_or, true_and, ↓reduceIte] at hto
        omega
      · simp only [Bool.not_eq_true] at hmv
        simp only [hmv, Bool.false_or, and_false, ↓reduceIte] at hto
        exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hmem.1, hto⟩))⟩
    · simp only [hxs, false_and, ↓reduceIte] at hto
      exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hmem.1, hto⟩))⟩
  · rcases hna with hna | hro
    · exact Or.inr ⟨hen, hna⟩
    · exact Or.inl ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr hro)))⟩

/-- Lift a run of `collect` / `nsUnsendable` steps at time `t` across RA field
updates (`vars`, `routers`, `dest`, `ras`, `retransChangedAt`, `owedUp`,
`missedDeadline`), preserving `q₂.nd.missedDeadline = true → m2 = true` whenever
every `Overdue` condition in `q₁` is already accounted for by `q₁.nd.missedDeadline`
or `OverdueAnycastNa q₁.nd t`. -/
theorem lift_runs_ra_fields {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (vars' : _root_.Link.Nd.Host.Variables)
    (routers' : _root_.Link.Nd.Ip6 → Option Nat)
    (dest' : _root_.Link.Nd.Host.DestinationCache)
    (ras' : List Nat) (rca' : Nat) (owedUp' : List _root_.Link.Calls.Up)
    (m0 : Bool) (hm0 : q₁.nd.missedDeadline = true → m0 = true)
    (hov1 : q₁.nd.Overdue c t → q₁.nd.missedDeadline = true ∨ OverdueAnycastNa q₁.nd t)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es, (∃ a, e = .collect t a) ∨ (∃ a act, e = .nsUnsendable t a act)) :
    ∃ m2 : Bool, (q₂.nd.missedDeadline = true → m2 = true) ∧
      (q₂.nd.Overdue c t → q₂.nd.missedDeadline = true ∨ OverdueAnycastNa q₂.nd t) ∧
      Machines.Rfc.Runs
        (fun x => x = { q₁ with nd := { q₁.nd with
          vars := vars', routers := routers', dest := dest',
          ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m0 } })
        (_root_.Link.Calls.Step c) es
        { q₂ with nd := { q₂.nd with
          vars := vars', routers := routers', dest := dest',
          ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m2 } } := by
  induction hrun with
  | nil h => subst h; exact ⟨m0, hm0, hov1, .nil rfl⟩
  | snoc hpre hstep ih =>
    have hk_pre := fun e he => hkind e (List.mem_append_left _ he)
    have hk_e := hkind _ (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨m1, hm1, hovm, hrun1⟩ := ih hk_pre
    rcases hk_e with ⟨a, rfl⟩ | ⟨a, act, rfl⟩
    · replace hstep := LinkStep.collect_iff.mp hstep; obtain ⟨en, m, hstep⟩ := hstep; have hclk := hstep.clock_le; have hca := hstep.cache_eq; have hreach := hstep.collectable; have hmiss := hstep.missed; have hq' := hstep.next
      rename_i qm qn
      let qm_ra : _root_.Link.Calls.State := { qm with nd := { qm.nd with
        vars := vars', routers := routers', dest := dest',
        ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m1 } }
      obtain ⟨m2, hm2⟩ := _root_.Link.Calls.exists_missedAt c qm_ra.nd t
      refine ⟨m2, ?_, ?_, .snoc hrun1 (LinkStep.collect_iff.mpr ⟨en, m2, { clock_le := hclk, cache_eq := hca, collectable := hreach, missed := hm2, next := ?_ }⟩)⟩
      · intro hqn
        subst hq'
        have hm_t : m = true := hqn
        rcases hmiss.mp hm_t with hmd | hov
        · exact hm2.mpr (Or.inl (hm1 hmd))
        · rcases hovm hov with hmd | hna
          · exact hm2.mpr (Or.inl (hm1 hmd))
          · exact hm2.mpr (Or.inr (overdue_of_anycastNa hna))
      · intro hovn
        subst hq'
        left
        exact hmiss.mpr (Or.inr (overdue_after_collect hovn))
      · subst hq'; rfl
    · replace hstep := LinkStep.nsUnsendable_iff.mp hstep; obtain ⟨m, hstep⟩ := hstep; have hclk := hstep.clock_le; have hen := hstep.ipv6_on; have hmem := hstep.owed; have hnoa := hstep.unassigned; have hmiss := hstep.missed; have hq' := hstep.next
      rename_i qm qn
      let qm_ra : _root_.Link.Calls.State := { qm with nd := { qm.nd with
        vars := vars', routers := routers', dest := dest',
        ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m1 } }
      obtain ⟨m2, hm2⟩ := _root_.Link.Calls.exists_missedAt c qm_ra.nd t
      refine ⟨m2, ?_, ?_, .snoc hrun1 (LinkStep.nsUnsendable_iff.mpr ⟨m2, { clock_le := hclk, ipv6_on := hen, owed := hmem, unassigned := hnoa, missed := hm2, next := ?_ }⟩)⟩
      · intro hqn
        subst hq'
        have hm_t : m = true := hqn
        rcases hmiss.mp hm_t with hmd | hov
        · exact hm2.mpr (Or.inl (hm1 hmd))
        · rcases hovm hov with hmd | hna
          · exact hm2.mpr (Or.inl (hm1 hmd))
          · exact hm2.mpr (Or.inr (overdue_of_anycastNa hna))
      · intro hovn
        subst hq'
        left
        exact hmiss.mpr (Or.inr (overdue_after_nsUnsendable hovn))
      · subst hq'; rfl

end LinkLayerNdRecv
