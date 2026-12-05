import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `dad_timer_spec`, `timers_loop0_spec`, `neighbour_timer_failed_readback`, `LinkStateFields`, `linkOfFields`, `timers_loop2_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqTargetLink_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-- What `dad_timer_spec` gives about `s'`, `es`, `q'`. -/
structure DadTimerSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (at' : Usize) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.dad_timer Mem s s.now at' = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  frame : s' = { s with
      nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len }
  own_other : (∀ j < s.nd.own_len.val, j ≠ at'.val → s'.nd.own.val[j]? = s.nd.own.val[j]?)
  own_post : (∀ o', s'.nd.own.val[at'.val]? = some o' →
      o'.state = .Tentative →
      o'.dad.sent.val = 0 ∨ s.now.val < o'.last.val + s.nd.retrans_ms.val)
  inv : StateInv c s' q'

/-- Full spec for `discovery.Link.dad_timer`: when DAD completes (unique) and `owed_up_len < 16`,
transitions `own[at']` to `.Assigned`, enqueues the report, emits silent `Step.dadEnd`, and
preserves `StateInv`. -/
theorem dad_timer_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (at' : Usize) (hat : at'.val < s.nd.own_len.val)
    (o : nd.Own) (ho : s.nd.own.val[at'.val]? = some o) (hst : o.state = .Tentative) :
    ∃ s' es q', DadTimerSpecPost c s q at' s' es q' := by
  have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  obtain ⟨o0, ho0, ho0v⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
  have ho0_eq : o0 = o := by
    have h := List.getElem?_eq_getElem (by rw [hown4]; exact hat4 : at'.val < s.nd.own.val.length)
    rw [ho] at h; simp only [Array.val_to_slice] at ho0v; rw [ho0v]; exact Option.some.inj h.symm
  rw [ho0_eq] at ho0
  have htr : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by
    rw [inv.dad_one]; exact from_u32_u8_one
  obtain ⟨v, hv_exec, hv_rfc⟩ := LinkStationSend.ok_of_spec
    (LinkNdHostRfc.dad_done_rfc 1#u32 s.nd.retrans_ms o.last s.now o.dad)
  obtain ⟨hsent_le1, _, hstarted_le, hsent0, hsent1⟩ := inv.own_dad_inv at'.val hat o ho hst
  have h1_u32 : (1#u32).val = 1 := rfl
  have hc_tr1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
  by_cases hv_u : v = .Unique
  · rw [hv_u] at hv_rfc
    have hdone : o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val := by
      dsimp only [_root_.Link.Nd.Host.dadDone] at hv_rfc
      rw [h1_u32] at hv_rfc
      split_ifs at hv_rfc with hcond
      exact hcond
    obtain ⟨hdad_times, _, _⟩ := hsent1 hdone.1
    obtain ⟨⟨o1, hb1⟩, hm1, ho1v, hb1v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_mut_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
    have ho1_eq : o1 = o := by
      have h := List.getElem?_eq_getElem (by rw [hown4]; exact hat4 : at'.val < s.nd.own.val.length)
      rw [ho] at h; simp only [Array.val_to_slice] at ho1v; rw [ho1v]; exact Option.some.inj h.symm
    let o_mid : nd.Own := { o with state := .Assigned }
    let t_mid : Std.Array nd.Own 4#usize := arrayMutBack s.nd.own (hb1 { o1 with state := .Assigned })
    have ht_mid_val : t_mid.val = s.nd.own.val.set at'.val o_mid := by
      have hb : (hb1 { o1 with state := .Assigned }).val = s.nd.own.val.set at'.val o_mid := by
        rw [show hb1 { o1 with state := .Assigned } = s.nd.own.to_slice.set at' { o1 with state := .Assigned } from
            congrFun hb1v _, slice_set_val, Array.val_to_slice, ho1_eq]
      exact (arrayMutBack_val s.nd.own _ (by rw [hb, List.length_set, hown4]; rfl)).trans hb
    obtain ⟨⟨o2, hb2⟩, hm2, ho2v, hb2v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_mut_usize_spec t_mid.to_slice at' (by simp [Slice.length, Array.val_to_slice, t_mid.property]; exact hat4))
    have ho2_eq : o2 = o_mid := by
      simp only [Array.val_to_slice] at ho2v
      rw [ho2v]; simp only [ht_mid_val, List.getElem_set_self]
    let o_new : nd.Own := { o with state := .Assigned, deadline := core.num.U64.MAX }
    let t1 : Std.Array nd.Own 4#usize := arrayMutBack t_mid (hb2 { o2 with deadline := core.num.U64.MAX })
    have ht1_val : t1.val = s.nd.own.val.set at'.val o_new := by
      have hb : (hb2 { o2 with deadline := core.num.U64.MAX }).val = s.nd.own.val.set at'.val o_new := by
        rw [show hb2 { o2 with deadline := core.num.U64.MAX } = t_mid.to_slice.set at' { o2 with deadline := core.num.U64.MAX } from
            congrFun hb2v _, slice_set_val, Array.val_to_slice, ht_mid_val, List.set_set, ho2_eq]
      exact (arrayMutBack_val t_mid _ (by rw [hb, List.length_set, hown4]; rfl)).trans hb
    let gen1 := core.num.U64.wrapping_add s.nd.generation 1#u64
    let s1_pre : ArrayLink := { s with nd := { s.nd with own := t1, generation := gen1 } }
    obtain ⟨b_up, s', owe_up_any_post⟩ := owe_up_any_spec s1_pre
      (OwedUp.Address (.Assigned o.address)) inv.owed_up_start_lt inv.owed_up_len_le
    have howe := owe_up_any_post.run
    have hs'_ust := owe_up_any_post.start_eq
    have hs'_ulen := owe_up_any_post.len_le
    have hs'_eq := owe_up_any_post.frame
    have hs'_ring := owe_up_any_post.ring
    have hdad_exec : discovery.Link.dad_timer Mem s s.now at' = ok s' := by
      unfold discovery.Link.dad_timer
      simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok, ho0, lift, htr, hv_exec, hv_u,
        ↓reduceIte, mem_own_mut, array_as_mut_eq, uncurry_apply_pair, hm1]
      change (do
        let (o2_, as_mut_back1) ← Slice.index_mut_usize t_mid.to_slice at'
        let (_, self1) ← Link.owe_up Mem { s with nd := { s.nd with
            own := arrayMutBack t_mid (as_mut_back1 { o2_ with deadline := core.num.U64.MAX }),
            generation := gen1 } } (OwedUp.Address (.Assigned o.address))
        ok self1) = ok s'
      rw [hm2]; simp only [Std.bind_ok, uncurry_apply_pair]
      change (do let (_, self1) ← Link.owe_up Mem s1_pre _; ok self1) = ok s'
      rw [howe, Std.bind_ok]; simp only [uncurry_apply_pair]
    -- Build RFC `Step.dadEnd`
    obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
    let own' : List _root_.Link.Nd.Host.OwnAddress := q.nd.own.map (fun x =>
      if x.address = ip6Of o.address then { x with status := .assigned false } else x)
    let n' : _root_.Link.Calls.NdState := { q.nd with
      own := own', owedUp := _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp [.report (.assigned (bytes16 o.address))] }
    let q' : _root_.Link.Calls.State := { q with
      nd := { n' with dadFinished := n'.dadFinished ++ [s.now.val], missedDeadline := m } }
    have hstep : _root_.Link.Calls.Step c q (.dadEnd s.now.val (ip6Of o.address)) q' := by
      have htest := own_test_some inv at'.val hat o ho hst
      have hdad_done : _root_.Link.Nd.Host.dadDone c.transmits q.nd.vars.retransTimer
          ((q.nd.dadTimes (ip6Of o.address)).getLast?.getD 0) s.now.val ⟨o.dad.sent.val, o.dad.received.val⟩ = .unique := by
        rw [hc_tr1, inv.vars_eq, hdad_times]
        simp only [List.getLast?_singleton, Option.getD_some, _root_.Link.Nd.Host.dadDone, hdone.1, hdone.2, and_self, ↓reduceIte]
      have hends : q.nd.Ends c (ip6Of o.address) .unique n' := by
        refine ⟨own', [.assigned (ip6Of o.address).toList], ⟨false, (fun h => by cases h), rfl, rfl⟩, ?_⟩
        dsimp only [n']
        rw [inv.ipv6_enabled, ip6Of_toList]; rfl
      have hmd_or : (n'.missedDeadline || m) = m := by
        have hmono : q.nd.missedDeadline = true → m = true := fun h => hm.mpr (Or.inl h)
        cases hm0 : q.nd.missedDeadline with
        | false => rfl
        | true => simp [n', hm0, hmono hm0]
      refine LinkStep.dadEnd_iff.mpr ⟨⟨o.dad.sent.val, o.dad.received.val⟩, n', m, { clock_le := by rw [inv.clock_eq], test_eq := htest, done := hdad_done, ends := hends, missed := hm, next := ?_ }⟩
      dsimp only [q']; rw [state_at_self q s.now.val inv.clock_eq, hmd_or]
    have hs'_nd : s'.nd = { s.nd with own := t1, generation := gen1 } := by rw [hs'_eq]
    have hs'_keep : s' = { s with
        nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } := by
      rw [hs'_eq]
    have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
    have hown_take' : t1.val.take s.nd.own_len.val = (s.nd.own.val.take s.nd.own_len.val).set at'.val o_new := by
      rw [ht1_val, List.take_set]
    have hown_eq' : q'.nd.own = (s'.nd.own.val.take s'.nd.own_len.val).filterMap (fun x =>
        match x.state with
        | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
        | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
        | .Duplicate => none) := by
      rw [hs'_nd]; dsimp only [q', n', own']; rw [hown_take', inv.own_eq]
      exact (own_filterMap_set_assigned (s.nd.own.val.take s.nd.own_len.val) at'.val o core.num.U64.MAX
        (by rw [List.length_take, hown4]; omega) (by rw [List.getElem?_take_of_lt hat]; exact ho) inv.own_nodup hst).symm
    have hany_eq : ∀ a : _root_.Link.Nd.Ip6,
        (q'.nd.own.any fun x => x.address == a && x.anycast) = (q.nd.own.any fun x => x.address == a && x.anycast) := by
      intro a; dsimp only [q', n', own']
      rw [List.any_map]; congr 1; funext x; dsimp only [Function.comp_def]; split_ifs <;> rfl
    have hass_mono : ∀ a : _root_.Link.Nd.Ip6, q.nd.assigned a = true → q'.nd.assigned a = true := by
      intro a ha; unfold _root_.Link.Calls.NdState.assigned at ha ⊢
      obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp ha
      dsimp only [q', n', own']
      refine List.any_eq_true.mpr ⟨if x.address = ip6Of o.address then { x with status := .assigned false } else x,
        List.mem_map_of_mem hx, ?_⟩
      split_ifs with heq
      · simp only [Bool.and_eq_true, beq_iff_eq] at hxp ⊢; exact ⟨hxp.1, trivial⟩
      · exact hxp
    refine ⟨s', [.dadEnd s.now.val (ip6Of o.address)], q', hdad_exec, runs_single_step hstep,
      fun e he => by simp at he; subst he; exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩,
      hs'_keep, ?_, ?_, ?_⟩
    · intro j hj hne; rw [hs'_nd]; dsimp only; rw [ht1_val, List.getElem?_set_ne (Ne.symm hne)]
    · intro o' ho' hst'; rw [hs'_nd] at ho'; dsimp only at ho'
      rw [ht1_val, List.getElem?_set_self (by rw [hown4]; exact hat4)] at ho'
      cases ho'; cases hst'
    · exact
        { hinv_m with
          medium := by rw [hs'_eq]; exact inv.medium
          station_hw := by rw [hs'_eq]; exact inv.station_hw
          station_mac := by rw [hs'_eq]; exact inv.station_mac
          station_timeout := by rw [hs'_eq]; exact inv.station_timeout
          station_broadcasts := by rw [hs'_eq]; exact inv.station_broadcasts
          nb_arp_unresolved_wanted := by rw [hs'_eq]; exact inv.nb_arp_unresolved_wanted
          nb_arp_attempts := by rw [hs'_eq]; exact inv.nb_arp_attempts
          nb_arp_waiting := by rw [hs'_eq]; exact inv.nb_arp_waiting
          nb_arp_cooldown := by rw [hs'_eq]; exact inv.nb_arp_cooldown
          keep_ms_eq := by rw [hs'_eq]; exact inv.keep_ms_eq
          transmits_eq := by rw [hs'_nd]; exact inv.transmits_eq
          dad_one := by rw [hs'_nd]; exact inv.dad_one
          loopback_s := by rw [hs'_nd]; exact inv.loopback_s
          clock_eq := by rw [hs'_eq]; exact inv.clock_eq
          addrs4_len := by rw [hs'_eq]; exact inv.addrs4_len
          addrs4_nodup := by rw [hs'_eq]; exact inv.addrs4_nodup
          addrs4_eq := by rw [hs'_eq]; exact inv.addrs4_eq
          nb_nodup := by rw [hs'_eq]; exact inv.nb_nodup
          nb_resolved_in_table := by rw [hs'_eq]; exact inv.nb_resolved_in_table
          table_in_nb := by rw [hs'_eq]; exact inv.table_in_nb
          table_pro := by rw [hs'_eq]; exact inv.table_pro
          asked_bound := by rw [hs'_eq]; exact inv.asked_bound
          nb_asked_le := by rw [hs'_eq]; exact inv.nb_asked_le
          unheld_le := by rw [hs'_eq]; exact inv.unheld_le
          arp_due_bound := by rw [hs'_eq]; exact inv.arp_due_bound
          nb_want_unicast := by rw [hs'_eq]; exact inv.nb_want_unicast
          owed_start_lt := by rw [hs'_eq]; exact inv.owed_start_lt
          owed_len_le := by rw [hs'_eq]; exact inv.owed_len_le
          owed_arp_rel := by rw [hs'_eq]; exact inv.owed_arp_rel
          owed_nd_rel := by
            obtain ⟨dr, lv, hp, hd, hl⟩ := inv.owed_nd_rel
            refine ⟨dr, lv, hp, fun x hx => ?_, ?_⟩
            · rcases hd x hx with hmd | ⟨ha, hb, hc⟩
              · exact Or.inl (hm.mpr (Or.inl hmd))
              · exact Or.inr ⟨by rw [hany_eq]; exact ha, hb, by rw [hs'_eq]; exact hc⟩
            · rw [hs'_eq]; dsimp only [s1_pre]
              refine hl.imp fun out sol hrel => ?_
              have hany_n : ndNaAnycastOf q'.nd.own sol = ndNaAnycastOf q.nd.own sol := by
                simpa only [ndNaAnycastOf] using hany_eq sol.target
              have hrep_n : ndNaReplyOf q'.nd.own s.address sol = ndNaReplyOf q.nd.own s.address sol := by
                simp only [ndNaReplyOf, hany_n]
              exact {
                received_le := hrel.received_le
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
                anycast_at_ok := by rw [hany_n]; exact hrel.anycast_at_ok
                target_assigned := hass_mono sol.target hrel.target_assigned
                target_nonmcast := hrel.target_nonmcast
                target_nonzero := hrel.target_nonzero
                src_nonloopback := hrel.src_nonloopback
                src_nonmcast := hrel.src_nonmcast
                icmp_type := hrel.icmp_type
                icmp_valid := hrel.icmp_valid
                icmp_target := hrel.icmp_target }
          owed_up_start_lt := by rw [hs'_ust]; exact inv.owed_up_start_lt
          owed_up_len_le := hs'_ulen
          owed_up_eq := by
            dsimp only [q', n']
            rw [hs'_ring]; dsimp only [s1_pre]
            rw [inv.maxOwedUp_eq, ← inv.owed_up_eq]; rfl
          own_len_le := by rw [hs'_nd]; exact inv.own_len_le
          own_nonzero := by
            intro j hj x hx; rw [hs'_nd] at hj hx; dsimp only at hj hx; rw [ht1_val] at hx
            by_cases hja : j = at'.val
            · subst hja; rw [List.getElem?_set_self (by rw [hown4]; exact hat4)] at hx; cases hx
              exact inv.own_nonzero at'.val hat o ho
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hx; exact inv.own_nonzero j hj x hx
          own_nodup := by
            rw [hs'_nd]; dsimp only; rw [hown_take', List.map_set]
            have haddr_eq : (s.nd.own.val.take s.nd.own_len.val).map nd.Own.address =
                ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).set at'.val o_new.address := by
              refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
              by_cases hja : j = at'.val
              · subst hja; rw [List.getElem_set_self]
                have hget : (s.nd.own.val.take s.nd.own_len.val)[at'.val]? = some o := by
                  rw [List.getElem?_take_of_lt hat]; exact ho
                have hget2 := List.getElem?_eq_getElem (by rw [List.length_take, hown4]; omega : at'.val < (s.nd.own.val.take s.nd.own_len.val).length)
                rw [hget] at hget2; simp only [List.getElem_map, Option.some.injEq] at hget2 ⊢
                rw [← hget2]
              · rw [List.getElem_set_ne (Ne.symm hja)]
            rw [← haddr_eq]; exact inv.own_nodup
          own_eq := hown_eq'
          dups_mem := by
            intro a; rw [inv.dups_mem a, hs'_nd]; dsimp only; rw [hown_take']
            constructor
            · rintro ⟨x, hx, hxd, hxa⟩
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
              have hj_lt : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
              by_cases hja : j = at'.val
              · subst hja
                have hget := List.getElem?_eq_getElem hj
                rw [List.getElem?_take_of_lt hat, ho, Option.some.injEq] at hget
                rw [← hget, hst] at hxd; cases hxd
              · refine ⟨(s.nd.own.val.take s.nd.own_len.val)[j]'hj, ?_, hxd, hxa⟩
                have hms : ((s.nd.own.val.take s.nd.own_len.val).set at'.val o_new)[j]'(by rw [List.length_set]; exact hj) =
                    (s.nd.own.val.take s.nd.own_len.val)[j]'hj := List.getElem_set_ne (Ne.symm hja) _
                have hmem := List.getElem_mem (l := (s.nd.own.val.take s.nd.own_len.val).set at'.val o_new) (n := j) (by rw [List.length_set]; exact hj)
                rw [hms] at hmem; exact hmem
            · rintro ⟨x, hx, hxd, hxa⟩
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
              by_cases hja : j = at'.val
              · subst hja; rw [List.getElem_set_self] at hxd; cases hxd
              · rw [List.getElem_set_ne (Ne.symm hja)] at hxd hxa
                exact ⟨_, List.getElem_mem (by rw [List.length_set] at hj; exact hj), hxd, hxa⟩
          own_dad_inv := by
            intro j hj x hx hxs; rw [hs'_nd] at hj hx; dsimp only at hj hx; rw [ht1_val] at hx
            by_cases hja : j = at'.val
            · subst hja; rw [List.getElem?_set_self (by rw [hown4]; exact hat4)] at hx; cases hx; cases hxs
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hx
              have hnow : s'.now = s.now := by rw [hs'_eq]
              have hrt : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_nd]
              rw [hnow, hrt]; exact inv.own_dad_inv j hj x hx hxs
          own_refused_inv := by
            intro j hj x hx hxs; rw [hs'_nd] at hj hx; dsimp only at hj hx; rw [ht1_val] at hx
            by_cases hja : j = at'.val
            · subst hja; rw [List.getElem?_set_self (by rw [hown4]; exact hat4)] at hx; cases hx; cases hxs
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hx
              have hnow : s'.now = s.now := by rw [hs'_eq]
              rw [hnow]; exact inv.own_refused_inv j hj x hx hxs
          active_count_lt := by rw [hs'_nd]; exact inv.active_count_lt
          cache_nodup := by rw [hs'_nd]; exact inv.cache_nodup
          cache_nonmcast := by rw [hs'_nd]; exact inv.cache_nonmcast
          cache_eq := by rw [hs'_nd]; exact inv.cache_eq
          cache_fields := by
            intro n hn hnz; rw [hs'_nd] at hn
            have hdl : cacheDeadline s'.nd n = cacheDeadline s.nd n := by unfold cacheDeadline; rw [hs'_nd]
            have hnow : s'.now = s.now := by rw [hs'_eq]
            rw [hdl, hnow]; exact inv.cache_fields n hn hnz
          cache_failed := by rw [hs'_nd]; exact inv.cache_failed
          nd_cooldown := by
            have clock : s'.now = s.now := by rw [hs'_eq]
            rw [hs'_nd, clock]
            exact inv.nd_cooldown
          owedNs_perm := by rw [hs'_nd]; exact inv.owedNs_perm
          nsTimes_bound := by rw [hs'_nd]; exact inv.nsTimes_bound
          ns_unheld_le := by rw [hs'_nd, show s'.now = s.now by rw [hs'_eq]]; exact inv.ns_unheld_le
          cache_spaced_le_since := by rw [hs'_nd]; exact inv.cache_spaced_le_since
          retransChangedAt_le := by rw [show s'.now = s.now by rw [hs'_eq]]; exact inv.retransChangedAt_le
          routers_nodup := by rw [hs'_nd]; exact inv.routers_nodup
          routers_eq := by rw [hs'_nd]; exact inv.routers_eq
          routers_fields := by rw [hs'_nd, show s'.now = s.now by rw [hs'_eq]]; exact inv.routers_fields
          dests_nodup := by rw [hs'_nd]; exact inv.dests_nodup
          dests_nonmcast := by rw [hs'_nd]; exact inv.dests_nonmcast
          dest_next_lt := by rw [hs'_nd]; exact inv.dest_next_lt
          dests_eq := by rw [hs'_nd]; exact inv.dests_eq
          vars_eq := by rw [hs'_nd]; exact inv.vars_eq
          mtu_bounds := by rw [hs'_nd]; exact inv.mtu_bounds
          retrans_bounds := by rw [hs'_nd]; exact inv.retrans_bounds
          reachable_bounds := by rw [hs'_nd]; exact inv.reachable_bounds
          enabled_eq := by rw [hs'_nd]; exact inv.enabled_eq
          enabled_inv := by rw [hs'_nd, show s'.now = s.now by rw [hs'_eq]]; exact inv.enabled_inv
          rs_len := by rw [hs'_nd, show s'.now = s.now by rw [hs'_eq]]; exact inv.rs_len
          rs_last := by rw [hs'_nd, show s'.now = s.now by rw [hs'_eq]]; exact inv.rs_last
          rs_solicit_at := by rw [hs'_nd]; exact inv.rs_solicit_at
          due_bound := by
            obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
            have hdue_eq : s'.due = s.due := by rw [hs'_eq]
            refine ⟨by rw [hdue_eq, hs'_nd]; exact d1, ?_, by rw [hdue_eq, hs'_nd]; exact d3,
              by rw [hdue_eq, hs'_nd]; exact d4⟩
            intro j hj x hx hxs; rw [hs'_nd] at hj hx; dsimp only at hj hx; rw [ht1_val] at hx
            by_cases hja : j = at'.val
            · subst hja; rw [List.getElem?_set_self (by rw [hown4]; exact hat4)] at hx; cases hx; cases hxs
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hx; rw [hdue_eq]; exact d2 j hj x hx hxs }
  · -- `verdict ≠ .Unique`: no-op!
    have hdad_exec : discovery.Link.dad_timer Mem s s.now at' = ok s := by
      unfold discovery.Link.dad_timer
      simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok, ho0, lift, htr, hv_exec]
      cases hv : v with
      | Pending | Duplicate => simp [Std.bind_ok]
      | Unique => exact absurd hv hv_u
    refine ⟨s, [], q, hdad_exec, .nil rfl, by simp, rfl, fun _ _ _ => rfl, ?_, inv⟩
    intro o' ho' _
    rw [ho, Option.some.injEq] at ho'; subst ho'
    dsimp only [_root_.Link.Nd.Host.dadDone] at hv_rfc
    rw [h1_u32] at hv_rfc
    split_ifs at hv_rfc with hcond
    · cases hv : v <;> simp [hv] at hv_rfc hv_u
    · by_cases hs0 : o.dad.sent.val = 0
      · exact Or.inl hs0
      · right; have hs1 : o.dad.sent.val = 1 := by omega
        by_contra hle; exact hcond ⟨hs1, by omega⟩

/-- What `timers_loop0_spec` gives about `s'`, `es`, `q'`. -/
structure TimersLoop0SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (at' : Usize) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.timers_loop0 Mem s s.now at' = ok
      (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
       s'.neighbours, s'.keep_ms, s'.nd.own, s'.nd.own_len,
       s'.nd.cache, s'.nd.routers, s'.nd.base_reachable_ms,
       s'.nd.reachable_ms, s'.nd.retrans_ms, s'.nd.cur_hop_limit,
       s'.nd.link_mtu, s'.nd.dad_transmits, s'.nd.loopback,
       s'.nd.solicitations, s'.nd.solicit_at, s'.nd.seed,
       s'.nd.generation, s'.nd.dests, s'.nd.enabled, s'.nd.enabled_at,
       s'.nd.rs_delay, s'.nd.last_rs, s'.nd.ns_unheld, s'.nd.dest_next,
       s'.owed, s'.owed_start, s'.owed_len, s'.owed_up,
       s'.owed_up_start, s'.owed_up_len, s'.now, s'.due,
       s'.unheld_since, s'.arp_due)
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  frame : s' = { s with
      nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len }
  inv : StateInv c s' q'

/-- Loop invariant for `discovery.Link.timers_loop0`. -/
theorem timers_loop0_spec {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (at' : Usize),
      at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = k →
      ∃ s' es q', TimersLoop0SpecPost c s q at' s' es q' := by
  intro k
  induction k with
  | zero =>
    intro s q inv at' hle hdiff
    have hge : ¬ (at' < s.nd.own_len) := fun h => by have : at'.val < s.nd.own_len.val := h; omega
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, inv⟩
    rw [discovery.Link.timers_loop0, ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro s q inv at' hle hdiff
    have hlt_nat : at'.val < s.nd.own_len.val := by omega
    have hlt : at' < s.nd.own_len := hlt_nat
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
    have ho_get : s.nd.own.val[at'.val]? = some o := by
      rw [List.getElem?_eq_getElem (by rw [hown4]; exact hat4)]; simp only [Array.val_to_slice] at hov; rw [hov]
    have hstep1 : ∃ s1 es1 q1,
        (do
          let b ← match o.state with | .Tentative => ok true | .Assigned => ok false | .Duplicate => ok false
          if b && (o.deadline <= s.now) then discovery.Link.dad_timer Mem s s.now at' else ok s) = ok s1 ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        s1 = { s with
          nd := { s.nd with own := s1.nd.own, generation := s1.nd.generation }
          owed_up := s1.owed_up, owed_up_len := s1.owed_up_len } ∧
        StateInv c s1 q1 := by
      cases hst : o.state with
      | Tentative =>
        by_cases hdl : o.deadline ≤ s.now
        · obtain ⟨s1, es1, q1, dad_timer_post⟩ := dad_timer_spec inv at' hlt_nat o ho_get hst
          have hdad := dad_timer_post.run
          have hr1 := dad_timer_post.runs
          have hs1 := dad_timer_post.silent
          have h1eq := dad_timer_post.frame
          have hinv1 := dad_timer_post.inv
          refine ⟨s1, es1, q1, ?_, hr1, hs1, h1eq, hinv1⟩
          have hd_dl : decide (o.deadline ≤ s.now) = true := decide_eq_true hdl
          simp only [Std.bind_ok, Bool.true_and, hd_dl, ↓reduceIte, hdad]
        · refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, inv⟩
          have hd_dl : decide (o.deadline ≤ s.now) = false := decide_eq_false hdl
          simp only [Std.bind_ok, Bool.true_and, hd_dl, Bool.false_eq_true, ↓reduceIte]
      | Assigned | Duplicate =>
        exact ⟨s, [], q, by simp [Std.bind_ok], .nil rfl, by simp, rfl, inv⟩
    obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_eq, hinv1⟩ := hstep1
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hs1_len : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    have hat1_val : at1.val = at'.val + 1 := by simpa using hat1v
    obtain ⟨s', es2, q', hloop2, hruns2, hsil2, hs'_eq, hinv'⟩ :=
      ih hinv1 at1 (by rw [hs1_len]; omega) (by rw [hs1_len]; omega)
    refine ⟨s', es1 ++ es2, q', ?_, runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_now ▸ hsil2 e h),
      by rw [hs'_eq, hs1_eq], hinv'⟩
    rw [discovery.Link.timers_loop0, ite_eq_left hlt]
    simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok, ho]
    cases hst : o.state <;> simp only [hst, Std.bind_ok, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hs1_exec ⊢
    · by_cases hdl : o.deadline ≤ s.now
      · have hd_dl : decide (o.deadline ≤ s.now) = true := decide_eq_true hdl
        simp only [hd_dl, ↓reduceIte] at hs1_exec ⊢
        rw [hs1_exec, Std.bind_ok, hat1, Std.bind_ok, ← hs1_now]; exact hloop2
      · have hd_dl : decide (o.deadline ≤ s.now) = false := decide_eq_false hdl
        simp only [hd_dl, Bool.false_eq_true, ↓reduceIte] at hs1_exec ⊢
        rw [ok.injEq] at hs1_exec; subst hs1_exec
        rw [Std.bind_ok, hat1, Std.bind_ok]; exact hloop2
    · rw [ok.injEq] at hs1_exec; subst hs1_exec
      rw [hat1, Std.bind_ok]; exact hloop2
    · rw [ok.injEq] at hs1_exec; subst hs1_exec
      rw [hat1, Std.bind_ok]; exact hloop2

/-- Postcondition for `neighbour_timer` clearing a failed Neighbor Cache row. -/
structure NeighbourTimerFailedPost (s s' : ArrayLink) (place : Usize) : Prop where
  cache_set : s'.nd.cache.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6
  owed : s'.owed = s.owed
  owed_start : s'.owed_start = s.owed_start
  owed_len : s'.owed_len = s.owed_len
  owed_up_len : s'.owed_up_len = s.owed_up_len
  own : s'.nd.own = s.nd.own
  own_len : s'.nd.own_len = s.nd.own_len
  routers : s'.nd.routers = s.nd.routers
  solicit_at : s'.nd.solicit_at = s.nd.solicit_at
  owed_up : s'.owed_up = s.owed_up
  owed_up_start : s'.owed_up_start = s.owed_up_start

/-- A failed neighbour's timer clears its physical slot and preserves
both pending queues, local addresses, and routers. -/
theorem neighbour_timer_failed_readback {s s' : ArrayLink} (place : Usize) (n : nd.Neighbour6)
    (hpl : place.val < 8) (hn : s.nd.cache.val[place.val]? = some n)
    (hplace : nd.Nd.place Mem s.nd n.address = ok place)
    (failed : n.failed = true)
    (run : discovery.Link.neighbour_timer Mem s s.now n = ok s') :
    NeighbourTimerFailedPost s s' place := by
  have hsmall : place < 8#usize := hpl
  have hin : place.val < s.nd.cache.to_slice.length := by
    simpa [Slice.length, Array.val_to_slice, cache_len_8] using hpl
  have hget : s.nd.cache.to_slice.index_usize place = ok n := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hn]
  obtain ⟨updated, hupdate, hupdated⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s.nd.cache.to_slice place nd.NO_NEIGHBOUR6 hin)
  have hbuf : updated.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by
    rw [hupdated, slice_set_val, Array.val_to_slice]
  have hnew : (arrayMutBack s.nd.cache updated).val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by
    rw [arrayMutBack_val s.nd.cache updated (by rw [hbuf, List.length_set, cache_len_8]; rfl), hbuf]
  have hfalse : decide False = false := rfl
  simp only [discovery.Link.neighbour_timer, failed, ↓reduceIte, discovery.Link.apply6,
    nd.NO_ACTIONS, Std.bind_ok, Bool.false_eq_true, hfalse, hplace, cache_len_eq, hsmall,
    mem_cache_ref, array_as_ref_eq, hget, note_ns_evicted_spec, mem_cache_mut, array_as_mut_eq,
    uncurry_apply_pair, hupdate, ok.injEq] at run
  subst s'
  exact ⟨hnew, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms neighbour_timer_failed_readback

abbrev LinkStateFields :=
  Medium × Std.Array U8 6#usize × Std.Array U32 4#usize × Usize ×
    Std.Array U32 5#usize × Std.Array Neighbour 8#usize × U64 × ArrayNd × Std.Array Owed 8#usize ×
    Usize × Usize × Std.Array OwedUp 32#usize × Usize × Usize × U64 × U64 × When × U64

abbrev linkOfFields (fields : LinkStateFields) : ArrayLink :=
  let addresses := fields.2.2
  let neighbours := addresses.2.2.2
  let owed := neighbours.2.2.2
  let owedUp := owed.2.2.2
  let clocks := owedUp.2.2.2
  { medium := fields.1
    address := fields.2.1
    addresses := addresses.1
    addresses_len := addresses.2.1
    ipv4_broadcasts := addresses.2.2.1
    neighbours := neighbours.1
    keep_ms := neighbours.2.1
    nd := neighbours.2.2.1
    owed := owed.1
    owed_start := owed.2.1
    owed_len := owed.2.2.1
    owed_up := owedUp.1
    owed_up_start := owedUp.2.1
    owed_up_len := owedUp.2.2.1
    now := clocks.1
    due := clocks.2.1
    unheld_since := clocks.2.2.1
    arp_due := clocks.2.2.2 }

/-- What `timers_loop2_spec` gives about `n'`, `es`, `q'`. -/
structure TimersLoop2SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (r : Usize) (n' : ArrayNd) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.timers_loop2 Mem s.nd s.now r = ok n'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  frame : n' = { s.nd with routers := n'.routers, dests := n'.dests, generation := n'.generation }
  routers_live : (∀ j < 2, r.val ≤ j → ∀ rt, n'.routers.val[j]? = some rt → rt.address ≠ 0#u128 →
      s.now.val < rt.since.val + rt.lifetime_ms.val)
  prefix_kept : (∀ j < r.val, n'.routers.val[j]? = s.nd.routers.val[j]?)
  inv : StateInv c { s with nd := n' } q'

/-- Loop invariant for `discovery.Link.timers_loop2`: expires all routers whose lifetime has elapsed,
emits silent `Step.routerExpires` events, preserves `StateInv`, and leaves all remaining routers
strictly live (`s.now < r.since + r.lifetime_ms`). -/
theorem timers_loop2_spec {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (r : Usize),
      r.val ≤ 2 → 2 - r.val = k →
      ∃ n' es q', TimersLoop2SpecPost c s q r n' es q' := by
  intro k
  induction k with
  | zero =>
    intro s q inv r hr hdiff
    have hge : ¬ (r < 2#usize) := fun h => by have : r.val < 2 := h; omega
    refine ⟨s.nd, [], q, ?_, .nil rfl, by simp, rfl, fun j hj hge' => by omega, fun _ _ => rfl, inv⟩
    rw [discovery.Link.timers_loop2, routers_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro s q inv r hr hdiff
    have hr2 : r.val < 2 := by omega
    have hlt : r < 2#usize := hr2
    have hlen2 : s.nd.routers.val.length = 2 := s.nd.routers.property
    obtain ⟨rt, hrt, hrtv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.routers.to_slice r (by simp [Slice.length, Array.val_to_slice, hlen2]; omega))
    have hrt_get : s.nd.routers.val[r.val]? = some rt := by
      rw [List.getElem?_eq_getElem (by rw [hlen2]; exact hr2)]; simp only [Array.val_to_slice] at hrtv; rw [hrtv]
    have hel_eq : elapsed s.now rt.since rt.lifetime_ms = ok (decide (rt.since.val + rt.lifetime_ms.val ≤ s.now.val)) :=
      elapsed_spec s.now rt.since rt.lifetime_ms
    -- One step at router slot `r`
    have hstep1 : ∃ n1 es1 q1,
        (if (rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ s.now.val) then do
            let (s1, as_mut_back) ← Mem.coreconvertAsMutSelf_Routers6SliceRouter6Inst.as_mut s.nd.routers
            let s2 ← Slice.update s1 r nd.NO_ROUTER6
            let t3 := as_mut_back s2
            let n1_ ← nd.Nd.drop_router Mem { s.nd with routers := t3 } rt.address
            let i15 ← lift (core.num.U64.wrapping_add n1_.generation 1#u64)
            ok (n1_.own, n1_.own_len, n1_.cache, n1_.routers, n1_.base_reachable_ms,
              n1_.reachable_ms, n1_.retrans_ms, n1_.cur_hop_limit, n1_.link_mtu,
              n1_.dad_transmits, n1_.loopback, n1_.solicitations, n1_.solicit_at,
              n1_.seed, i15, n1_.dests, n1_.enabled, n1_.enabled_at, n1_.rs_delay,
              n1_.last_rs, n1_.ns_unheld, n1_.dest_next)
          else
            ok (s.nd.own, s.nd.own_len, s.nd.cache, s.nd.routers, s.nd.base_reachable_ms,
              s.nd.reachable_ms, s.nd.retrans_ms, s.nd.cur_hop_limit, s.nd.link_mtu,
              s.nd.dad_transmits, s.nd.loopback, s.nd.solicitations, s.nd.solicit_at,
              s.nd.seed, s.nd.generation, s.nd.dests, s.nd.enabled, s.nd.enabled_at, s.nd.rs_delay,
              s.nd.last_rs, s.nd.ns_unheld, s.nd.dest_next)) = ok
          (n1.own, n1.own_len, n1.cache, n1.routers, n1.base_reachable_ms,
           n1.reachable_ms, n1.retrans_ms, n1.cur_hop_limit, n1.link_mtu,
           n1.dad_transmits, n1.loopback, n1.solicitations, n1.solicit_at,
           n1.seed, n1.generation, n1.dests, n1.enabled, n1.enabled_at, n1.rs_delay,
           n1.last_rs, n1.ns_unheld, n1.dest_next) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        n1 = { s.nd with routers := n1.routers, dests := n1.dests, generation := n1.generation } ∧
        (∀ rt', n1.routers.val[r.val]? = some rt' → rt'.address ≠ 0#u128 → s.now.val < rt'.since.val + rt'.lifetime_ms.val) ∧
        (∀ j < 2, j ≠ r.val → n1.routers.val[j]? = s.nd.routers.val[j]?) ∧
        StateInv c { s with nd := n1 } q1 := by
      by_cases hexp : rt.address ≠ 0#u128 ∧ rt.since.val + rt.lifetime_ms.val ≤ s.now.val
      · obtain ⟨hnz, hle⟩ := hexp
        have hcond_t : ((rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ s.now.val)) = true := by
          rw [bne_iff_ne.mpr hnz, decide_eq_true hle]; rfl
        obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec s.nd.routers.to_slice r nd.NO_ROUTER6 (by simp [Slice.length, Array.val_to_slice, hlen2]; omega))
        let r_arr : Std.Array nd.Router6 2#usize := arrayMutBack s.nd.routers sl2
        have hr_val : r_arr.val = s.nd.routers.val.set r.val nd.NO_ROUTER6 := by
          have hb : sl2.val = s.nd.routers.val.set r.val nd.NO_ROUTER6 := by rw [hsl2v, slice_set_val, Array.val_to_slice]
          exact (arrayMutBack_val s.nd.routers sl2 (by rw [hb, List.length_set, hlen2]; rfl)).trans hb
        obtain ⟨n_drop, drop_router_post⟩ := drop_router_spec { s.nd with routers := r_arr } rt.address
        have hdrop := drop_router_post.run
        have hdrop_eq := drop_router_post.frame
        have hdrop_map := drop_router_post.dests_map
        have hdrop_dval : n_drop.dests.val = s.nd.dests.val.map (fun d => if d.hop = rt.address then nd.NO_DEST6 else d) :=
          hdrop_map hnz
        let gen1 := core.num.U64.wrapping_add n_drop.generation 1#u64
        let n1 : ArrayNd := { n_drop with generation := gen1 }
        have hn1_eq : n1 = { s.nd with routers := r_arr, dests := n_drop.dests, generation := gen1 } := by
          dsimp only [n1]; rw [hdrop_eq]
        obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
        let q1 : _root_.Link.Calls.State := { q with nd := { q.nd with
            routers := fun x => if x = ip6Of rt.address then none else q.nd.routers x,
            dest := q.nd.dest.dropRouter (ip6Of rt.address),
            missedDeadline := m } }
        have hrouters_pair : ∃ ra rb : nd.Router6, s.nd.routers.val = [ra, rb] := by
          cases hlst : s.nd.routers.val with
          | nil => simp [hlst] at hlen2
          | cons a tl =>
            cases tl with
            | nil => simp [hlst] at hlen2
            | cons b tl2 =>
              cases tl2 with
              | cons _ _ => simp [hlst] at hlen2
              | nil => exact ⟨a, b, rfl⟩
        obtain ⟨ra, rb, hpair⟩ := hrouters_pair
        have hne_pair : ra.address ≠ 0#u128 → rb.address ≠ 0#u128 → ra.address ≠ rb.address := by
          intro h1 h2
          exact inv.routers_nodup 0 1 (by decide) (by decide) (by decide) ra rb
            (by rw [hpair]; rfl) (by rw [hpair]; rfl) h1 h2
        have hq_rt : q.nd.routers (ip6Of rt.address) = some (rt.since.val + rt.lifetime_ms.val) := by
          rw [inv.routers_eq, hpair]
          rw [hpair] at hrt_get
          by_cases hr0 : r.val = 0
          · rw [hr0] at hrt_get; simp only [List.getElem?_cons_zero, Option.some.injEq] at hrt_get; subst hrt_get
            simp [List.find?_cons, hnz]
          · have hr1 : r.val = 1 := by omega
            rw [hr1] at hrt_get; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hrt_get; subst hrt_get
            by_cases ha0 : ra.address = 0#u128
            · simp [List.find?_cons, ha0, hnz]
            · have hne_ab : ra.address ≠ rb.address := hne_pair ha0 hnz
              have hne_ip : ip6Of ra.address ≠ ip6Of rb.address := fun e => hne_ab (ip6Of_inj e)
              simp [List.find?_cons, hne_ip, hnz]
        have hstep : _root_.Link.Calls.Step c q (.routerExpires s.now.val (ip6Of rt.address)) q1 := by
          refine LinkStep.routerExpires_iff.mpr ⟨rt.since.val + rt.lifetime_ms.val, m, { clock_le := by rw [inv.clock_eq], router_eq := hq_rt, expired := hle, missed := hm, next := ?_ }⟩
          dsimp only [q1]; rw [state_at_self q s.now.val inv.clock_eq]
        have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
        refine ⟨n1, [.routerExpires s.now.val (ip6Of rt.address)], q1, ?_, runs_single_step hstep,
          fun e he => by simp at he; subst he; exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩,
          by rw [hn1_eq], ?_, ?_, ?_⟩
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond_t)]
          simp only [mem_routers_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair, hsl2, lift]
          change (do
            let n1_ ← nd.Nd.drop_router Mem { s.nd with routers := r_arr } rt.address
            ok (n1_.own, n1_.own_len, n1_.cache, n1_.routers, n1_.base_reachable_ms,
              n1_.reachable_ms, n1_.retrans_ms, n1_.cur_hop_limit, n1_.link_mtu,
              n1_.dad_transmits, n1_.loopback, n1_.solicitations, n1_.solicit_at,
              n1_.seed, core.num.U64.wrapping_add n1_.generation 1#u64, n1_.dests,
              n1_.enabled, n1_.enabled_at, n1_.rs_delay, n1_.last_rs, n1_.ns_unheld,
              n1_.dest_next)) = _
          rw [hdrop, bind_tc_ok]
        · intro rt' hget' hnz'; rw [hn1_eq] at hget'; dsimp only at hget'
          rw [hr_val, List.getElem?_set_self (by rw [hlen2]; exact hr2)] at hget'
          cases hget'; simp [nd.NO_ROUTER6] at hnz'
        · intro j hj hne; rw [hn1_eq]; dsimp only; rw [hr_val, List.getElem?_set_ne (Ne.symm hne)]
        · exact
            { hinv_m with
              transmits_eq := by rw [hn1_eq]; exact inv.transmits_eq
              dad_one := by rw [hn1_eq]; exact inv.dad_one
              loopback_s := by rw [hn1_eq]; exact inv.loopback_s
              own_len_le := by rw [hn1_eq]; exact inv.own_len_le
              own_nonzero := by rw [hn1_eq]; exact inv.own_nonzero
              own_nodup := by rw [hn1_eq]; exact inv.own_nodup
              own_eq := by rw [hn1_eq]; exact inv.own_eq
              dups_mem := by rw [hn1_eq]; exact inv.dups_mem
              own_dad_inv := by rw [hn1_eq]; exact inv.own_dad_inv
              own_refused_inv := by (try rw [hn1_eq]); exact inv.own_refused_inv
              active_count_lt := by rw [hn1_eq]; exact inv.active_count_lt
              cache_nodup := by rw [hn1_eq]; exact inv.cache_nodup
              cache_nonmcast := by rw [hn1_eq]; exact inv.cache_nonmcast
              cache_eq := by rw [hn1_eq]; exact inv.cache_eq
              cache_fields := by
                intro nb hnb hnbz; rw [hn1_eq] at hnb
                have hdl : cacheDeadline n1 nb = cacheDeadline s.nd nb := by unfold cacheDeadline; rw [hn1_eq]
                rw [hdl]; exact inv.cache_fields nb hnb hnbz
              cache_failed := by rw [hn1_eq]; exact inv.cache_failed
              nd_cooldown := by rw [hn1_eq]; exact inv.nd_cooldown
              owedNs_perm := by rw [hn1_eq]; exact inv.owedNs_perm
              nsTimes_bound := by rw [hn1_eq]; exact inv.nsTimes_bound
              ns_unheld_le := by rw [hn1_eq]; exact inv.ns_unheld_le
              cache_spaced_le_since := by rw [hn1_eq]; exact inv.cache_spaced_le_since
              routers_nodup := by
                intro i j hi hj hij x y hx hy h1nz h2nz
                rw [hn1_eq] at hx hy; dsimp only at hx hy; rw [hr_val] at hx hy
                by_cases hi0 : i = r.val
                · subst hi0; rw [List.getElem?_set_self (by rw [hlen2]; exact hr2)] at hx; cases hx; simp [nd.NO_ROUTER6] at h1nz
                · rw [List.getElem?_set_ne (Ne.symm hi0)] at hx
                  by_cases hj0 : j = r.val
                  · subst hj0; rw [List.getElem?_set_self (by rw [hlen2]; exact hr2)] at hy; cases hy; simp [nd.NO_ROUTER6] at h2nz
                  · rw [List.getElem?_set_ne (Ne.symm hj0)] at hy
                    exact inv.routers_nodup i j hi hj hij x y hx hy h1nz h2nz
              routers_eq := by
                intro a; rw [hn1_eq]; dsimp only [q1]; rw [hr_val, inv.routers_eq a, hpair]
                rw [hpair] at hrt_get
                have hno0 : nd.NO_ROUTER6.address = 0#u128 := by simp [nd.NO_ROUTER6]
                by_cases hr0 : r.val = 0
                · rw [hr0] at hrt_get ⊢; simp only [List.getElem?_cons_zero, Option.some.injEq] at hrt_get; subst hrt_get
                  simp only [List.set_cons_zero, List.find?_cons, hno0, bne_self_eq_false, Bool.false_and]
                  by_cases ha : a = ip6Of ra.address
                  · subst ha; simp only [↓reduceIte, hnz, bne_iff_ne, ne_eq, not_false_eq_true, decide_true, Bool.and_self]
                    by_cases hb0 : rb.address = 0#u128
                    · simp [hb0]
                    · have hne_ba : ip6Of rb.address ≠ ip6Of ra.address := fun e => (hne_pair hnz hb0) (ip6Of_inj e.symm)
                      simp [hne_ba]
                  · have hne_ra : ip6Of ra.address ≠ a := Ne.symm ha
                    simp [ha, hne_ra]
                · have hr1 : r.val = 1 := by omega
                  rw [hr1] at hrt_get ⊢; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hrt_get; subst hrt_get
                  simp only [List.set_cons_succ, List.set_cons_zero, List.find?_cons, hno0, bne_self_eq_false, Bool.false_and]
                  by_cases ha : a = ip6Of rb.address
                  · subst ha; simp only [↓reduceIte]
                    by_cases ha0 : ra.address = 0#u128
                    · simp [ha0]
                    · have hne_ab : ip6Of ra.address ≠ ip6Of rb.address := fun e => (hne_pair ha0 hnz) (ip6Of_inj e)
                      simp [hne_ab]
                  · have hne_rb : ip6Of rb.address ≠ a := Ne.symm ha
                    by_cases ha0 : ra.address = 0#u128
                    · simp [ha, hne_rb, ha0]
                    · by_cases ha_eq : ip6Of ra.address = a
                      · simp [ha, hne_rb, ha0, ha_eq]
                      · simp [ha, hne_rb, ha0, ha_eq]
              routers_fields := by
                intro x hx hxz; rw [hn1_eq] at hx; dsimp only at hx; rw [hr_val] at hx
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                by_cases hjr : j = r.val
                · subst hjr; rw [List.getElem_set_self] at hxz; simp [nd.NO_ROUTER6] at hxz
                · rw [List.getElem_set_ne (Ne.symm hjr)] at hxz ⊢
                  exact inv.routers_fields _ (List.getElem_mem (by simpa using hj)) hxz
              dests_nodup := by
                intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
                rw [hn1_eq] at hd1 hd2; dsimp only at hd1 hd2; rw [hdrop_dval, List.getElem?_map] at hd1 hd2
                cases h1s : s.nd.dests.val[i]? with
                | none => rw [h1s] at hd1; simp at hd1
                | some x1 =>
                  rw [h1s] at hd1; simp only [Option.map_some, Option.some.injEq] at hd1
                  split_ifs at hd1 with hx1
                  · subst hd1; simp [nd.NO_DEST6] at h1nz
                  · subst hd1
                    cases h2s : s.nd.dests.val[j]? with
                    | none => rw [h2s] at hd2; simp at hd2
                    | some x2 =>
                      rw [h2s] at hd2; simp only [Option.map_some, Option.some.injEq] at hd2
                      split_ifs at hd2 with hx2
                      · subst hd2; simp [nd.NO_DEST6] at h2nz
                      · subst hd2; exact inv.dests_nodup i j hi hj hij x1 x2 h1s h2s h1nz h2nz
              dests_nonmcast := by
                intro d hd hdz; rw [hn1_eq] at hd; dsimp only at hd; rw [hdrop_dval] at hd
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
                split_ifs at hdz ⊢ with hxh
                · simp [nd.NO_DEST6] at hdz
                · exact inv.dests_nonmcast x hx hdz
              dest_next_lt := by rw [hn1_eq]; exact inv.dest_next_lt
              dests_eq := by
                intro a; rw [hn1_eq]; dsimp only [q1]; rw [hdrop_dval]
                have hfd := dests_find?_drop_router s.nd.dests.val rt.address hnz
                  (fun i j hi hj hij x y hx hy h1 h2 => inv.dests_nodup i j (by rw [s.nd.dests.property] at hi; exact hi) (by rw [s.nd.dests.property] at hj; exact hj) hij x y hx hy h1 h2) a
                rw [hfd]
                have hdeq : (fun x => (s.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = x))).map (fun d => ip6Of d.hop)) = q.nd.dest := by
                  funext x; exact (inv.dests_eq x).symm
                rw [hdeq]
              vars_eq := by rw [hn1_eq]; exact inv.vars_eq
              mtu_bounds := by rw [hn1_eq]; exact inv.mtu_bounds
              retrans_bounds := by rw [hn1_eq]; exact inv.retrans_bounds
              reachable_bounds := by rw [hn1_eq]; exact inv.reachable_bounds
              enabled_eq := by rw [hn1_eq]; exact inv.enabled_eq
              enabled_inv := by rw [hn1_eq]; exact inv.enabled_inv
              rs_len := by rw [hn1_eq]; exact inv.rs_len
              rs_last := by rw [hn1_eq]; exact inv.rs_last
              rs_solicit_at := by rw [hn1_eq]; exact inv.rs_solicit_at
              due_bound := by
                obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
                refine ⟨by rw [hn1_eq]; exact d1, by rw [hn1_eq]; exact d2, by rw [hn1_eq]; exact d3, ?_⟩
                intro x hx hxz; rw [hn1_eq] at hx; dsimp only at hx; rw [hr_val] at hx
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                by_cases hjr : j = r.val
                · subst hjr; rw [List.getElem_set_self] at hxz; simp [nd.NO_ROUTER6] at hxz
                · rw [List.getElem_set_ne (Ne.symm hjr)] at hxz ⊢
                  exact d4 _ (List.getElem_mem (by simpa using hj)) hxz }
      · have hcond_f : ¬ (((rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ s.now.val)) = true) := by
          intro h; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h; exact hexp h
        refine ⟨s.nd, [], q, ?_, .nil rfl, by simp, rfl, ?_, fun _ _ _ => rfl, inv⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond_f)]
        · intro rt' hget' hnz'; rw [hrt_get, Option.some.injEq] at hget'; subst hget'
          by_contra hle; exact hexp ⟨hnz', by omega⟩
    obtain ⟨n1, es1, q1, hn1_exec, hruns1, hsil1, hn1_eq, hn1_live_r, hn1_other, hinv1⟩ := hstep1
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := r) (y := 1#usize) (usize_add1_bound (by omega)))
    have hr1_val : r1.val = r.val + 1 := by simpa using hr1v
    obtain ⟨n', es2, q', hloop2, hruns2, hsil2, hn'_eq, hlive2, hpre2, hinv'⟩ :=
      ih hinv1 r1 (by omega) (by omega)
    refine ⟨n', es1 ++ es2, q', ?_, runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (hsil2 e),
      by rw [hn'_eq, hn1_eq], ?_, ?_, hinv'⟩
    · rw [discovery.Link.timers_loop2, routers_len_eq, Std.bind_ok, ite_eq_left hlt]
      simp only [mem_routers_ref, array_as_ref_eq, Std.bind_ok, hrt, hel_eq, hn1_exec, uncurry_apply_pair, hr1]
      exact hloop2
    · intro j hj hge rt' hget' hnz'
      by_cases hjr : j = r.val
      · subst hjr; rw [hpre2 r.val (by omega)] at hget'; exact hn1_live_r rt' hget' hnz'
      · exact hlive2 j hj (by omega) rt' hget' hnz'
    · intro j hj; rw [hpre2 j (by omega), hn1_other j (by omega) (by omega)]

private theorem silent_step_owedUp_le {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (hsil : SilentAt c t e) :
    q.nd.owedUp.length ≤ q'.nd.owedUp.length := by
  cases e with
  | station e' =>
    replace hstep := LinkStep.station_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; have hq' := hstep.next; rw [hq']
  | ipv6DisabledDrop _ _ =>
    replace hstep := LinkStep.ipv6DisabledDrop_iff.mp hstep; have hq' := hstep.next; rw [hq']
  | tick _ =>
    obtain ⟨_, _, _, hq'⟩ := hstep; rw [hq']
  | arpResolutionFailed _ =>
    replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep; have hq' := hstep.next; rw [hq']; simp
  | nd _ _ _ _ _ _ _ =>
    have h := hsil.below_nil; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | na _ _ _ _ _ _ _ _ =>
    have h := hsil.down_nil; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | dropUnresolvedNa _ _ =>
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; have hq' := hstep.next; rw [hq']
  | expireUnresolvedAnycastNa _ _ =>
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; have hq' := hstep.next; rw [hq']
  | ns _ _ _ _ _ _ _ _ =>
    have h := hsil.down_nil; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | nsUnsendable _ _ _ =>
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; have hq' := hstep.next; rw [hq']
  | dadNs _ _ _ _ _ _ _ =>
    have h := hsil.down_nil; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | dadEnd _ _ =>
    replace hstep := LinkStep.dadEnd_iff.mp hstep
    obtain ⟨_, n', _, hstep⟩ := hstep
    obtain ⟨_, reps, _, hn'⟩ := hstep.ends
    have hq' := hstep.next
    rw [hq']; dsimp only; rw [hn']; simp
  | rs _ _ _ _ _ _ =>
    have h := hsil.down_nil; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | nud _ _ ev =>
    replace hstep := LinkStep.nud_iff.mp hstep
    obtain ⟨_, hstep⟩ := hstep
    have hq' := hstep.next
    rw [hq']
    cases ev <;> simp only [_root_.Link.Calls.NdState.applyNud] <;>
      split_ifs <;> simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  | resolve _ _ =>
    replace hstep := LinkStep.resolve_iff.mp hstep
    obtain ⟨_, hstep⟩ := hstep
    have hq' := hstep.next
    rw [hq']; simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  | send6 _ _ _ _ _ =>
    have h := hsil.down_nil; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | collect _ _ =>
    replace hstep := LinkStep.collect_iff.mp hstep
    obtain ⟨_, _, hstep⟩ := hstep
    have hq' := hstep.next
    rw [hq']; simp [_root_.Link.Calls.NdState.setEntry]
  | collectDest _ =>
    rw [hstep]
  | collectRouter _ _ =>
    replace hstep := LinkStep.collectRouter_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; have hq' := hstep.next; rw [hq']
  | routerExpires _ _ =>
    replace hstep := LinkStep.routerExpires_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; have hq' := hstep.next; rw [hq']
  | age _ _ _ =>
    replace hstep := LinkStep.age_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; have hq' := hstep.next; rw [hq']; simp
  | address4 rq =>
    cases rq <;> rw [hstep] <;> split_ifs <;> exact le_refl _
  | request _ _ _ _ =>
    obtain ⟨_, _, _, ⟨_, _, _, hq'⟩ | ⟨_, _, hq'⟩⟩ := hstep
    · rw [hq']
    · rw [hq']; dsimp only; split_ifs <;> simp
  | confirm _ _ =>
    obtain ⟨_, _, _, hcases⟩ := hstep
    rcases hcases with ⟨_, _, hq'⟩ | ⟨_, hq'⟩
    · rw [hq']; simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry,
        _root_.Link.Calls.NdState.setEntry]
    · rw [hq']
  | queryReport _ _ =>
    obtain ⟨_, hq'⟩ := hstep; rw [hq']
  | queryParameters _ =>
    obtain ⟨_, hq'⟩ := hstep; rw [hq']
  | sendRefused _ _ _ =>
    obtain ⟨_, hq'⟩ := hstep; rw [hq']
  | deviceRefusedSend _ _ _ =>
    rw [hstep]
  | deviceRefusedOwn _ _ =>
    have h := hsil.down_nil; dsimp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h; cases h
  | up _ =>
    have h := hsil.up_nil; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨_, hq', _⟩ := hstep; rw [hq']

private theorem silent_runs_owedUp_le {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hruns : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hsil : ∀ e ∈ es, SilentAt c t e) :
    q.nd.owedUp.length ≤ q'.nd.owedUp.length := by
  induction hruns with
  | nil h => subst h; exact le_refl _
  | snoc _ hstep ih =>
    have h1 := ih (fun e he => hsil e (List.mem_append_left _ he))
    have h2 := silent_step_owedUp_le hstep (hsil _ (List.mem_append_right _ List.mem_cons_self))
    exact Nat.le_trans h1 h2

theorem owed_up_len_le_of_silent_runs {c : _root_.Link.Calls.Config} {t : Nat}
    {s s' : ArrayLink} {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (inv : StateInv c s q) (inv' : StateInv c s' q')
    (hruns : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hsil : ∀ e ∈ es, SilentAt c t e) :
    s.owed_up_len.val ≤ s'.owed_up_len.val := by
  have h := silent_runs_owedUp_le hruns hsil
  rw [inv.owed_up_eq, inv'.owed_up_eq] at h
  simpa [ringElems] using h

theorem clean_owedNa_of_not_overdue {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hnm : q.nd.missedDeadline = false) (hno : ¬ q.nd.Overdue c s.now.val) :
    ∃ live, q.nd.owedNa.Perm live ∧
      List.Forall₂ (NdNaRel c q s.address)
        (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live := by
  obtain ⟨dr, lv, hperm, hdrop, hrel⟩ := inv.owed_nd_rel
  have hdr : dr = [] := by
    cases dr with
    | nil => rfl
    | cons x xs =>
      exfalso
      have hx := hdrop x List.mem_cons_self
      rw [hnm] at hx
      rcases hx with h | ⟨ha, hr, ht⟩
      · cases h
      · exact hno ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x,
          hperm.mem_iff.mpr (List.mem_append_left lv List.mem_cons_self),
          ha, hr, by unfold _root_.Link.Nd.Host.maxAnycastDelayTime; omega⟩)))⟩
  subst hdr; exact ⟨lv, hperm, hrel⟩

theorem activeCount_zero_of_due_max {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hdue : s.due = core.num.U64.MAX) :
    activeCount s.nd.cache.val = 0 := by
  by_contra hne
  have hpos : 0 < activeCount s.nd.cache.val := Nat.pos_of_ne_zero hne
  obtain ⟨nb, hnb_mem, hnb_p⟩ := List.countP_pos_iff.mp hpos
  simp only [Bool.and_eq_true, bne_iff_ne] at hnb_p
  obtain ⟨⟨hnb_nz, hnb_live⟩, hnb_act⟩ := hnb_p
  have hnb_live' : nb.failed = false := by simpa using hnb_live
  have hcf := inv.cache_fields nb hnb_mem hnb_nz
  have hdb := inv.due_bound.2.2.1 nb hnb_mem hnb_nz
  have hdue_v : s.due.val = U64.max := by rw [hdue]; exact u64_max_val
  cases hwn : nb.want_ns with
  | Nothing =>
    have hdl := hcf.2.2.2.2.2.2.2.2.1 hnb_live'
    unfold cacheDeadline at hdl
    rw [hwn] at hdl
    cases hrc : nb.entry.reach with
    | Incomplete =>
      rw [hrc] at hdl; dsimp only at hdl
      have : activeAt (nb.since.val + s.nd.retrans_ms.val) ≤ U64.max - 1 := Nat.min_le_right _ _
      have := hdb.1; have := u64_max_nat; omega
    | Probe =>
      rw [hrc] at hdl; dsimp only at hdl
      have : activeAt (nb.since.val + s.nd.retrans_ms.val) ≤ U64.max - 1 := Nat.min_le_right _ _
      have := hdb.1; have := u64_max_nat; omega
    | Delay =>
      rw [hrc] at hdl; dsimp only at hdl
      have : activeAt (nb.since.val + 5000) ≤ U64.max - 1 := Nat.min_le_right _ _
      have := hdb.1; have := u64_max_nat; omega
    | Reachable | Stale => rw [hrc] at hnb_act; cases hnb_act
  | Multicast | Unicast =>
    have hdb2 := hdb.2 (by simp [hwn])
    have : activeAt (whenReady nb.ns_spaced_from s.nd.retrans_ms.val) ≤ U64.max - 1 :=
      Nat.min_le_right _ _
    have := u64_max_nat; omega

end LinkLayerNdCore
