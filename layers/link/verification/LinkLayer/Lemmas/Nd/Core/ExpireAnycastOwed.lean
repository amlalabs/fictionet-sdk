import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.StationSend

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `expire_anycast_owed_loop_spec`, `expire_anycast_owed_spec`, `expire_anycast_owed_eq_of_len_eq`, `prune_owed_loop0_with_up_spec`. -/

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

/-- Loop invariant for `discovery.Link.expire_anycast_owed_loop`:
pops anycast NAs older than `MAX_RTR_SOLICITATION_DELAY_MS` (1000 ms) from `s.owed`,
emitting silent `.expireUnresolvedAnycastNa` when unresolved or moving ready ones into `dropped`
(which is impossible when `¬ q.nd.Overdue c s.now.val`), leaving all other fields of `s` unchanged
and leaving no expired anycast NA in `s'.owed`. -/
theorem expire_anycast_owed_loop_spec {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
      (k : Usize), k.val ≤ s.owed_len.val → s.owed_len.val - k.val ≤ m →
      (∀ out ∈ owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val),
        ∀ t0 : U64, out.anycast_at = .At t0 → s.now.val < t0.val + 1001) →
      ∃ s' es q',
        discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k = ok
          (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
           s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
           s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
           s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_len.val ≤ s.owed_len.val ∧
        (∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
          ∀ t0 : U64, out.anycast_at = .At t0 → s.now.val < t0.val + 1001) ∧
        (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
          q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val) ∧
        StateInv c s' q' := by
  intro m; induction m with
  | zero =>
    intro s q inv k hk hm hpre
    have hk_eq : k.val = s.owed_len.val := by omega
    have hge : ¬ (k < s.owed_len) := fun h => by have : k.val < s.owed_len.val := h; omega
    have htake : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val =
        ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
      rw [List.take_of_length_le (by simp [ringElems, hk_eq])]
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, htake ▸ hpre, fun h1 h2 => ⟨h1, h2⟩, inv⟩
    rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hge]
  | succ m ih =>
    intro s q inv k hk hm hpre
    by_cases hlt : k < s.owed_len
    · have hk_lt : k.val < s.owed_len.val := hlt
      have hk8 : k.val < 8 := by have := inv.owed_len_le; omega
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize inv.owed_start_lt hk8 (by decide)
      have hidx_val : idx.val = (s.owed_start.val + k.val) % 8 := by simpa using hidxv
      have hidx8 : idx.val < 8 := by rw [hidx_val]; omega
      have howed8 : s.owed.val.length = 8 := owed_len_8 s
      obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
      have hitem_eq : item = s.owed.val.getD ((s.owed_start.val + k.val) % 8) NOTHING_OWED := by
        simp only [Array.val_to_slice] at hitemv
        rw [hitemv, ← hidx_val, LinkStationSend.getD_eq _ _ _ (by rw [howed8]; exact hidx8)]
      have hring_split : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
            item :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
        have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
        have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
          simp only [ringElems, List.getElem_map, List.getElem_range]; exact hitem_eq.symm
        conv_lhs => rw [← List.take_append_drop k.val (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)]
        rw [List.drop_eq_getElem_cons (by omega), hget]
      have htake_succ : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take (k.val + 1) =
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++ [item] := by
        have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
        have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
          simp only [ringElems, List.getElem_map, List.getElem_range]; exact hitem_eq.symm
        rw [List.take_succ_eq_append_getElem (by omega), hget]
      cases hitem_c : item with
      | Arp a =>
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
        have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
        have hpre1 : ∀ out ∈ owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k1.val),
            ∀ t0 : U64, out.anycast_at = .At t0 → s.now.val < t0.val + 1001 := by
          rw [hk1_val, htake_succ, hitem_c, owedNds_append]
          intro out hout
          have hnil : owedNds [Owed.Arp a] = [] := rfl
          rw [hnil, List.append_nil] at hout; exact hpre out hout
        obtain ⟨s', es, q', hloop, hruns, hsil, hs'_eq, hs'_len, hpost_exp, hclean, hinv'⟩ :=
          ih inv k1 (by omega) (by omega) hpre1
        refine ⟨s', es, q', ?_, hruns, hsil, hs'_eq, hs'_len, hpost_exp, hclean, hinv'⟩
        rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
        simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c, Bool.false_eq_true, ↓reduceIte, hk1]
        exact hloop
      | Nd out =>
        have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
          have hsp := U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
            (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega)
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
          have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
          rwa [this] at hr
        have hexp_comp : ∃ expired : Bool,
            (match out.anycast_at with
             | .Never => ok false
             | .At t => do let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64; elapsed s.now t i) =
            ok expired ∧
            (expired = true ↔ ∃ t0 : U64, out.anycast_at = .At t0 ∧ t0.val + 1001 ≤ s.now.val) := by
          cases ha : out.anycast_at with
          | Never => exact ⟨false, rfl, by simp⟩
          | At t =>
            have hel : elapsed s.now t 1001#u64 = ok (decide (t.val + 1001 ≤ s.now.val)) := by
              simpa using elapsed_spec s.now t 1001#u64
            refine ⟨decide (t.val + 1001 ≤ s.now.val), ?_, by simp⟩
            simp only [h1001, Std.bind_ok, hel]
        obtain ⟨expired, hexp_exec, hexp_iff⟩ := hexp_comp
        by_cases hexp_t : expired = true
        · obtain ⟨t_a, hat_eq, ht_le⟩ := hexp_iff.mp hexp_t
          obtain ⟨popped, s1, hpop, hs1_st, hs1_len, hs1_eq, hpop_split, hpop_ring⟩ :=
            pop_owed_spec s k inv.owed_start_lt inv.owed_len_le hk_lt
          have hpop_eq : popped = Owed.Nd out := by
            have h1 := hpop_split.symm.trans hring_split
            have h2 := List.append_cancel_left h1
            exact (List.cons.inj h2).1.trans hitem_c
          obtain ⟨dr, lv, hperm, hdrop_inv, hlive_rel⟩ := inv.owed_nd_rel
          have hnds_split : owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) =
              owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val) ++
                out :: owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1)) := by
            conv_lhs => rw [hpop_split, hpop_eq]
            rw [owedNds_append]; rfl
          have hnds_after : owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
              owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val) ++
                owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1)) := by
            rw [hpop_ring, owedNds_append]
          have harps_after : owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
              owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
            rw [hpop_ring, owedArps_append]
            conv_rhs => rw [hpop_split, hpop_eq]
            rw [owedArps_append]; rfl
          have hunr_le : unresolvedCount (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) ≤
              unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
            rw [hpop_ring, unresolvedCount_append]
            conv_rhs => rw [hpop_split]
            rw [unresolvedCount_append]
            simp only [unresolvedCount, List.countP_cons]; split_ifs <;> omega
          rw [hnds_split] at hlive_rel
          obtain ⟨l1, sol, l2, hlv_eq, hpre_rel, hrel_sol, hpost_rel⟩ := list_forall2_split_mid hlive_rel
          subst hlv_eq
          have hrel_rest := list_forall2_append hpre_rel hpost_rel
          have hanyc : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true ∧ sol.received = t_a.val := by
            have hr6 := hrel_sol.2.2.2.2.2.1
            by_cases ha : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true
            · rw [ite_eq_left ha] at hr6
              obtain ⟨t', ht'_eq, ht'_v⟩ := hr6
              rw [hat_eq, When.At.injEq] at ht'_eq; subst ht'_eq
              exact ⟨ha, ht'_v.symm⟩
            · rw [ite_eq_right ha, hat_eq] at hr6; cases hr6
          have hs1_f : s1.medium = s.medium ∧ s1.address = s.address ∧ s1.addresses = s.addresses ∧
              s1.addresses_len = s.addresses_len ∧ s1.neighbours = s.neighbours ∧ s1.keep_ms = s.keep_ms ∧
              s1.nd = s.nd ∧ s1.owed_up = s.owed_up ∧ s1.owed_up_start = s.owed_up_start ∧
              s1.owed_up_len = s.owed_up_len ∧ s1.now = s.now ∧ s1.due = s.due ∧
              s1.unheld_since = s.unheld_since ∧ s1.arp_due = s.arp_due := by
            rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          have hstep_exp : ∃ es1 q1,
              Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
              (∀ e ∈ es1, SilentAt c s.now.val e) ∧
              (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
                q1.nd.missedDeadline = false ∧ ¬ q1.nd.Overdue c s.now.val) ∧
              StateInv c s1 q1 := by
            by_cases hunres : _root_.Link.Nd.isUnspecified sol.ip.src = false ∧
                (q.nd.cache sol.ip.src).all (·.reach == .incomplete) = true
            · have hsol_mem : sol ∈ q.nd.owedNa :=
                hperm.symm.subset (List.mem_append_right dr (List.mem_append_right l1 List.mem_cons_self))
              obtain ⟨pre, post, hq_split⟩ := List.append_of_mem hsol_mem
              obtain ⟨m_e, hm_e⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
              let q1 : _root_.Link.Calls.State :=
                { q with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m_e } }
              have hstep : _root_.Link.Calls.Step c q (.expireUnresolvedAnycastNa s.now.val sol) q1 := by
                refine ⟨by rw [inv.clock_eq], inv.ipv6_enabled, pre, post, m_e, hq_split, hm_e,
                  hanyc.1, by dsimp only [_root_.Link.Nd.Host.maxAnycastDelayTime]; omega,
                  hunres.1, hunres.2, ?_⟩
                dsimp only [q1]; rw [state_at_self q s.now.val inv.clock_eq]
              have hperm1 : (pre ++ post).Perm (dr ++ (l1 ++ l2)) := by
                have hp1 : (sol :: (pre ++ post)).Perm (sol :: (dr ++ (l1 ++ l2))) := by
                  have ha : (pre ++ sol :: post).Perm (sol :: (pre ++ post)) := List.perm_middle
                  have hb : (dr ++ (l1 ++ sol :: l2)).Perm (sol :: (dr ++ (l1 ++ l2))) := by
                    rw [← List.append_assoc]; exact List.perm_middle.trans (by simp [List.append_assoc])
                  rw [← hq_split] at ha
                  exact ha.symm.trans (hperm.trans hb)
                exact hp1.cons_inv
              have hclean1 : q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
                  q1.nd.missedDeadline = false ∧ ¬ q1.nd.Overdue c s.now.val := by
                intro hnm hno
                refine ⟨Bool.eq_false_iff.mpr fun ht =>
                  (hm_e.mp ht).elim (by rw [hnm]; decide) hno, ?_⟩
                intro hov
                rcases hov with ⟨hd, h1 | h2 | h3 | ⟨x, hx, ha, hr, ht⟩ | h5⟩
                · exact hno ⟨hd, Or.inl h1⟩
                · exact hno ⟨hd, Or.inr (Or.inl h2)⟩
                · exact hno ⟨hd, Or.inr (Or.inr (Or.inl h3))⟩
                · have hx_q : x ∈ q.nd.owedNa := by
                    rw [hq_split]
                    exact (List.mem_append.mp hx).elim (List.mem_append_left _)
                      (fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h))
                  exact hno ⟨hd, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx_q, ha, hr, ht⟩)))⟩
                · exact hno ⟨hd, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
              have hinv_m := inv.with_missedDeadline m_e (fun h => hm_e.mpr (Or.inl h))
              refine ⟨[.expireUnresolvedAnycastNa s.now.val sol], q1, runs_single_step hstep,
                fun e he => by simp at he; subst he; exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩,
                hclean1, ?_⟩
              exact
                { hinv_m with
                  medium := hs1_f.1.trans inv.medium
                  station_hw := by rw [hs1_f.2.1]; exact inv.station_hw
                  station_mac := by rw [hs1_f.2.1]; exact inv.station_mac
                  station_timeout := by rw [hs1_f.2.2.2.2.2.1]; exact inv.station_timeout
                  station_broadcasts := by rw [hs1_eq]; exact inv.station_broadcasts
                  nb_arp_unresolved_wanted := by rw [hs1_eq]; exact inv.nb_arp_unresolved_wanted
                  nb_arp_attempts := by rw [hs1_eq]; exact inv.nb_arp_attempts
                  nb_arp_waiting := by rw [hs1_eq]; exact inv.nb_arp_waiting
                  nb_arp_cooldown := by rw [hs1_eq]; exact inv.nb_arp_cooldown
                  keep_ms_eq := by rw [hs1_f.2.2.2.2.2.1]; exact inv.keep_ms_eq
                  transmits_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.transmits_eq
                  dad_one := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dad_one
                  loopback_s := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.loopback_s
                  clock_eq := by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.clock_eq
                  addrs4_len := by rw [hs1_f.2.2.2.1]; exact inv.addrs4_len
                  addrs4_nodup := by rw [hs1_f.2.2.1, hs1_f.2.2.2.1]; exact inv.addrs4_nodup
                  addrs4_eq := by rw [hs1_f.2.2.1, hs1_f.2.2.2.1]; exact inv.addrs4_eq
                  nb_nodup := by rw [hs1_f.2.2.2.2.1]; exact inv.nb_nodup
                  nb_resolved_in_table := by rw [hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_resolved_in_table
                  table_in_nb := by rw [hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_in_nb
                  table_pro := by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_pro
                  asked_bound := by rw [hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.asked_bound
                  nb_asked_le := by rw [hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_asked_le
                  unheld_le := by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.unheld_le
                  arp_due_bound := by rw [hs1_f.2.2.2.1, hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv.arp_due_bound
                  nb_want_unicast := by rw [hs1_f.2.2.2.2.1]; exact inv.nb_want_unicast
                  owed_start_lt := hs1_st
                  owed_len_le := by have := inv.owed_len_le; omega
                  owed_arp_rel := by rw [hs1_f.2.1, harps_after]; exact inv.owed_arp_rel
                  owed_nd_rel := ⟨dr, l1 ++ l2, hperm1, fun x hx =>
                    Or.inl (missedAt_of_dropped_mem inv hm_e hperm hdrop_inv hx),
                    by rw [hs1_f.2.1, hnds_after]; exact hrel_rest⟩
                  owed_up_start_lt := by rw [hs1_f.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_start_lt
                  owed_up_len_le := by rw [hs1_f.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_len_le
                  owed_up_eq := by rw [hs1_f.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_eq
                  own_len_le := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.own_len_le
                  own_nonzero := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.own_nonzero
                  own_nodup := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.own_nodup
                  own_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.own_eq
                  dups_mem := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dups_mem
                  own_dad_inv := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.own_dad_inv
                  own_refused_inv := by (try rw [hs1_f.2.2.2.2.2.2.1]); (try rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]); exact inv.own_refused_inv
                  active_count_lt := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.active_count_lt
                  cache_nodup := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_nodup
                  cache_nonmcast := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_nonmcast
                  cache_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_eq
                  cache_fields := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_fields
                  cache_failed := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_failed
                  nd_cooldown := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nd_cooldown
                  owedNs_perm := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.owedNs_perm
                  nsTimes_bound := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.nsTimes_bound
                  ns_unheld_le := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.ns_unheld_le
                  cache_spaced_le_since := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_spaced_le_since
                  retransChangedAt_le := by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.retransChangedAt_le
                  routers_nodup := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.routers_nodup
                  routers_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.routers_eq
                  routers_fields := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.routers_fields
                  dests_nodup := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dests_nodup
                  dests_nonmcast := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dests_nonmcast
                  dest_next_lt := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dest_next_lt
                  dests_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dests_eq
                  vars_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.vars_eq
                  mtu_bounds := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.mtu_bounds
                  retrans_bounds := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.retrans_bounds
                  reachable_bounds := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.reachable_bounds
                  enabled_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.enabled_eq
                  enabled_inv := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.enabled_inv
                  rs_len := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_len
                  rs_last := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_last
                  rs_solicit_at := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.rs_solicit_at
                  due_bound := by
                    obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
                    exact ⟨by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact d1,
                      by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact d2,
                      by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact d3,
                      by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact d4⟩ }
            · have hready : _root_.Link.Nd.isUnspecified sol.ip.src = true ∨
                  (q.nd.cache sol.ip.src).any (·.reach != .incomplete) = true := by
                cases hu : _root_.Link.Nd.isUnspecified sol.ip.src with
                | true => exact Or.inl rfl
                | false =>
                  right
                  cases hc : q.nd.cache sol.ip.src with
                  | none => exact absurd ⟨hu, by simp [hc]⟩ hunres
                  | some en =>
                    cases hrc : en.reach with
                    | incomplete => exact absurd ⟨hu, by simp [hc, hrc]⟩ hunres
                    | reachable | stale | delay | probe => simp [hrc]
              have hperm1 : q.nd.owedNa.Perm ((sol :: dr) ++ (l1 ++ l2)) := by
                refine hperm.trans ?_
                change (dr ++ (l1 ++ sol :: l2)).Perm (sol :: (dr ++ (l1 ++ l2)))
                rw [← List.append_assoc]
                exact List.perm_middle.trans (by simp [List.append_assoc])
              have hsol_mem : sol ∈ q.nd.owedNa :=
                hperm.symm.subset (List.mem_append_right dr (List.mem_append_right l1 List.mem_cons_self))
              have hclean1 : q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
                  q.nd.missedDeadline = false ∧ ¬ q.nd.Overdue c s.now.val := by
                intro _ hno
                exfalso
                exact hno ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨sol, hsol_mem, hanyc.1, hready,
                  by unfold _root_.Link.Nd.Host.maxAnycastDelayTime; omega⟩)))⟩
              refine ⟨[], q, .nil rfl, by simp, hclean1, ?_⟩
              exact
                { inv with
                  medium := hs1_f.1.trans inv.medium
                  station_hw := by rw [hs1_f.2.1]; exact inv.station_hw
                  station_mac := by rw [hs1_f.2.1]; exact inv.station_mac
                  station_timeout := by rw [hs1_f.2.2.2.2.2.1]; exact inv.station_timeout
                  station_broadcasts := by rw [hs1_eq]; exact inv.station_broadcasts
                  nb_arp_unresolved_wanted := by rw [hs1_eq]; exact inv.nb_arp_unresolved_wanted
                  nb_arp_attempts := by rw [hs1_eq]; exact inv.nb_arp_attempts
                  nb_arp_waiting := by rw [hs1_eq]; exact inv.nb_arp_waiting
                  nb_arp_cooldown := by rw [hs1_eq]; exact inv.nb_arp_cooldown
                  keep_ms_eq := by rw [hs1_f.2.2.2.2.2.1]; exact inv.keep_ms_eq
                  transmits_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.transmits_eq
                  dad_one := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dad_one
                  loopback_s := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.loopback_s
                  clock_eq := by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.clock_eq
                  addrs4_len := by rw [hs1_f.2.2.2.1]; exact inv.addrs4_len
                  addrs4_nodup := by rw [hs1_f.2.2.1, hs1_f.2.2.2.1]; exact inv.addrs4_nodup
                  addrs4_eq := by rw [hs1_f.2.2.1, hs1_f.2.2.2.1]; exact inv.addrs4_eq
                  nb_nodup := by rw [hs1_f.2.2.2.2.1]; exact inv.nb_nodup
                  nb_resolved_in_table := by rw [hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_resolved_in_table
                  table_in_nb := by rw [hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_in_nb
                  table_pro := by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_pro
                  asked_bound := by rw [hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.asked_bound
                  nb_asked_le := by rw [hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_asked_le
                  unheld_le := by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.unheld_le
                  arp_due_bound := by rw [hs1_f.2.2.2.1, hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv.arp_due_bound
                  nb_want_unicast := by rw [hs1_f.2.2.2.2.1]; exact inv.nb_want_unicast
                  owed_start_lt := hs1_st
                  owed_len_le := by have := inv.owed_len_le; omega
                  owed_arp_rel := by rw [hs1_f.2.1, harps_after]; exact inv.owed_arp_rel
                  owed_nd_rel := ⟨sol :: dr, l1 ++ l2, hperm1, fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact Or.inr ⟨hanyc.1, hready, by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]; omega⟩
                    · simpa [hs1_f.2.2.2.2.2.2.2.2.2.2.1] using hdrop_inv x hx',
                    by rw [hs1_f.2.1, hnds_after]; exact hrel_rest⟩
                  owed_up_start_lt := by rw [hs1_f.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_start_lt
                  owed_up_len_le := by rw [hs1_f.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_len_le
                  owed_up_eq := by rw [hs1_f.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_eq
                  own_len_le := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.own_len_le
                  own_nonzero := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.own_nonzero
                  own_nodup := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.own_nodup
                  own_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.own_eq
                  dups_mem := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dups_mem
                  own_dad_inv := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.own_dad_inv
                  own_refused_inv := by (try rw [hs1_f.2.2.2.2.2.2.1]); (try rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]); exact inv.own_refused_inv
                  active_count_lt := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.active_count_lt
                  cache_nodup := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_nodup
                  cache_nonmcast := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_nonmcast
                  cache_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_eq
                  cache_fields := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_fields
                  cache_failed := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_failed
                  nd_cooldown := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nd_cooldown
                  owedNs_perm := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.owedNs_perm
                  nsTimes_bound := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.nsTimes_bound
                  ns_unheld_le := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.ns_unheld_le
                  cache_spaced_le_since := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_spaced_le_since
                  retransChangedAt_le := by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.retransChangedAt_le
                  routers_nodup := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.routers_nodup
                  routers_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.routers_eq
                  routers_fields := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.routers_fields
                  dests_nodup := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dests_nodup
                  dests_nonmcast := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dests_nonmcast
                  dest_next_lt := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dest_next_lt
                  dests_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dests_eq
                  vars_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.vars_eq
                  mtu_bounds := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.mtu_bounds
                  retrans_bounds := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.retrans_bounds
                  reachable_bounds := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.reachable_bounds
                  enabled_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.enabled_eq
                  enabled_inv := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.enabled_inv
                  rs_len := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_len
                  rs_last := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_last
                  rs_solicit_at := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.rs_solicit_at
                  due_bound := by
                    obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
                    exact ⟨by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact d1,
                      by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact d2,
                      by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact d3,
                      by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact d4⟩ }
          obtain ⟨es1, q1, hruns1, hsil1, hclean1, hinv1⟩ := hstep_exp
          have hpre1 : ∀ out' ∈ owedNds ((ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8).take k.val),
              ∀ t0 : U64, out'.anycast_at = .At t0 → s1.now.val < t0.val + 1001 := by
            rw [hpop_ring, List.take_append_of_le_length (by simp [ringElems]; omega), List.take_take, Nat.min_self, hs1_f.2.2.2.2.2.2.2.2.2.2.1]
            exact hpre
          obtain ⟨s', es2, q', hloop, hruns2, hsil2, hs'_eq, hs'_len, hpost_exp, hclean2, hinv'⟩ :=
            ih hinv1 k (by omega) (by omega) hpre1
          refine ⟨s', es1 ++ es2, q', ?_, runs_append hruns1 hruns2,
            fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_f.2.2.2.2.2.2.2.2.2.2.1 ▸ hsil2 e h),
            by rw [hs'_eq, hs1_eq], by omega, hs1_f.2.2.2.2.2.2.2.2.2.2.1 ▸ hpost_exp,
            fun hnm hno => let ⟨hnm1, hno1⟩ := hclean1 hnm hno; hs1_f.2.2.2.2.2.2.2.2.2.2.1 ▸ hclean2 hnm1 (hs1_f.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hno1),
            hinv'⟩
          rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c]
          have hstep_b : (do
              let expired_ ← match out.anycast_at with
                | When.Never => ok false
                | When.At t => do let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64; elapsed s.now t i
              if expired_ = true then do let (_, self1) ← Link.pop_owed Mem s k; discovery.Link.expire_anycast_owed_loop Mem self1 s.now 8#usize k
              else do let k1 ← k + 1#usize; discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1) =
              discovery.Link.expire_anycast_owed_loop Mem s1 s.now 8#usize k := by
            rw [hexp_exec, Std.bind_ok, ite_eq_left hexp_t, hpop, Std.bind_ok]; rfl
          exact hstep_b.trans (by rw [← hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact hloop)
        · have hexp_f : expired = false := by cases expired <;> simp at hexp_t ⊢
          have hout_nexp : ∀ t0 : U64, out.anycast_at = .At t0 → s.now.val < t0.val + 1001 := by
            intro t0 ht0; by_contra hle; exact hexp_t (hexp_iff.mpr ⟨t0, ht0, by omega⟩)
          obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
          have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
          have hpre1 : ∀ out' ∈ owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k1.val),
              ∀ t0 : U64, out'.anycast_at = .At t0 → s.now.val < t0.val + 1001 := by
            rw [hk1_val, htake_succ, hitem_c, owedNds_append]
            intro out' hout'
            rcases List.mem_append.mp hout' with h1 | h2
            · exact hpre out' h1
            · simp [owedNds] at h2; subst h2; exact hout_nexp
          obtain ⟨s', es, q', hloop, hruns, hsil, hs'_eq, hs'_len, hpost_exp, hclean, hinv'⟩ :=
            ih inv k1 (by omega) (by omega) hpre1
          refine ⟨s', es, q', ?_, hruns, hsil, hs'_eq, hs'_len, hpost_exp, hclean, hinv'⟩
          rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c]
          have hstep_b : (do
              let expired_ ← match out.anycast_at with
                | When.Never => ok false
                | When.At t => do let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64; elapsed s.now t i
              if expired_ = true then do let (_, self1) ← Link.pop_owed Mem s k; discovery.Link.expire_anycast_owed_loop Mem self1 s.now 8#usize k
              else do let k1_ ← k + 1#usize; discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1_) =
              discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1 := by
            rw [hexp_exec, Std.bind_ok, hexp_f]; simp only [Bool.false_eq_true, ↓reduceIte, hk1, Std.bind_ok]
          exact hstep_b.trans hloop
    · have hge : ¬ (k < s.owed_len) := hlt
      have hk_eq : k.val = s.owed_len.val := by have : ¬ (k.val < s.owed_len.val) := hlt; omega
      have htake : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val =
          ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
        rw [List.take_of_length_le (by simp [ringElems, hk_eq])]
      refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, htake ▸ hpre, fun h1 h2 => ⟨h1, h2⟩, inv⟩
      rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hge]

/-- Full spec for `discovery.Link.expire_anycast_owed`: pops expired anycast NAs from `s.owed`,
preserving `StateInv`, every non-`owed` field of `s`, and `CleanAt` (when `missedDeadline = false`
and `¬ q.nd.Overdue c s.now.val`), and leaving no expired anycast NA in `s'.owed`. -/
theorem expire_anycast_owed_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ s' es q',
      discovery.Link.expire_anycast_owed Mem s s.now = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      s'.owed_len.val ≤ s.owed_len.val ∧
      (∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
        ∀ t0 : U64, out.anycast_at = .At t0 → s.now.val < t0.val + 1001) ∧
      (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
        q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val ∧
        ∃ live, q'.nd.owedNa.Perm live ∧
          List.Forall₂ (NdNaRel c q' s'.address)
            (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live) ∧
      StateInv c s' q' := by
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  obtain ⟨s', es, q', hloop, hruns, hsil, hs'_eq, hs'_len, hpost_exp, hclean, hinv'⟩ :=
    expire_anycast_owed_loop_spec s.owed_len.val inv 0#usize (Nat.zero_le _) (by simp)
      (by intro out hout; simp [owedNds] at hout)
  have hs'_now : s'.now = s.now := by rw [hs'_eq]
  refine ⟨s', es, q', ?_, hruns, hsil, hs'_eq, hs'_len, hpost_exp,
    fun hnm hno =>
      let ⟨hnm', hno'⟩ := hclean hnm hno
      ⟨hnm', hno', clean_owedNa_of_not_overdue hinv' hnm' (hs'_now.symm ▸ hno')⟩,
    hinv'⟩
  unfold discovery.Link.expire_anycast_owed
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8, hloop, uncurry_apply_pair]

/-- If `expire_anycast_owed` preserves `owed_len`, no entry was popped, so the state is unchanged. -/
theorem expire_anycast_owed_eq_of_len_eq {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hexp : discovery.Link.expire_anycast_owed Mem s s.now = ok s')
    (hlen : s'.owed_len = s.owed_len) : s' = s := by
  have hloop_eq : ∀ (m : Nat) {st st' : ArrayLink} {qt : _root_.Link.Calls.State}
      (invt : StateInv c st qt) (k : Usize),
      k.val ≤ st.owed_len.val → st.owed_len.val - k.val ≤ m →
      (∀ out ∈ owedNds ((ringElems st.owed.val st.owed_start.val st.owed_len.val 8).take k.val),
        ∀ t0 : U64, out.anycast_at = .At t0 → st.now.val < t0.val + 1001) →
      discovery.Link.expire_anycast_owed_loop Mem st st.now 8#usize k = ok
        (st'.medium, st'.address, st'.addresses, st'.addresses_len, st'.ipv4_broadcasts,
         st'.neighbours, st'.keep_ms, st'.nd, st'.owed, st'.owed_start,
         st'.owed_len, st'.owed_up, st'.owed_up_start, st'.owed_up_len,
         st'.now, st'.due, st'.unheld_since, st'.arp_due) →
      st'.owed_len = st.owed_len → st' = st := by
    intro m; induction m with
    | zero =>
      intro st st' qt invt k hk hm _ hloop _
      have hge : ¬ (k < st.owed_len) := fun h => by have : k.val < st.owed_len.val := h; omega
      rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hge, ok.injEq] at hloop
      cases st; cases st'; simp only [Prod.mk.injEq] at hloop
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hloop
      rfl
    | succ m ih =>
      intro st st' qt invt k hk hm hpre hloop hleq
      by_cases hlt : k < st.owed_len
      · rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt] at hloop
        have hklt : k.val < st.owed_len.val := hlt
        have hk8 : k.val < 8 := by have := invt.owed_len_le; omega
        obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec st.owed_start k 8#usize invt.owed_start_lt hk8 (by decide)
        have hidx8 : idx.val < 8 := by have h8 : (8#usize).val = 8 := rfl; rw [h8] at hidxv; omega
        obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec st.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hidx8))
        simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem] at hloop
        cases hitem_c : item with
        | Arp a =>
          simp only [hitem_c, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hloop
          obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
          have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
          rw [hk1, Std.bind_ok] at hloop
          have hpre1 : ∀ out' ∈ owedNds ((ringElems st.owed.val st.owed_start.val st.owed_len.val 8).take k1.val),
              ∀ t0 : U64, out'.anycast_at = .At t0 → st.now.val < t0.val + 1001 := by
            have hget : (ringElems st.owed.val st.owed_start.val st.owed_len.val 8)[k.val]? = some (Owed.Arp a) := by
              have hlt8 : (st.owed_start.val + k.val) % 8 < st.owed.val.length := by rw [owed_len_8]; exact Nat.mod_lt _ (by decide)
              simp only [ringElems, List.getElem?_map, List.getElem?_range hklt, Option.map_some, List.getD_eq_getElem _ _ hlt8]
              have hidx_eq : idx.val = (st.owed_start.val + k.val) % 8 := by simpa using hidxv
              simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hidx_eq, List.getElem?_eq_getElem hlt8] at hitem
              rw [ok.injEq] at hitem; rw [hitem, hitem_c]
            rw [hk1_val, List.take_add_one, hget]; simp only [Option.toList_some, owedNds_append]
            intro out' hout'
            rcases List.mem_append.mp hout' with h1 | h2
            · exact hpre out' h1
            · simp [owedNds] at h2
          exact ih invt k1 (by omega) (by omega) hpre1 hloop hleq
        | Nd out =>
          simp only [hitem_c] at hloop
          obtain ⟨exp, hexp_ok, hloop⟩ := LinkLayerState.bind_success hloop
          have hexp_iff : exp = true ↔ ∃ t0, out.anycast_at = .At t0 ∧ t0.val + 1001 ≤ st.now.val := by
            cases ha : out.anycast_at with
            | Never =>
              rw [ha, ok.injEq] at hexp_ok; subst hexp_ok; simp
            | At t0 =>
              rw [ha] at hexp_ok
              dsimp only at hexp_ok
              have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
                obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
                  (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
                    (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega))
                have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
                rwa [this] at hr
              rw [h1001, Std.bind_ok, elapsed_spec, ok.injEq] at hexp_ok
              rw [← hexp_ok]; simp
          cases hexp_b : exp with
          | true =>
            exfalso
            simp only [hexp_b, ↓reduceIte] at hloop
            obtain ⟨_, st1, hpop, hst1_st, hst1_len, hst1_eq, _, _⟩ :=
              LinkLayerArp.pop_owed_spec st k invt.owed_start_lt invt.owed_len_le hklt
            rw [hpop, Std.bind_ok] at hloop
            simp only [uncurry_apply_pair] at hloop
            -- Any subsequent loop iteration only keeps or decreases `owed_len`!
            have hdec : ∀ (n : Nat) (x : ArrayLink) (j : Usize) (y : ArrayLink),
                x.owed_start.val < 8 → x.owed_len.val ≤ 8 → j.val ≤ x.owed_len.val →
                x.owed_len.val - j.val ≤ n →
                discovery.Link.expire_anycast_owed_loop Mem x st.now 8#usize j = ok
                  (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts,
                   y.neighbours, y.keep_ms, y.nd, y.owed, y.owed_start,
                   y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
                   y.now, y.due, y.unheld_since, y.arp_due) →
                y.owed_len.val ≤ x.owed_len.val := by
              intro n; induction n with
              | zero =>
                intro x j y _ _ hj hnm hl
                have hge : ¬ (j < x.owed_len) := fun h => by have : j.val < x.owed_len.val := h; omega
                rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hge, ok.injEq] at hl
                cases x; cases y; simp only [Prod.mk.injEq] at hl
                obtain ⟨_, _, _, _, _, _, _, _, _, _, hlen_eq, _⟩ := hl
                rw [hlen_eq]
              | succ n ihn =>
                intro x j y hxs hxl hj hnm hl
                by_cases hjlt : j < x.owed_len
                · have hjlt_nat : j.val < x.owed_len.val := hjlt
                  rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hjlt] at hl
                  have hj8 : j.val < 8 := by omega
                  obtain ⟨ix, hix, hixv⟩ := ring_at_spec x.owed_start j 8#usize hxs hj8 (by decide)
                  have hix8 : ix.val < 8 := by have h8 : (8#usize).val = 8 := rfl; rw [h8] at hixv; omega
                  obtain ⟨it, hit, -⟩ := LinkStationSend.ok_of_spec
                    (Slice.index_usize_spec x.owed.to_slice ix (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hix8))
                  simp only [hix, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hit] at hl
                  obtain ⟨b, -, hl⟩ := LinkLayerState.bind_success hl
                  cases b with
                  | true =>
                    simp only [↓reduceIte] at hl
                    obtain ⟨_, x1, hpx, hx1s, hx1l, _, _, _⟩ := LinkLayerArp.pop_owed_spec x j hxs hxl hjlt_nat
                    rw [hpx, Std.bind_ok] at hl
                    simp only [uncurry_apply_pair] at hl
                    have := ihn x1 j y hx1s (by omega) (by omega) (by omega) hl
                    omega
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hl
                    obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
                      (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
                    have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
                    rw [hj1, Std.bind_ok] at hl
                    exact ihn x j1 y hxs hxl (by omega) (by omega) hl
                · rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hjlt, ok.injEq] at hl
                  cases x; cases y; simp only [Prod.mk.injEq] at hl
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, hlen_eq, _⟩ := hl
                  rw [hlen_eq]
            have hle_st1 := hdec st1.owed_len.val st1 k st' hst1_st (by have := invt.owed_len_le; omega) (by omega) (by omega) hloop
            have : st'.owed_len.val = st.owed_len.val := congrArg UScalar.val hleq
            omega
          | false =>
            simp only [hexp_b, Bool.false_eq_true, ↓reduceIte] at hloop
            obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
              (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
            have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
            rw [hk1, Std.bind_ok] at hloop
            have hout_nexp : ∀ t0 : U64, out.anycast_at = .At t0 → st.now.val < t0.val + 1001 := by
              intro t0 ht0; by_contra hle
              have : exp = true := hexp_iff.mpr ⟨t0, ht0, by omega⟩
              rw [hexp_b] at this; cases this
            have hget : (ringElems st.owed.val st.owed_start.val st.owed_len.val 8)[k.val]? = some (Owed.Nd out) := by
              have hlt8 : (st.owed_start.val + k.val) % 8 < st.owed.val.length := by rw [owed_len_8]; exact Nat.mod_lt _ (by decide)
              simp only [ringElems, List.getElem?_map, List.getElem?_range hklt, Option.map_some, List.getD_eq_getElem _ _ hlt8]
              have hidx_eq : idx.val = (st.owed_start.val + k.val) % 8 := by simpa using hidxv
              simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hidx_eq, List.getElem?_eq_getElem hlt8] at hitem
              rw [ok.injEq] at hitem; rw [hitem, hitem_c]
            have hpre1 : ∀ out' ∈ owedNds ((ringElems st.owed.val st.owed_start.val st.owed_len.val 8).take k1.val),
                ∀ t0 : U64, out'.anycast_at = .At t0 → st.now.val < t0.val + 1001 := by
              rw [hk1_val, List.take_add_one, hget]; simp only [Option.toList_some, owedNds_append]
              intro out' hout'
              rcases List.mem_append.mp hout' with h1 | h2
              · exact hpre out' h1
              · simp [owedNds] at h2; subst h2; exact hout_nexp
            exact ih invt k1 (by omega) (by omega) hpre1 hloop hleq
      · rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hlt, ok.injEq] at hloop
        cases st; cases st'; simp only [Prod.mk.injEq] at hloop
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hloop
        rfl
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  unfold discovery.Link.expire_anycast_owed at hexp
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8] at hexp
  obtain ⟨s_out, -, -, hloop_ok, -, -, -, -, -, -, -⟩ :=
    expire_anycast_owed_loop_spec s.owed_len.val inv 0#usize (Nat.zero_le _) (by simp)
      (by intro out hout; simp [owedNds] at hout)
  rw [hloop_ok, Std.bind_ok] at hexp
  simp only [uncurry_apply_pair, ok.injEq] at hexp
  subst hexp
  exact hloop_eq s.owed_len.val inv 0#usize (Nat.zero_le _) (by simp)
    (by intro out hout; simp [owedNds] at hout) hloop_ok hlen

/-- Pass 1 loop invariant for `discovery.Link.prune_owed_loop0`:
calls `resolve6_now` on every non-`ALL_NODES` cache miss in `s.owed`, never mutating `s.owed`.
If `s'.due = U64.MAX` afterwards, no insertions occurred (`s' = s`). With an empty upward queue every remaining
non-`ALL_NODES` ND item has a live cache entry in `s'.nd.cache`. -/
theorem prune_owed_loop0_with_up_spec {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
      (k : Usize), k.val ≤ s.owed_len.val → s.owed_len.val - k.val = m →
      ∃ s' es q',
        discovery.Link.prune_owed_loop0 Mem s s.now 8#usize k = ok
          (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
           s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
           s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
           s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        s'.now = s.now ∧
        s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
        (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
         s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
         s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
         RsFieldsUnchangedOrCleared s s' ∧
         s'.due.val ≤ s.due.val ∧
         (s'.due = core.num.U64.MAX →
           s' = s ∧
           (s'.owed_up_len = 0#usize → ∀ out ∈ owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val),
             out.destination ≠ nd.ALL_NODES →
             ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination))) ∧
        StateInv c s' q' ∧ s'.owed_up_len = s.owed_up_len := by
  intro m; induction m with
  | zero =>
    intro s q inv k hk hm
    have hk_eq : k.val = s.owed_len.val := by omega
    have hge : ¬ (k < s.owed_len) := fun h => by have : k.val < s.owed_len.val := h; omega
    have hdrop : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val = [] :=
      List.drop_eq_nil_of_le (by simp [ringElems, hk_eq])
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _,
       fun _ => ⟨rfl, by rw [hdrop]; intro _ out hout; simp [owedNds] at hout⟩⟩,
      inv, rfl⟩
    rw [discovery.Link.prune_owed_loop0, ite_eq_right hge]
  | succ m ih =>
    intro s q inv k hk hm
    have hk_lt : k.val < s.owed_len.val := by omega
    have hlt : k < s.owed_len := hk_lt
    have hk8 : k.val < 8 := by have := inv.owed_len_le; omega
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize inv.owed_start_lt hk8 (by decide)
    have hidx_val : idx.val = (s.owed_start.val + k.val) % 8 := by simpa using hidxv
    have hidx8 : idx.val < 8 := by rw [hidx_val]; omega
    have howed8 : s.owed.val.length = 8 := owed_len_8 s
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
    have hitem_eq : item = s.owed.val.getD ((s.owed_start.val + k.val) % 8) NOTHING_OWED := by
      simp only [Array.val_to_slice] at hitemv
      rw [hitemv, ← hidx_val, LinkStationSend.getD_eq _ _ _ (by rw [howed8]; exact hidx8)]
    have hdrop_cons : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val =
        item :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
      have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
      have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
        simp only [ringElems, List.getElem_map, List.getElem_range]; exact hitem_eq.symm
      rw [List.drop_eq_getElem_cons (by omega), hget]
    have hitem_mem : item ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
      have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
      have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
        simp only [ringElems, List.getElem_map, List.getElem_range]; exact hitem_eq.symm
      exact hget ▸ List.getElem_mem (by omega)
    have hstep1 : ∃ s1 es1 q1,
        (match item with
         | Owed.Arp _ => ok s
         | Owed.Nd out => do
             let o ← nd.Nd.entry Mem s.nd out.destination
             if (out.destination != nd.ALL_NODES && core.option.Option.is_none o) = true then
               discovery.Link.resolve6_now Mem s s.now out.destination
             else ok s) = ok s1 ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        s1.now = s.now ∧
        s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len ∧
        (s1.addresses_len = s.addresses_len ∧ s1.neighbours = s.neighbours ∧
         s1.unheld_since = s.unheld_since ∧ s1.keep_ms = s.keep_ms ∧ s1.arp_due = s.arp_due ∧
         s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧
         RsFieldsUnchangedOrCleared s s1 ∧
         s1.due.val ≤ s.due.val ∧
         (s1.due = core.num.U64.MAX →
           s1 = s ∧
           (s1.owed_up_len = 0#usize → ∀ out, item = Owed.Nd out → out.destination ≠ nd.ALL_NODES →
             ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination))) ∧
        StateInv c s1 q1 ∧ s1.owed_up_len = s.owed_up_len := by
      cases hitem_c : item with
      | Arp a =>
        exact ⟨s, [], q, rfl, .nil rfl, by simp, rfl, rfl, rfl, rfl,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _,
           fun _ => ⟨rfl, fun _ _ h => by cases h⟩⟩,
          inv, rfl⟩
      | Nd out =>
        obtain ⟨oen, hoen_exec, hoen_eq⟩ := entry_eq_cache inv out.destination
        by_cases hcond : out.destination ≠ nd.ALL_NODES ∧ oen.isNone = true
        · obtain ⟨hne_all, his_none⟩ := hcond
          have hcond_t : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oen) = true := by
            rw [bne_iff_ne.mpr hne_all]; simpa [core.option.Option.is_none] using his_none
          obtain ⟨s1, es1, q1, hr6, hruns1, hsil1, hnow1, how1, host1, holen1, _,
            ⟨ha1, hnb1, huh1, hkm1, had1, hown1, hownl1, hrs1, hdue1, hmax1, hframe1, _⟩, hinv1⟩ :=
            resolve6_now_spec inv out.destination
          have hout_mem : out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) :=
            List.mem_filterMap.mpr ⟨Owed.Nd out, hitem_c ▸ hitem_mem, rfl⟩
          refine ⟨s1, es1, q1, ?_, hruns1, hsil1, hnow1, how1, host1, holen1,
            ⟨ha1, hnb1, huh1, hkm1, had1, hown1, hownl1, hrs1, hdue1,
             fun hmax => by
               obtain ⟨hs1_id, hcache_hit⟩ := hmax1 hmax
               refine ⟨hs1_id, fun quiet out' hout' _ => ?_⟩
               cases hout'
               obtain ⟨_, lv, _, _, hlive_rel⟩ := inv.owed_nd_rel
               obtain ⟨sol, _, hrel⟩ := list_forall2_mem_left hlive_rel hout_mem
               have ⟨hnu, hsrc_eq⟩ := ndNaRel_non_allNodes_src hrel hne_all
               have hnz : out.destination ≠ 0#u128 := fun h => by
                 have := (isUnspecified_ip6Of_iff out.destination).mpr h
                 rw [hsrc_eq] at this; rw [hnu] at this; cases this
               have hne1 : out.destination ≠ 1#u128 := fun h => by
                 have := (isLoopback_ip6Of_iff out.destination).mpr h
                 rw [hsrc_eq] at this; rw [hrel.2.2.2.2.2.2.2.2.2.1] at this; cases this
               have hnm : out.destination.val / 2 ^ 120 ≠ 0xff := fun h => by
                 have := (isMulticast_ip6Of_iff out.destination).mpr h
                 rw [hsrc_eq] at this; rw [hrel.2.2.2.2.2.2.2.2.2.2.1] at this; cases this
               have hass : ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned := by
                 have ha := hrel.2.2.2.2.2.2.1
                 unfold _root_.Link.Calls.NdState.assigned at ha
                 rw [inv.own_eq, List.any_eq_true] at ha
                 obtain ⟨oa, hoa, hcond_oa⟩ := ha
                 obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hoa
                 cases hst : o.state with
                 | Assigned => exact ⟨o, ho, hst⟩
                 | Tentative => simp [hst] at hfm; subst hfm; simp at hcond_oa
                 | Duplicate => simp [hst] at hfm
               exact hcache_hit quiet hnz hne1 hnm hass⟩,
            hinv1, by rw [hframe1]⟩
          simp only [hoen_exec, Std.bind_ok, hcond_t, ↓reduceIte]; exact hr6
        · have hcond_f : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oen) = false := by
            by_cases h1 : out.destination = nd.ALL_NODES
            · simp [h1]
            · have h2 : oen.isNone = false := by
                cases h : oen.isNone
                · rfl
                · exact absurd ⟨h1, h⟩ hcond
              simp [core.option.Option.is_none, h2]
          refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, rfl, rfl, rfl,
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _,
             fun _ => ⟨rfl, fun _ out' hout' hne_all => by
              cases hout'
              cases hoen_c : oen with
              | none => exact absurd ⟨hne_all, by simp [hoen_c]⟩ hcond
              | some en =>
                rw [hoen_c] at hoen_eq
                have hq_c : q.nd.cache (ip6Of out.destination) = some (readEntry en) := hoen_eq.symm
                rw [inv.cache_eq] at hq_c
                cases hfd : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of out.destination)) with
                | none => rw [hfd] at hq_c; simp at hq_c
                | some nb =>
                  have hp := List.find?_some hfd
                  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
                  exact ⟨nb, List.mem_of_find?_eq_some hfd, hp.1, ip6Of_inj hp.2⟩⟩⟩,
            inv, rfl⟩
          simp only [hoen_exec, Std.bind_ok, hcond_f, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_now, hs1_ow, hs1_ost, hs1_olen,
      ⟨ha1, hnb1, huh1, hkm1, had1, hown1, hownl1, hrs1, hdue1, hmax1⟩, hinv1, hup1⟩ := hstep1
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
    have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
    obtain ⟨s', es2, q', hloop, hruns2, hsil2, hs'_now, hs'_ow, hs'_ost, hs'_olen,
      ⟨ha2, hnb2, huh2, hkm2, had2, hown2, hownl2, hrs2, hdue2, hmax2⟩, hinv', hup2⟩ :=
      ih hinv1 k1 (by rw [hs1_olen]; omega) (by rw [hs1_olen]; omega)
    refine ⟨s', es1 ++ es2, q', ?_, runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_now ▸ hsil2 e h),
      hs'_now.trans hs1_now, hs'_ow.trans hs1_ow, hs'_ost.trans hs1_ost, hs'_olen.trans hs1_olen,
      ⟨ha2.trans ha1, hnb2.trans hnb1, huh2.trans huh1, hkm2.trans hkm1, had2.trans had1,
       hown2.trans hown1, hownl2.trans hownl1, rsFieldsUnchangedOrCleared_trans hrs1 hrs2,
       Nat.le_trans hdue2 hdue1,
       fun hmax => by
         have hs1_max : s1.due = core.num.U64.MAX := by
           apply UScalar.eq_of_val_eq
           have h1 := hdue2
           have h2 : s1.due.val ≤ U64.max := by
             have := s1.due.hBounds
             simp only [U64.max, U64.rMax, U64.numBits, UScalar.max, UScalar.size, UScalarTy.numBits] at this ⊢
             omega
           rw [hmax, u64_max_val] at h1
           rw [u64_max_val]; omega
         obtain ⟨hs'_s1, hdrop_k1⟩ := hmax2 hmax
         obtain ⟨hs1_s, hhit_k⟩ := hmax1 hs1_max
         refine ⟨hs'_s1.trans hs1_s, fun quiet out hout hne_all => ?_⟩
         have quiet1 : s1.owed_up_len = 0#usize := hup2.symm.trans quiet
         rw [hdrop_cons] at hout
         cases hitem_c : item with
         | Arp a =>
           rw [hitem_c] at hout; simp only [owedNds, List.filterMap_cons] at hout
           rw [hs1_s, hk1_val] at hdrop_k1
           exact hdrop_k1 quiet out hout hne_all
         | Nd out0 =>
           rw [hitem_c] at hout; simp only [owedNds, List.filterMap_cons] at hout
           rcases List.mem_cons.mp hout with rfl | htail
           · exact hhit_k quiet1 out hitem_c hne_all
           · rw [hs1_s, hk1_val] at hdrop_k1
             exact hdrop_k1 quiet out htail hne_all⟩,
      hinv', hup2.trans hup1⟩
    rw [discovery.Link.prune_owed_loop0, ite_eq_left hlt]
    simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem]
    have hstep_b : (do
        let self1 ←
          match item with
          | Owed.Arp _ => ok s
          | Owed.Nd out => do
              let o ← nd.Nd.entry Mem s.nd out.destination
              if (out.destination != nd.ALL_NODES && core.option.Option.is_none o) = true then
                discovery.Link.resolve6_now Mem s s.now out.destination
              else ok s
        let k1_ ← k + 1#usize
        discovery.Link.prune_owed_loop0 Mem self1 s.now 8#usize k1_) =
        discovery.Link.prune_owed_loop0 Mem s1 s.now 8#usize k1 := by
      rw [hs1_exec, Std.bind_ok, hk1, Std.bind_ok]
    exact hstep_b.trans (by rw [← hs1_now]; exact hloop)

end LinkLayerNdCore
