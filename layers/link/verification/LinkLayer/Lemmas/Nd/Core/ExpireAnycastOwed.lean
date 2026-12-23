import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.DeferredNowFresh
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
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Constants

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `expire_anycast_owed_loop_spec`, `expire_anycast_owed_spec`, `expire_anycast_owed_eq_of_len_eq`. -/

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

/-- Every anycast reply in the owed ring is still within its reply window. -/
def AnycastOwedFresh (s : ArrayLink) : Prop :=
  ∀ out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8),
    ∀ t : U64, out.anycast_at = .At t → s.now.val < t.val + 1001

/-- Loop invariant for `discovery.Link.expire_anycast_owed_loop`:
pops anycast NAs older than `MAX_RTR_SOLICITATION_DELAY_MS` (1000 ms) from `s.owed`,
emitting silent `.expireUnresolvedAnycastNa` when unresolved or moving ready ones into `dropped`
(which is impossible when `¬ q.nd.Overdue c s.now.val`), leaving all other fields of `s` unchanged
and leaving no expired anycast NA in `s'.owed`. -/
theorem expire_anycast_owed_loop_spec {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State}, StateInv c s q →
      ∀ (k : Usize), k.val ≤ s.owed_len.val → s.owed_len.val - k.val ≤ m →
      (∀ out ∈ owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val),
        ∀ t0 : U64, out.anycast_at = .At t0 →
          s.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s s.now = true) →
      ∃ s' es q',
        discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k = ok
          (s'.medium, s'.receive_limit, s'.device_mtu, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts, s'.broadcasts_capacity, s'.broadcasts_len,
           s'.neighbours, s'.neighbours_used, s'.neighbour_hint, s'.keep_ms, s'.unreachable_ms, s'.resolution_serial, s'.nd, s'.owed, s'.owed_start,
           s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
           s'.upward_notices,
           s'.now, s'.due, s'.arp_due, s'.deferred, s'.last_deferral, s'.prior_deferral) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_len.val ≤ s.owed_len.val ∧
        (AnycastOwedFresh s ∨ s'.owed_len = s.owed_len → s' = s) ∧
        (∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
          ∀ t0 : U64, out.anycast_at = .At t0 →
            s.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s s.now = true) ∧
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
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, fun _ => rfl, htake ▸ hpre, fun h1 h2 => ⟨h1, h2⟩, inv⟩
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
            ∀ t0 : U64, out.anycast_at = .At t0 →
              s.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s s.now = true := by
          rw [hk1_val, htake_succ, hitem_c, owedNds_append]
          intro out hout
          have hnil : owedNds [Owed.Arp a] = [] := rfl
          rw [hnil, List.append_nil] at hout; exact hpre out hout
        obtain ⟨s', es, q', hloop, hruns, hsil, hs'_eq, hs'_len, hkept, hpost_exp, hclean, hinv'⟩ :=
          ih inv k1 (by omega) (by omega) hpre1
        refine ⟨s', es, q', ?_, hruns, hsil, hs'_eq, hs'_len, hkept, hpost_exp, hclean, hinv'⟩
        rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
        simp only [hidx, Std.bind_ok, array_as_ref_eq, hitem, hitem_c, Bool.false_eq_true, ↓reduceIte, hk1]
        exact hloop
      | Nd out =>
        have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
          have hsp := U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
            (by simp [LinkEffect.max_rtr_solicitation_delay_ms_eq]; have := u64_max_nat; omega)
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
          have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [LinkEffect.max_rtr_solicitation_delay_ms_eq])
          rwa [this] at hr
        have hexp_comp : ∃ expired : Bool,
            (match out.anycast_at with
             | .Never => ok false
             | .At t => do
                 let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
                 let b ← elapsed s.now t i
                 if b then
                   let b1 ← Link.deferred_before Mem s s.now
                   ok (¬ b1)
                 else ok false) =
            ok expired ∧
            (expired = true ↔ ∃ t0 : U64, out.anycast_at = .At t0 ∧ t0.val + 1001 ≤ s.now.val ∧
              LinkEffect.deferredBefore s s.now = false) := by
          cases ha : out.anycast_at with
          | Never => exact ⟨false, rfl, by simp⟩
          | At t =>
            have hel : elapsed s.now t 1001#u64 = ok (decide (t.val + 1001 ≤ s.now.val)) := by
              simpa using elapsed_spec s.now t 1001#u64
            refine ⟨decide (t.val + 1001 ≤ s.now.val) && !LinkEffect.deferredBefore s s.now, ?_, by simp⟩
            by_cases hle : t.val + 1001 ≤ s.now.val
            · simp [h1001, hel, hle, LinkEffect.deferred_before_eq]
            · simp [h1001, hel, hle]
        obtain ⟨expired, hexp_exec, hexp_iff⟩ := hexp_comp
        by_cases hexp_t : expired = true
        · obtain ⟨t_a, hat_eq, ht_le, hdb⟩ := hexp_iff.mp hexp_t
          obtain ⟨popped, s1, pop_owed_post⟩ :=
            pop_owed_spec s k inv.owed_start_lt inv.owed_len_le hk_lt
          have hpop := pop_owed_post.run
          have hs1_st := pop_owed_post.owed_start_lt
          have hs1_len := pop_owed_post.owed_len_dec
          have hs1_eq := pop_owed_post.frame
          have hpop_split := pop_owed_post.split
          have hpop_ring := pop_owed_post.ring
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
          rw [hnds_split] at hlive_rel
          obtain ⟨l1, sol, l2, list_forall2_split_mid_post⟩ := list_forall2_split_mid hlive_rel
          have hlv_eq := list_forall2_split_mid_post.split
          have hpre_rel := list_forall2_split_mid_post.pre_rel
          have hrel_sol := list_forall2_split_mid_post.mid_rel
          have hpost_rel := list_forall2_split_mid_post.post_rel
          subst hlv_eq
          have hrel_rest := list_forall2_append hpre_rel hpost_rel
          have hanyc : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true ∧ sol.received = t_a.val := by
            have hr6 := hrel_sol.anycast_at_ok
            by_cases ha : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true
            · rw [ite_eq_left ha] at hr6
              obtain ⟨t', ht'_eq, ht'_v⟩ := hr6
              rw [hat_eq, When.At.injEq] at ht'_eq; subst ht'_eq
              exact ⟨ha, ht'_v.symm⟩
            · rw [ite_eq_right ha, hat_eq] at hr6; cases hr6
          have hs1_f : LinkRecord.Keeps [.owed, .owedStart, .owedLen] s s1 := by
            frame_same [hs1_eq]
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
                refine LinkStep.expireUnresolvedAnycastNa_iff.mpr ⟨pre, post, m_e, { clock_le := by rw [inv.clock_eq], ipv6_on := inv.ipv6_enabled, owed_split := hq_split, missed := hm_e, anycast := hanyc.1, delay_passed := by dsimp only [_root_.Link.Nd.Host.maxAnycastDelayTime]; omega, src_specified := hunres.1, src_unresolved := hunres.2, next := ?_ }⟩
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
                (LinkStateFrame.inv_frame hinv_m [.owed, .owedStart, .owedLen] [.ndOwedNa]
                  (by frame_same using hs1_f)
                  (by frame_same)
                  (by
                    state_frame_rest
                    case owedStartLt =>
                      exact hs1_st
                    case owedLenLe =>
                      have := inv.owed_len_le; omega
                    case deferredNowFresh =>
                      exact deferredNowFresh_remove inv.deferred_now_fresh hs1_f.now hs1_f.last_deferral
                        hs1_f.prior_deferral _ _ item hring_split hpop_ring
                    case owedArpRel =>
                      rw [hs1_f.address, harps_after]; exact inv.owed_arp_rel
                    case owedNdRel =>
                      exact ⟨dr, l1 ++ l2, hperm1, fun x hx =>
                          Or.inl (missedAt_of_dropped_mem inv hm_e hperm hdrop_inv hx),
                          by rw [hs1_f.address, hnds_after]; exact hrel_rest⟩))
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
              have hmem_out : out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
                rw [hnds_split]; simp
              have hnod_from : ∀ t, s.now.val ≤ t + 1 → q.nd.deferrals t = none :=
                no_deferral_from inv.deferrals_rel inv.last_deferral_le inv.prior_deferral_lt hdb
                  (not_deferred_now inv.deferred_now_fresh hmem_out hat_eq ht_le hdb)
              have hclean1 : q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
                  q.nd.missedDeadline = false ∧ ¬ q.nd.Overdue c s.now.val := by
                intro _ hno
                exfalso
                exact hno ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨sol, hsol_mem, hanyc.1, hready,
                  by unfold _root_.Link.Nd.Host.maxAnycastDelayTime; omega,
                  fun ⟨b, hb, _⟩ => by rw [hnod_from (s.now.val - 1) (by omega)] at hb; cases hb⟩)))⟩
              refine ⟨[], q, .nil rfl, by simp, hclean1, ?_⟩
              exact
                (LinkStateFrame.inv_frame inv [.owed, .owedStart, .owedLen] []
                  (by frame_same using hs1_f)
                  (by frame_same)
                  (by
                    state_frame_rest
                    case owedStartLt =>
                      exact hs1_st
                    case owedLenLe =>
                      have := inv.owed_len_le; omega
                    case deferredNowFresh =>
                      exact deferredNowFresh_remove inv.deferred_now_fresh hs1_f.now hs1_f.last_deferral
                        hs1_f.prior_deferral _ _ item hring_split hpop_ring
                    case owedArpRel =>
                      rw [hs1_f.address, harps_after]; exact inv.owed_arp_rel
                    case owedNdRel =>
                      exact ⟨sol :: dr, l1 ++ l2, hperm1, fun x hx => by
                          rcases List.mem_cons.mp hx with rfl | hx'
                          · exact Or.inr ⟨hanyc.1, hready, by rw [hs1_f.now]; omega, by rw [hs1_f.now]; exact hnod_from⟩
                          · simpa [hs1_f.now] using hdrop_inv x hx',
                          by rw [hs1_f.address, hnds_after]; exact hrel_rest⟩))
          obtain ⟨es1, q1, hruns1, hsil1, hclean1, hinv1⟩ := hstep_exp
          have hpre1 : ∀ out' ∈ owedNds ((ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8).take k.val),
              ∀ t0 : U64, out'.anycast_at = .At t0 →
                s1.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s1 s1.now = true := by
            rw [hpop_ring, List.take_append_of_le_length (by simp [ringElems]; omega), List.take_take, Nat.min_self,
              deferredBefore_congr hs1_f.now hs1_f.last_deferral hs1_f.prior_deferral, hs1_f.now]
            exact hpre
          obtain ⟨s', es2, q', hloop, hruns2, hsil2, hs'_eq, hs'_len, -, hpost_exp, hclean2, hinv'⟩ :=
            ih hinv1 k (by omega) (by omega) hpre1
          refine ⟨s', es1 ++ es2, q', ?_, runs_append hruns1 hruns2,
            fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_f.now ▸ hsil2 e h),
            by rw [hs'_eq, hs1_eq], by omega, ?_,
            by rw [← deferredBefore_congr hs1_f.now hs1_f.last_deferral hs1_f.prior_deferral, ← hs1_f.now]
               exact hpost_exp,
            fun hnm hno => let ⟨hnm1, hno1⟩ := hclean1 hnm hno; hs1_f.now ▸ hclean2 hnm1 (hs1_f.now.symm ▸ hno1),
            hinv'⟩
          · rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
            simp only [hidx, Std.bind_ok, array_as_ref_eq, hitem, hitem_c]
            have hstep_b : (do
                let expired_ ← match out.anycast_at with
                  | When.Never => ok false
                  | When.At t => do
                      let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
                      let b ← elapsed s.now t i
                      if b then
                        let b1 ← Link.deferred_before Mem s s.now
                        ok (¬ b1)
                      else ok false
                if expired_ = true then do let (_, self1) ← Link.pop_owed Mem s k; discovery.Link.expire_anycast_owed_loop Mem self1 s.now 8#usize k
                else do let k1 ← k + 1#usize; discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1) =
                discovery.Link.expire_anycast_owed_loop Mem s1 s.now 8#usize k := by
              rw [hexp_exec, Std.bind_ok, ite_eq_left hexp_t, hpop, Std.bind_ok]; rfl
            exact hstep_b.trans (by rw [← hs1_f.now]; exact hloop)
          · intro same
            rcases same with fresh | len
            · have member : out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
                rw [hnds_split]
                simp
              exact (Nat.not_lt_of_le ht_le (fresh out member t_a hat_eq)).elim
            · have equal := congrArg UScalar.val len
              omega
        · have hexp_f : expired = false := by cases expired <;> simp at hexp_t ⊢
          have hout_nexp : ∀ t0 : U64, out.anycast_at = .At t0 →
              s.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s s.now = true := by
            intro t0 ht0
            by_cases hlt0 : s.now.val < t0.val + 1001
            · exact Or.inl hlt0
            · right
              cases hdb : LinkEffect.deferredBefore s s.now
              · exact absurd (hexp_iff.mpr ⟨t0, ht0, by omega, hdb⟩) hexp_t
              · rfl
          obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
          have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
          have hpre1 : ∀ out' ∈ owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k1.val),
              ∀ t0 : U64, out'.anycast_at = .At t0 →
                s.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s s.now = true := by
            rw [hk1_val, htake_succ, hitem_c, owedNds_append]
            intro out' hout'
            rcases List.mem_append.mp hout' with h1 | h2
            · exact hpre out' h1
            · simp [owedNds] at h2; subst h2; exact hout_nexp
          obtain ⟨s', es, q', hloop, hruns, hsil, hs'_eq, hs'_len, hkept, hpost_exp, hclean, hinv'⟩ :=
            ih inv k1 (by omega) (by omega) hpre1
          refine ⟨s', es, q', ?_, hruns, hsil, hs'_eq, hs'_len, hkept, hpost_exp, hclean, hinv'⟩
          rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, array_as_ref_eq, hitem, hitem_c]
          have hstep_b : (do
              let expired_ ← match out.anycast_at with
                | When.Never => ok false
                | When.At t => do
                    let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
                    let b ← elapsed s.now t i
                    if b then
                      let b1 ← Link.deferred_before Mem s s.now
                      ok (¬ b1)
                    else ok false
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
      refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, fun _ => rfl, htake ▸ hpre, fun h1 h2 => ⟨h1, h2⟩, inv⟩
      rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hge]

/-- What `expire_anycast_owed_spec` gives about `s'`, `es`, `q'`. -/
structure ExpireAnycastOwedSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.expire_anycast_owed Mem s s.now = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  frame : s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len }
  owed_len_le : s'.owed_len.val ≤ s.owed_len.val
  kept : AnycastOwedFresh s ∨ s'.owed_len = s.owed_len → s' = s
  anycast_fresh : (∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 →
        s.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s s.now = true)
  deadline_clean : (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
      q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val ∧
      ∃ live, q'.nd.owedNa.Perm live ∧
        List.Forall₂ (NdNaRel c q' s'.address)
          (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live)
  inv : StateInv c s' q'

/-- Full spec for `discovery.Link.expire_anycast_owed`: pops expired anycast NAs from `s.owed`,
preserving `StateInv`, every non-`owed` field of `s`, and `CleanAt` (when `missedDeadline = false`
and `¬ q.nd.Overdue c s.now.val`), and leaving no expired anycast NA in `s'.owed`. -/
theorem expire_anycast_owed_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ s' es q', ExpireAnycastOwedSpecPost c s q s' es q' := by
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice]
  obtain ⟨s', es, q', hloop, hruns, hsil, hs'_eq, hs'_len, hkept, hpost_exp, hclean, hinv'⟩ :=
    expire_anycast_owed_loop_spec s.owed_len.val inv 0#usize (Nat.zero_le _) (by simp)
      (by intro out hout; simp [owedNds] at hout)
  have hs'_now : s'.now = s.now := by rw [hs'_eq]
  refine ⟨s', es, q', ?_, hruns, hsil, hs'_eq, hs'_len, hkept, hpost_exp,
    fun hnm hno =>
      let ⟨hnm', hno'⟩ := hclean hnm hno
      ⟨hnm', hno', clean_owedNa_of_not_overdue hinv' hnm' (hs'_now.symm ▸ hno')⟩,
    hinv'⟩
  unfold discovery.Link.expire_anycast_owed
  simp only [array_as_ref_eq, Std.bind_ok, hlen8, hloop, uncurry_apply_pair]

/-- If `expire_anycast_owed` preserves `owed_len`, no entry was popped, so the state is unchanged. -/
theorem expire_anycast_owed_eq_of_len_eq {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hexp : discovery.Link.expire_anycast_owed Mem s s.now = ok s')
    (hlen : s'.owed_len = s.owed_len) : s' = s := by
  obtain ⟨out, _, _, post⟩ := expire_anycast_owed_spec inv
  obtain rfl := Result.ok_injective (post.run.symm.trans hexp)
  exact post.kept (Or.inr hlen)

end LinkLayerNdCore
