import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Results
import LinkLayer.Lemmas.Nd.Bridge.Base.LiveRow
import LinkLayer.Lemmas.Nd.Bridge.Base.NdRecvDeps
import LinkLayer.Lemmas.Nd.Bridge.Base.Quiescent
import LinkLayer.Lemmas.Nd.Bridge.Ops.Apply6
import LinkLayer.Lemmas.Nd.Bridge.Ops.PruneOwed
import LinkLayer.Lemmas.Nd.Bridge.Ops.Request
import LinkLayer.Lemmas.Nd.Bridge.Ops.Timers
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Nd.Wire.Header
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Nd.NudStep

/-! # ND Bridge: the first timer loop keeps own addresses assigned or ready

`timers_loop0_assigned_of_assigned_or_ready`, used by `resolve6_top_spec`.
-/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

theorem timers_loop0_assigned_of_assigned_or_ready {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s s' : ArrayLink} {q : _root_.Link.Calls.State}, StateInv c s q →
      ∀ (at' : Usize), at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = m →
      discovery.Link.timers_loop0 Mem s s.now at' = ok
        (s'.medium, s'.receive_limit, s'.device_mtu, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts, s'.broadcasts_capacity, s'.broadcasts_len,
         s'.neighbours, s'.neighbours_used, s'.neighbour_hint, s'.keep_ms, s'.unreachable_ms, s'.nd.own, s'.nd.own_len,
         s'.nd.cache, s'.nd.routers, s'.nd.base_reachable_ms,
         s'.nd.reachable_ms, s'.nd.retrans_ms, s'.nd.cur_hop_limit,
         s'.nd.link_mtu, s'.nd.dad_transmits,
         s'.nd.solicitations, s'.nd.solicit_at, s'.nd.random, s'.nd.nonces,
         s'.nd.generation, s'.nd.router_told, s'.nd.router_next, s'.nd.dests, s'.nd.enabled, s'.nd.enabled_at,
         s'.nd.rs_delay, s'.nd.last_rs, s'.nd.ns_unheld, s'.nd.dest_next,
         s'.owed, s'.owed_start, s'.owed_len, s'.owed_up,
         s'.owed_up_start, s'.owed_up_len, s'.upward_notices, s'.now, s'.due, s'.arp_due, s'.deferred, s'.last_deferral, s'.prior_deferral) →
      ∀ j < s.nd.own_len.val, ∀ o, s.nd.own.val[j]? = some o →
        (o.state = .Assigned ∨
          (at'.val ≤ j ∧ o.state = .Tentative ∧ o.dad.sent.val = 1 ∧
            o.last.val + s.nd.retrans_ms.val ≤ s.now.val ∧ o.deadline ≤ s.now)) →
        ∃ o', s'.nd.own.val[j]? = some o' ∧ o'.state = .Assigned := by
  intro m; induction m with
  | zero =>
    intro s s' q inv at' hle hm hl0 j hj o ho hcond
    have hnot : ¬ (at' < s.nd.own_len) := by scalar_tac
    rw [discovery.Link.timers_loop0.eq_1, ite_eq_right hnot, ok.injEq] at hl0
    have hs_eq : s = s' := by
      cases s with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ _ =>
      cases s' with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd1 _ _ _ _ _ _ _ _ _ _ _ =>
      cases nd0; cases nd1; simp only [Prod.mk.injEq] at hl0
      rcases hl0 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
    subst hs_eq
    rcases hcond with h | ⟨hle2, -⟩
    · exact ⟨o, ho, h⟩
    · omega
  | succ m ih =>
    intro s s' q inv at' hle hm hl0 j hj o ho hcond
    have hlt : at' < s.nd.own_len := by scalar_tac
    have hlt_nat : at'.val < s.nd.own_len.val := hlt
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
    obtain ⟨o_at, ho_at, hov_at⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
    have ho_at_get : s.nd.own.val[at'.val]? = some o_at := by
      rw [List.getElem?_eq_getElem (by omega)]; simp only [Array.val_to_slice] at hov_at; rw [hov_at]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hat1e : at1.val = at'.val + 1 := by simpa using hat1v
    rw [discovery.Link.timers_loop0.eq_1] at hl0
    simp only [ite_eq_left hlt, array_as_ref_eq, Std.bind_ok, ho_at] at hl0
    cases hst_at : o_at.state with
    | Tentative =>
      by_cases hdl_at : o_at.deadline ≤ s.now
      · simp only [hst_at, decide_eq_true hdl_at] at hl0
        obtain ⟨s1, _, q1, dt⟩ := dad_timer_quiescent inv at' hlt_nat o_at ho_at_get hst_at
        have hdt := dt.run
        have hs1_eq := dt.frame
        have hoth1 := dt.other_own_eq
        have inv1 := dt.inv
        have hs1_now : s1.now = s.now := by rw [hs1_eq]
        have hs1_ownl : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
        have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
        rw [hdt] at hl0
        simp only [Bool.true_and, ↓reduceIte, Std.bind_ok, hat1] at hl0
        by_cases hj_eq : j = at'.val
        · subst hj_eq; rw [ho_at_get, Option.some.injEq] at ho; subst ho
          rcases hcond with h | ⟨_, _, hsent, hle_now, _⟩
          · rw [hst_at] at h; cases h
          · have hdt_u := hdt
            unfold discovery.Link.dad_timer at hdt_u
            simp only [array_as_ref_eq, Std.bind_ok, ho_at, lift] at hdt_u
            have htr : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by rw [inv.dad_one]; decide
            obtain ⟨v, hv_exec, ready⟩ := LinkNdHostRfc.dad_done_once s.nd.retrans_ms o_at.last s.now o_at.dad
            have hv_uniq := ready.mpr ⟨hsent, hle_now⟩
            simp only [htr, hv_exec, hv_uniq, Std.bind_ok, ↓reduceIte, array_as_mut_eq] at hdt_u
            obtain ⟨⟨om, hbm⟩, him, homv, hbmv⟩ := LinkStationSend.ok_of_spec
              (Slice.index_mut_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
            let own_mid : Std.Array nd.Own 4#usize := arrayMutBack s.nd.own (hbm { om with state := nd.OwnState.Assigned })
            have hmid_val : own_mid.val = s.nd.own.val.set at'.val { om with state := .Assigned } := by
              have hb : (hbm { om with state := .Assigned }).val = s.nd.own.val.set at'.val { om with state := .Assigned } := by
                rw [show hbm _ = s.nd.own.to_slice.set at' _ from congrFun hbmv _, slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val s.nd.own _ (by rw [hb, List.length_set, hown4]; rfl)).trans hb
            have hmid4 : own_mid.val.length = 4 := by rw [hmid_val, List.length_set, hown4]
            obtain ⟨⟨om2, hbm2⟩, him2, hom2v, hbm2v⟩ := LinkStationSend.ok_of_spec
              (Slice.index_mut_usize_spec own_mid.to_slice at' (by simp [Slice.length, Array.val_to_slice, hmid4]; exact hat4))
            let own1 : Std.Array nd.Own 4#usize := arrayMutBack own_mid (hbm2 { om2 with deadline := core.num.U64.MAX })
            have hown1_val : own1.val = own_mid.val.set at'.val { om2 with deadline := core.num.U64.MAX } := by
              have hb : (hbm2 { om2 with deadline := core.num.U64.MAX }).val = own_mid.val.set at'.val { om2 with deadline := core.num.U64.MAX } := by
                rw [show hbm2 _ = own_mid.to_slice.set at' _ from congrFun hbm2v _, slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val own_mid _ (by rw [hb, List.length_set, hmid4]; rfl)).trans hb
            let s_pre : ArrayLink := { s with nd := { s.nd with own := own1, generation := core.num.U64.wrapping_add s.nd.generation 1#u64 } }
            obtain ⟨_, s_fin, owe_post⟩ := owe_up_any_spec s_pre (.Address (.Assigned o_at.address))
              inv.owed_up_start_lt inv.owed_up_len_le (Nat.le_trans inv.upward_notices_le (by decide))
            have howe := owe_post.run
            have hsfin_eq := owe_post.frame
            dsimp only [own_mid, own1] at him2
            simp only [him, Std.bind_ok, uncurry_apply_pair, him2] at hdt_u
            change (do
              let (_, after) ← Link.owe_up Mem s_pre (.Address (.Assigned o_at.address))
              ok after) = ok s1 at hdt_u
            rw [howe, Std.bind_ok] at hdt_u
            change ok s_fin = ok s1 at hdt_u
            rw [ok.injEq] at hdt_u
            have hs1_own_get : s1.nd.own.val[at'.val]? = some { om2 with deadline := core.num.U64.MAX } := by
              rw [← hdt_u, hsfin_eq]; change own1.val[at'.val]? = _; rw [hown1_val, List.getElem?_set_self (by rw [hmid4]; exact hat4)]
            have hom2_st : om2.state = .Assigned := by
              have hget : own_mid.val[at'.val]? = some { om with state := .Assigned } := by
                rw [hmid_val, List.getElem?_set_self (by omega)]
              simp only [Array.val_to_slice] at hom2v
              have h2 := List.getElem?_eq_getElem (by rw [hmid4]; exact hat4)
              rw [hget, ← hom2v, Option.some.injEq] at h2; rw [← h2]
            exact ih inv1 at1 (by rw [hs1_ownl]; omega) (by rw [hs1_ownl]; omega) (hs1_now ▸ hl0)
              at'.val (by rw [hs1_ownl]; exact hj) _ hs1_own_get (Or.inl hom2_st)
        · have ho1 : s1.nd.own.val[j]? = some o := by rw [hoth1 j (by have := inv.own_len_le; omega) hj_eq]; exact ho
          exact ih inv1 at1 (by rw [hs1_ownl]; omega) (by rw [hs1_ownl]; omega) (hs1_now ▸ hl0)
            j (by rw [hs1_ownl]; exact hj) o ho1
            (hcond.imp id (fun h => ⟨by omega, h.2.1, h.2.2.1, by rw [hs1_now, hs1_ret]; exact h.2.2.2.1,
              by rw [hs1_now]; exact h.2.2.2.2⟩))
      · simp only [hst_at, decide_eq_false hdl_at, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hat1] at hl0
        have hj_ne : j ≠ at'.val ∨ o.state = .Assigned := by
          rcases hcond with h | ⟨_, _, _, _, hdl⟩
          · exact Or.inr h
          · left; intro heq; subst heq; rw [ho_at_get, Option.some.injEq] at ho; subst ho; exact hdl_at hdl
        exact ih inv at1 (by omega) (by omega) hl0 j hj o ho
          (match hj_ne with
           | Or.inr ha => Or.inl ha
           | Or.inl hne => hcond.imp id (fun h => ⟨by omega, h.2⟩))
    | Assigned | Duplicate =>
      simp only [hst_at, Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1] at hl0
      have hj_ne : j ≠ at'.val ∨ o.state = .Assigned := by
        rcases hcond with h | ⟨_, hst, _⟩
        · exact Or.inr h
        · left; intro heq; subst heq; rw [ho_at_get, Option.some.injEq] at ho; subst ho; rw [hst_at] at hst; cases hst
      exact ih inv at1 (by omega) (by omega) hl0 j hj o ho
        (match hj_ne with
         | Or.inr ha => Or.inl ha
         | Or.inl hne => hcond.imp id (fun h => ⟨by omega, h.2⟩))

end LinkLayerNdBridge
