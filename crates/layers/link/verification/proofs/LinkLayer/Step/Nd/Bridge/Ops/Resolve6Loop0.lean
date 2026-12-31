import LinkLayer.Effect.Discovery.DadTimer
import LinkLayer.Lemmas.Nd.Bridge.Base.Quiescent

/-! # ND Bridge: the first timer loop keeps own addresses assigned or ready

`timers_loop0_assigned_of_assigned_or_ready`, used by `resolve6_top_spec`.
-/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

variable {lm : _root_.Link.Calls.LinkMemory}

theorem timers_loop0_assigned_of_assigned_or_ready {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s s' : lm.State} {q : _root_.Link.Calls.State}, StateInv c s q →
      ∀ (at' : Usize), at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = m →
      discovery.Link.timers_loop0 lm.mem s s.now at' = ok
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
        ((o.state = .Assigned ∧ o.anycast = false) ∨
          (at'.val ≤ j ∧ o.state = .Tentative ∧ o.dad.sent.val = 1 ∧
            o.last.val + s.nd.retrans_ms.val ≤ s.now.val ∧ o.deadline ≤ s.now)) →
        ∃ o', s'.nd.own.val[j]? = some o' ∧ o'.state = .Assigned ∧ o'.anycast = false := by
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
    simp only [ite_eq_left hlt, link_places, Std.bind_ok, ho_at] at hl0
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
          · rw [hst_at] at h; cases h.1
          · have huni_at : o_at.anycast = false := (inv.own_dad_inv at'.val hlt_nat o_at ho_at_get hst_at).unicast
            have row : s1.nd.own.val[at'.val]? = some (LinkEffect.assignedRow o_at) := by
              have htr : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by rw [inv.dad_one]; decide
              obtain ⟨v, hv_exec, ready⟩ := LinkNdHostRfc.dad_done_once s.nd.retrans_ms o_at.last s.now o_at.dad
              cases (LinkEffect.dad_timer_effect ho_at_get).mp hdt with
              | waits goes_on test =>
                rw [htr, hv_exec] at test
                exact absurd ((Library.ok_inj test).symm.trans (ready.mpr ⟨hsent, hle_now⟩)) goes_on
              | ends _ owe =>
                rw [(LinkEffect.queue_up_keeps_parts lm.mem ((LinkEffect.owe_up_run lm.mem).mp owe)).nd]
                exact (congrArg (·[at'.val]?) (Array.set_val_eq ..)).trans (List.getElem?_set_self (by omega))
            exact ih inv1 at1 (by rw [hs1_ownl]; omega) (by rw [hs1_ownl]; omega) (hs1_now ▸ hl0)
              at'.val (by rw [hs1_ownl]; exact hj) _ row (Or.inl ⟨rfl, huni_at⟩)
        · have ho1 : s1.nd.own.val[j]? = some o := by rw [hoth1 j (by have := inv.own_len_le; omega) hj_eq]; exact ho
          exact ih inv1 at1 (by rw [hs1_ownl]; omega) (by rw [hs1_ownl]; omega) (hs1_now ▸ hl0)
            j (by rw [hs1_ownl]; exact hj) o ho1
            (hcond.imp id (fun h => ⟨by omega, h.2.1, h.2.2.1, by rw [hs1_now, hs1_ret]; exact h.2.2.2.1,
              by rw [hs1_now]; exact h.2.2.2.2⟩))
      · simp only [hst_at, decide_eq_false hdl_at, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hat1] at hl0
        have hj_ne : j ≠ at'.val ∨ (o.state = .Assigned ∧ o.anycast = false) := by
          rcases hcond with h | ⟨_, _, _, _, hdl⟩
          · exact Or.inr h
          · left; intro heq; subst heq; rw [ho_at_get, Option.some.injEq] at ho; subst ho; exact hdl_at hdl
        exact ih inv at1 (by omega) (by omega) hl0 j hj o ho
          (match hj_ne with
           | Or.inr ha => Or.inl ha
           | Or.inl hne => hcond.imp id (fun h => ⟨by omega, h.2⟩))
    | Assigned | Duplicate =>
      simp only [hst_at, Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1] at hl0
      have hj_ne : j ≠ at'.val ∨ (o.state = .Assigned ∧ o.anycast = false) := by
        rcases hcond with h | ⟨_, hst, _⟩
        · exact Or.inr h
        · left; intro heq; subst heq; rw [ho_at_get, Option.some.injEq] at ho; subst ho; rw [hst_at] at hst; cases hst
      exact ih inv at1 (by omega) (by omega) hl0 j hj o ho
        (match hj_ne with
         | Or.inr ha => Or.inl ha
         | Or.inl hne => hcond.imp id (fun h => ⟨by omega, h.2⟩))

end LinkLayerNdBridge
