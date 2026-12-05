import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Progress.Agree
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.Progress.SimInv
import LinkLayer.Lemmas.Progress.SimStep

/-! # Progress, recoverability, `wake`, quiescence, and `linkRank` for `Link<Arrays>`

This file: `simDeadlines`, `sim_finish`, `stateInv_to_simInv`, `not_overdue_recoverable`, `onTime_of_not_overdue`, `onTime_of_stateInv`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerProgress

/-- Collect all active ND timer deadlines for Priority 5. -/
def simDeadlines (dom : List Ip6) (q : _root_.Link.Calls.State) : List Nat :=
  (q.nd.own.filterMap fun o =>
    match o.status with
    | .assigned _ => none
    | .tentative d =>
      if d.sent = 0 then
        some (max (max (match (q.nd.dadTimes o.address).getLast? with
          | none => q.nd.started o.address
          | some prev => prev + q.nd.vars.retransTimer) (q.nd.dadRetryAt o.address))
          q.nd.retransChangedAt)
      else
        some (max ((q.nd.dadTimes o.address).getLast?.getD 0 + q.nd.vars.retransTimer) q.nd.retransChangedAt)) ++
  (dom.filterMap fun a =>
    match q.nd.cache a with
    | none => none
    | some en =>
      match en.reach with
      | .reachable | .stale => none
      | .delay => some (q.nd.since a + delayFirstProbeTime)
      | .incomplete | .probe =>
        if (a, .multicastNs) ∉ q.nd.owedNs ∧ (a, .unicastNs) ∉ q.nd.owedNs then
          some (max (q.nd.since a + q.nd.vars.retransTimer) q.nd.retransChangedAt)
        else none) ++
  (q.nd.owedNs.map fun p =>
    max (max ((q.nd.nsTimes p.1).getLast?.getD 0) (q.nd.since p.1) + q.nd.vars.retransTimer)
      q.nd.retransChangedAt)

/-- What `sim_finish` gives about `ext`, `q_fin`. -/
structure SimFinishPost (c : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) (cur_t : Nat) (ext : List _root_.Link.Calls.Ev) (q_fin : _root_.Link.Calls.State) : Prop where
  own : (∀ e ∈ ext, (_root_.Link.Calls.rfc c).Own e)
  from_at : (_root_.Link.Calls.rfc c).From cur_t ext
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ext q_fin
  done : _root_.Link.Calls.Done c q_fin

/-- Main constructive simulation loop: from any `SimInv` state, produce an `Own` completion `ext` from `cur_t`. -/
theorem sim_finish {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    (hroom : ∀ k, c.resolutionOwedUp = some k → 0 < k) :
    ∀ (fuel : Nat) (q : _root_.Link.Calls.State) (cur_t : Nat),
      simRank dom q + simRouters rdom q ≤ fuel →
      SimInv c dom rdom q cur_t →
      ∃ ext q_fin, SimFinishPost c q cur_t ext q_fin := by
  intro fuel
  induction fuel with
  | zero =>
    intro q cur_t hrank si
    have hup : q.nd.owedUp = [] := by
      unfold simRank at hrank
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hna : q.nd.owedNa = [] := by
      unfold simRank at hrank
      cases h : q.nd.owedNa with
      | nil => rfl
      | cons s rest =>
        rw [h] at hrank; simp only [List.map_cons, List.sum_cons] at hrank
        have hpos : 0 < simNaWeight q s := by unfold simNaWeight; split <;> omega
        omega
    have hown : ∀ o ∈ q.nd.own, ∀ d, o.status ≠ .tentative d := by
      intro o ho d hst
      unfold simRank at hrank
      obtain ⟨pre, post, hsp⟩ := List.append_of_mem ho
      rw [hsp] at hrank
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, simOwnWeight, hst] at hrank
      omega
    have hcache : ∀ a en, q.nd.cache a = some en → en.reach = .reachable ∨ en.reach = .stale := by
      intro a en hc
      cases hr : en.reach with
      | reachable => exact Or.inl rfl
      | stale => exact Or.inr rfl
      | delay =>
        have ha := si.cache_dom a en hc (Or.inr (Or.inl hr))
        obtain ⟨pre, post, hsp⟩ := List.append_of_mem ha
        unfold simRank at hrank; rw [hsp] at hrank
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, simCacheWeight, hc, hr] at hrank
        omega
      | incomplete =>
        have ha := si.cache_dom a en hc (Or.inl hr)
        have hsl := si.sent_le a en hc (Or.inl hr)
        obtain ⟨pre, post, hsp⟩ := List.append_of_mem ha
        unfold simRank at hrank; rw [hsp] at hrank
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, simCacheWeight, hc, hr] at hrank
        omega
      | probe =>
        have ha := si.cache_dom a en hc (Or.inr (Or.inr hr))
        have hsl := si.sent_le a en hc (Or.inr hr)
        obtain ⟨pre, post, hsp⟩ := List.append_of_mem ha
        unfold simRank at hrank; rw [hsp] at hrank
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, simCacheWeight, hc, hr] at hrank
        omega
    have hns : q.nd.owedNs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨a, act⟩ hm
      obtain ⟨-, -, hcas⟩ := si.owedNs_inv a act hm
      rcases hcas with ⟨-, en, hc, hr⟩ | ⟨-, en, hc, hr⟩ <;>
        (rcases hcache a en hc with h | h <;> (rw [hr] at h; cases h))
    obtain ⟨ext, q_fin, quiescent_post⟩ := sim_finish_quiescent si hup hna hns hown hcache (routers_none_of_simRouters si (by omega))
    exact ⟨ext, q_fin,
        { own := quiescent_post.own, from_at := quiescent_post.from_at,
          runs := quiescent_post.runs, done := quiescent_post.done }⟩
  | succ fuel ih =>
    intro q cur_t hrank si
    -- Priority 1: owedUp
    cases hup : q.nd.owedUp with
    | cons u rest =>
      obtain ⟨q', sim_step_up_post⟩ := sim_step_up si hup
      have hstep := sim_step_up_post.step
      have hrq := sim_step_up_post.routers_eq
      have hown := sim_step_up_post.own
      have hfrom := sim_step_up_post.from_at
      have si' := sim_step_up_post.inv
      have hlt := sim_step_up_post.rank_lt
      obtain ⟨ext, q_fin, ih_post⟩ := ih q' cur_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
      have hown2 := ih_post.own
      have hfrom2 := ih_post.from_at
      have hrun2 := ih_post.runs
      have hdone := ih_post.done
      exact ⟨[.up u] ++ ext, q_fin,
          { own := own_append (fun e he => by simp at he; subst he; exact hown) hown2,
            from_at := from_append hfrom hfrom2, runs := runs_append (runs_single_step hstep) hrun2,
            done := hdone }⟩
    | nil =>
      -- Priority 2: ready owedNa
      by_cases hready_ex : ∃ s ∈ q.nd.owedNa,
          isUnspecified s.ip.src = true ∨ (q.nd.cache s.ip.src).any (·.reach != .incomplete) = true
      · obtain ⟨s, hs, hready⟩ := hready_ex
        obtain ⟨e, q', sim_step_na_post⟩ := sim_step_na si hs hready
        have hstep := sim_step_na_post.step
        have hrq := sim_step_na_post.routers_eq
        have hown := sim_step_na_post.own
        have hfrom := sim_step_na_post.from_time
        have si' := sim_step_na_post.inv
        have hlt := sim_step_na_post.rank_lt
        obtain ⟨ext, q_fin, ih_post⟩ := ih q' cur_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
        have hown2 := ih_post.own
        have hfrom2 := ih_post.from_at
        have hrun2 := ih_post.runs
        have hdone := ih_post.done
        exact ⟨[e] ++ ext, q_fin,
            { own := own_append (fun e' he' => by simp at he'; subst he'; exact hown) hown2,
              from_at := from_append hfrom hfrom2,
              runs := runs_append (runs_single_step hstep) hrun2, done := hdone }⟩
      · have hno_ready_all : ∀ s ∈ q.nd.owedNa,
            isUnspecified s.ip.src = false ∧ (q.nd.cache s.ip.src).any (·.reach != .incomplete) = false := by
          intro s hs
          have hnot : ¬ (isUnspecified s.ip.src = true ∨ (q.nd.cache s.ip.src).any (·.reach != .incomplete) = true) :=
            fun hc => hready_ex ⟨s, hs, hc⟩
          push Not at hnot
          exact ⟨Bool.eq_false_iff.mpr hnot.1, Bool.eq_false_iff.mpr hnot.2⟩
        -- Priority 3: unresolved owedNa with cache = none and no cooldown running
        by_cases hres_ex : ∃ s ∈ q.nd.owedNa, q.nd.cache s.ip.src = none ∧ ¬ q.nd.CoolingDown s.ip.src cur_t
        · obtain ⟨s, hs, hc_none, hcool⟩ := hres_ex
          obtain ⟨q', sim_step_resolve_post⟩ :=
            sim_step_resolve si hs (hno_ready_all s hs).1 hc_none hcool
          have hstep := sim_step_resolve_post.step
          have hrq := sim_step_resolve_post.routers_eq
          have hown := sim_step_resolve_post.own
          have hfrom := sim_step_resolve_post.from_at
          have si' := sim_step_resolve_post.inv
          have hlt := sim_step_resolve_post.rank_lt
          obtain ⟨ext, q_fin, ih_post⟩ := ih q' cur_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
          have hown2 := ih_post.own
          have hfrom2 := ih_post.from_at
          have hrun2 := ih_post.runs
          have hdone := ih_post.done
          exact ⟨[.resolve cur_t s.ip.src] ++ ext, q_fin,
              { own := own_append (fun e he => by simp at he; subst he; exact hown) hown2,
                from_at := from_append hfrom hfrom2,
                runs := runs_append (runs_single_step hstep) hrun2, done := hdone }⟩
        · -- Priority 4: unsendable owedNs (no assigned address)
          by_cases huns : q.nd.owedNs ≠ [] ∧ ¬ ∃ x, q.nd.assigned x = true
          · cases hns_eq : q.nd.owedNs with
            | nil => exact absurd hns_eq huns.1
            | cons p rest =>
              have hpmem : (p.1, p.2) ∈ q.nd.owedNs := by rw [hns_eq]; exact List.mem_cons_self
              obtain ⟨q', sim_step_nsUnsendable_post⟩ := sim_step_nsUnsendable si hpmem huns.2
              have hstep := sim_step_nsUnsendable_post.step
              have hrq := sim_step_nsUnsendable_post.routers_eq
              have hown := sim_step_nsUnsendable_post.own
              have hfrom := sim_step_nsUnsendable_post.from_at
              have si' := sim_step_nsUnsendable_post.inv
              have hlt := sim_step_nsUnsendable_post.rank_lt
              obtain ⟨ext, q_fin, ih_post⟩ := ih q' cur_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
              have hown2 := ih_post.own
              have hfrom2 := ih_post.from_at
              have hrun2 := ih_post.runs
              have hdone := ih_post.done
              exact ⟨[.nsUnsendable cur_t p.1 p.2] ++ ext, q_fin,
                  { own := own_append (fun e he => by simp at he; subst he; exact hown) hown2,
                    from_at := from_append hfrom hfrom2,
                    runs := runs_append (runs_single_step hstep) hrun2, done := hdone }⟩
          · -- Priority 5: collect all active deadlines
            let dls := simDeadlines dom q
            let rls : List Nat := rdom.filterMap q.nd.routers
            -- the ends of the failure cooldowns that hold back an owed NA's resolution
            let cls : List Nat := q.nd.owedNa.filterMap fun s =>
              match q.nd.cache s.ip.src with
              | none => q.nd.failedUntil s.ip.src
              | some _ => none
            by_cases hdl_nil : dls ++ rls ++ cls = []
            · -- No active deadlines -> quiescent!
              have hrls_nil : rls = [] :=
                (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hdl_nil).1).2
              have hcls_nil : cls = [] := (List.append_eq_nil_iff.mp hdl_nil).2
              replace hdl_nil : dls = [] :=
                (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hdl_nil).1).1
              have hns_nil : q.nd.owedNs = [] := by
                cases h : q.nd.owedNs with
                | nil => rfl
                | cons p rest =>
                  exfalso; simp only [dls, simDeadlines, h, List.map_cons, List.append_eq_nil_iff] at hdl_nil
                  cases hdl_nil.2
              have hown_done : ∀ o ∈ q.nd.own, ∀ d, o.status ≠ .tentative d := by
                intro o ho d hst
                have hmem_dl : (if d.sent = 0 then
                    max (max (match (q.nd.dadTimes o.address).getLast? with
                      | none => q.nd.started o.address
                      | some prev => prev + q.nd.vars.retransTimer) (q.nd.dadRetryAt o.address))
                      q.nd.retransChangedAt
                  else
                    max ((q.nd.dadTimes o.address).getLast?.getD 0 + q.nd.vars.retransTimer) q.nd.retransChangedAt) ∈ dls := by
                  simp only [dls, simDeadlines, List.mem_append, List.mem_filterMap]
                  left; left; refine ⟨o, ho, ?_⟩
                  simp only [hst]; split <;> rfl
                rw [hdl_nil] at hmem_dl; cases hmem_dl
              have hcache_done : ∀ a en, q.nd.cache a = some en → en.reach = .reachable ∨ en.reach = .stale := by
                intro a en hc
                cases hr : en.reach with
                | reachable => exact Or.inl rfl
                | stale => exact Or.inr rfl
                | delay =>
                  have ha := si.cache_dom a en hc (Or.inr (Or.inl hr))
                  have hmem_dl : q.nd.since a + delayFirstProbeTime ∈ dls := by
                    simp only [dls, simDeadlines, List.mem_append, List.mem_filterMap]
                    left; right; exact ⟨a, ha, by simp [hc, hr]⟩
                  rw [hdl_nil] at hmem_dl; cases hmem_dl
                | incomplete =>
                  have ha := si.cache_dom a en hc (Or.inl hr)
                  have hmem_dl : max (q.nd.since a + q.nd.vars.retransTimer) q.nd.retransChangedAt ∈ dls := by
                    simp only [dls, simDeadlines, List.mem_append, List.mem_filterMap]
                    left; right; exact ⟨a, ha, by simp [hc, hr, hns_nil]⟩
                  rw [hdl_nil] at hmem_dl; cases hmem_dl
                | probe =>
                  have ha := si.cache_dom a en hc (Or.inr (Or.inr hr))
                  have hmem_dl : max (q.nd.since a + q.nd.vars.retransTimer) q.nd.retransChangedAt ∈ dls := by
                    simp only [dls, simDeadlines, List.mem_append, List.mem_filterMap]
                    left; right; exact ⟨a, ha, by simp [hc, hr, hns_nil]⟩
                  rw [hdl_nil] at hmem_dl; cases hmem_dl
              have hna_nil : q.nd.owedNa = [] := by
                apply List.eq_nil_iff_forall_not_mem.mpr
                intro s hs
                have hnr := (hno_ready_all s hs).2
                cases hc : q.nd.cache s.ip.src with
                | none =>
                  refine hres_ex ⟨s, hs, hc, ?_⟩
                  rintro ⟨expiry, hfu, -⟩
                  have hmem : expiry ∈ cls := List.mem_filterMap.mpr ⟨s, hs, by simp [hc, hfu]⟩
                  rw [hcls_nil] at hmem; cases hmem
                | some en =>
                  rcases hcache_done s.ip.src en hc with hr | hr <;> (rw [hc] at hnr; simp [hr] at hnr)
              obtain ⟨ext, q_fin, quiescent_post⟩ := sim_finish_quiescent si hup hna_nil hns_nil hown_done hcache_done (fun a => by
                cases h : q.nd.routers a with
                | none => rfl
                | some d =>
                  have hmem : d ∈ rls := List.mem_filterMap.mpr ⟨a, si.routers_dom a d h, h⟩
                  rw [hrls_nil] at hmem; cases hmem)
              exact ⟨ext, q_fin,
                  { own := quiescent_post.own, from_at := quiescent_post.from_at,
                    runs := quiescent_post.runs, done := quiescent_post.done }⟩
            · -- Active deadlines exist: advance to next_t = max cur_t (listMin dls hdl_nil)
              let m := listMin (dls ++ rls ++ cls) hdl_nil
              let next_t := max cur_t m
              have hle : cur_t ≤ next_t := le_max_left _ _
              have hm_le : m ≤ next_t := le_max_right _ _
              have hm_mem : m ∈ dls ++ rls ++ cls := listMin_mem (dls ++ rls ++ cls) hdl_nil
              have hm_min : ∀ z ∈ dls ++ rls ++ cls, m ≤ z := listMin_le (dls ++ rls ++ cls) hdl_nil
              have hnod_next : ¬ q.nd.Overdue c next_t := by
                by_cases hcur : next_t = cur_t
                · rw [hcur]; exact si.not_overdue
                · have hnt_eq : next_t = m := by omega
                  rw [hnt_eq]
                  rintro ⟨-, ⟨a, d, htest, hcas⟩ | ⟨a, en, hc, hcas⟩ | ⟨a, act, hmem, hlt⟩ | ⟨s, hs, -, hready, -⟩ |
                    ⟨a, d, hra, hlt⟩⟩
                  · obtain ⟨o, ho, haeq, hst⟩ := si.mem_of_test htest
                    have hd_le := si.dad_inv o ho d hst
                    rcases hcas with ⟨hlt1, hlt2⟩ | ⟨heq1, hlt2⟩
                    · have hs0 : d.sent = 0 := by rw [si.transmits_one] at hlt1; omega
                      have hdl_mem : max (max (match (q.nd.dadTimes o.address).getLast? with
                          | none => q.nd.started o.address
                          | some prev => prev + q.nd.vars.retransTimer) (q.nd.dadRetryAt o.address))
                          q.nd.retransChangedAt ∈ dls := by
                        simp only [dls, simDeadlines, List.mem_append, List.mem_filterMap]
                        left; left; exact ⟨o, ho, by simp [hst, hs0]⟩
                      have h1 := hm_min _ (List.mem_append_left _ (List.mem_append_left _ hdl_mem))
                      subst haeq
                      cases hgl : (q.nd.dadTimes o.address).getLast? <;> simp only [hgl] at h1 hlt2 <;> omega
                    · have hs1 : d.sent = 1 := by rw [si.transmits_one] at heq1; omega
                      have hdl_mem : max ((q.nd.dadTimes o.address).getLast?.getD 0 + q.nd.vars.retransTimer) q.nd.retransChangedAt ∈ dls := by
                        simp only [dls, simDeadlines, List.mem_append, List.mem_filterMap]
                        left; left; exact ⟨o, ho, by simp [hst, hs1]⟩
                      have h1 := hm_min _ (List.mem_append_left _ (List.mem_append_left _ hdl_mem))
                      subst haeq
                      cases hgl : (q.nd.dadTimes o.address).getLast? <;> simp only [hgl] at h1 hlt2 <;> omega
                  · rcases hcas with ⟨hr, hlt⟩ | ⟨hr, hnm, hnu, hlt⟩
                    · have ha := si.cache_dom a en hc (Or.inr (Or.inl hr))
                      have hdl_mem : q.nd.since a + delayFirstProbeTime ∈ dls := by
                        simp only [dls, simDeadlines, List.mem_append, List.mem_filterMap]
                        left; right; exact ⟨a, ha, by simp [hc, hr]⟩
                      have h1 := hm_min _ (List.mem_append_left _ (List.mem_append_left _ hdl_mem)); omega
                    · have ha := si.cache_dom a en hc (by rcases hr with h | h <;> simp [h])
                      have hdl_mem : max (q.nd.since a + q.nd.vars.retransTimer) q.nd.retransChangedAt ∈ dls := by
                        simp only [dls, simDeadlines, List.mem_append, List.mem_filterMap]
                        left; right
                        refine ⟨a, ha, ?_⟩
                        rcases hr with h | h <;> simp [hc, h, hnm, hnu]
                      have h1 := hm_min _ (List.mem_append_left _ (List.mem_append_left _ hdl_mem)); omega
                  · have hdl_mem : max (max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + q.nd.vars.retransTimer) q.nd.retransChangedAt ∈ dls := by
                      simp only [dls, simDeadlines, List.mem_append, List.mem_map]
                      right; exact ⟨(a, act), hmem, rfl⟩
                    have h1 := hm_min _ (List.mem_append_left _ (List.mem_append_left _ hdl_mem)); omega
                  · exact hready_ex ⟨s, hs, hready⟩
                  · have hdl_mem : d ∈ rls := List.mem_filterMap.mpr ⟨a, si.routers_dom a d hra, hra⟩
                    have h1 := hm_min _ (List.mem_append_left _ (List.mem_append_right _ hdl_mem)); omega
              by_cases hrl : m ∈ rls
              · -- Case 5d: a default router's lifetime ended
                obtain ⟨r, -, hr⟩ := List.mem_filterMap.mp hrl
                obtain ⟨q', sim_step_routerExpires_post⟩ :=
                  sim_step_routerExpires si hle hnod_next hr hm_le
                have hstep := sim_step_routerExpires_post.step
                have hown := sim_step_routerExpires_post.own
                have hfrom := sim_step_routerExpires_post.from_time
                have si' := sim_step_routerExpires_post.sim_inv
                have hrank_eq := sim_step_routerExpires_post.rank_eq
                have hlt := sim_step_routerExpires_post.routers_lt
                obtain ⟨ext, q_fin, ih_post⟩ := ih q' next_t (by omega) si'
                have hown2 := ih_post.own
                have hfrom2 := ih_post.from_at
                have hrun2 := ih_post.runs
                have hdone := ih_post.done
                exact ⟨[.routerExpires next_t r] ++ ext, q_fin,
                    { own := own_append (fun e' he' => by simp at he'; subst he'; exact hown) hown2,
                      from_at := from_mono hle (from_append hfrom hfrom2),
                      runs := runs_append (runs_single_step hstep) hrun2, done := hdone }⟩
              by_cases hcl : m ∈ cls
              · -- Case 5e: an owed NA's failure cooldown ended; start its resolution
                obtain ⟨s, hs, hsome⟩ := List.mem_filterMap.mp hcl
                cases hc_s : q.nd.cache s.ip.src with
                | some _ => simp [hc_s] at hsome
                | none =>
                  simp only [hc_s] at hsome
                  have hcool : ¬ q.nd.CoolingDown s.ip.src next_t := by
                    rintro ⟨expiry, hfu, hlt⟩
                    have heq : m = expiry := Option.some.inj (hsome.symm.trans hfu)
                    omega
                  obtain ⟨q', sim_step_resolve_post⟩ :=
                    sim_step_resolve (si.advance hle hnod_next) hs (hno_ready_all s hs).1 hc_s hcool
                  have hstep := sim_step_resolve_post.step
                  have hrq := sim_step_resolve_post.routers_eq
                  have hown := sim_step_resolve_post.own
                  have hfrom := sim_step_resolve_post.from_at
                  have si' := sim_step_resolve_post.inv
                  have hlt := sim_step_resolve_post.rank_lt
                  obtain ⟨ext, q_fin, ih_post⟩ := ih q' next_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
                  have hown2 := ih_post.own
                  have hfrom2 := ih_post.from_at
                  have hrun2 := ih_post.runs
                  have hdone := ih_post.done
                  exact ⟨[.resolve next_t s.ip.src] ++ ext, q_fin,
                      { own := own_append (fun e he => by simp at he; subst he; exact hown) hown2,
                        from_at := from_mono hle (from_append hfrom hfrom2),
                        runs := runs_append (runs_single_step hstep) hrun2, done := hdone }⟩
              replace hm_mem : m ∈ dls := by
                rcases List.mem_append.mp hm_mem with h | h
                · rcases List.mem_append.mp h with h | h
                  · exact h
                  · exact absurd h hrl
                · exact absurd h hcl
              -- Now dispatch on which list produced m ∈ dls
              simp only [dls, simDeadlines, List.mem_append] at hm_mem
              rcases hm_mem with (h1 | h2) | h3
              · -- Case 5a: DAD timer
                rw [List.mem_filterMap] at h1
                obtain ⟨o, ho, hsome⟩ := h1
                cases hst : o.status with
                | assigned _ => simp [hst] at hsome
                | tentative d =>
                  simp only [hst] at hsome
                  have hd_le := si.dad_inv o ho d hst
                  by_cases hs0 : d.sent = 0
                  · simp only [hs0, ↓reduceIte, Option.some.injEq] at hsome
                    have hdue : max (match (q.nd.dadTimes o.address).getLast? with
                        | none => q.nd.started o.address
                        | some prev => prev + q.nd.vars.retransTimer) (q.nd.dadRetryAt o.address)
                        ≤ next_t := by omega
                    obtain ⟨e, q', sim_step_dadNs_post⟩ :=
                      sim_step_dadNs si hle hnod_next ho hst hs0 hdue
                    have hstep := sim_step_dadNs_post.step
                    have hrq := sim_step_dadNs_post.routers_eq
                    have hown := sim_step_dadNs_post.own
                    have hfrom := sim_step_dadNs_post.from_time
                    have si' := sim_step_dadNs_post.sim_inv
                    have hlt := sim_step_dadNs_post.rank_lt
                    obtain ⟨ext, q_fin, ih_post⟩ := ih q' next_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
                    have hown2 := ih_post.own
                    have hfrom2 := ih_post.from_at
                    have hrun2 := ih_post.runs
                    have hdone := ih_post.done
                    exact ⟨[e] ++ ext, q_fin,
                        { own := own_append (fun e' he' => by simp at he'; subst he'; exact hown) hown2,
                          from_at := from_mono hle (from_append hfrom hfrom2),
                          runs := runs_append (runs_single_step hstep) hrun2, done := hdone }⟩
                  · simp only [hs0, ↓reduceIte, Option.some.injEq] at hsome
                    have hs1 : d.sent = 1 := by omega
                    have hdue : (q.nd.dadTimes o.address).getLast?.getD 0 + q.nd.vars.retransTimer ≤ next_t := by omega
                    obtain ⟨q', sim_step_dadEnd_post⟩ :=
                      sim_step_dadEnd si hle hnod_next ho hst hs1 hdue
                    have hstep := sim_step_dadEnd_post.step
                    have hrq := sim_step_dadEnd_post.routers_eq
                    have hown := sim_step_dadEnd_post.own
                    have hfrom := sim_step_dadEnd_post.from_at
                    have si' := sim_step_dadEnd_post.sim_inv
                    have hlt := sim_step_dadEnd_post.rank_lt
                    obtain ⟨ext, q_fin, ih_post⟩ := ih q' next_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
                    have hown2 := ih_post.own
                    have hfrom2 := ih_post.from_at
                    have hrun2 := ih_post.runs
                    have hdone := ih_post.done
                    exact ⟨[.dadEnd next_t o.address] ++ ext, q_fin,
                        { own := own_append (fun e' he' => by simp at he'; subst he'; exact hown) hown2,
                          from_at := from_mono hle (from_append hfrom hfrom2),
                          runs := runs_append (runs_single_step hstep) hrun2, done := hdone }⟩
              · -- Case 5b: Neighbor Cache timer
                rw [List.mem_filterMap] at h2
                obtain ⟨a, ha_dom, hsome⟩ := h2
                cases hc : q.nd.cache a with
                | none => simp [hc] at hsome
                | some en =>
                  simp only [hc] at hsome
                  cases hr : en.reach with
                  | reachable => simp [hr] at hsome
                  | stale => simp [hr] at hsome
                  | delay =>
                    simp only [hr, Option.some.injEq] at hsome
                    have hdue : q.nd.since a + delayFirstProbeTime ≤ next_t := by omega
                    obtain ⟨q', sim_step_delay_post⟩ :=
                      sim_step_delay si hle hnod_next hc hr hdue
                    have hstep := sim_step_delay_post.step
                    have hrq := sim_step_delay_post.routers_eq
                    have hown := sim_step_delay_post.own
                    have hfrom := sim_step_delay_post.from_at
                    have si' := sim_step_delay_post.sim_inv
                    have hlt := sim_step_delay_post.rank_lt
                    obtain ⟨ext, q_fin, ih_post⟩ := ih q' next_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
                    have hown2 := ih_post.own
                    have hfrom2 := ih_post.from_at
                    have hrun2 := ih_post.runs
                    have hdone := ih_post.done
                    exact ⟨[.nud next_t a .delayTimeout] ++ ext, q_fin,
                        { own := own_append (fun e' he' => by simp at he'; subst he'; exact hown) hown2,
                          from_at := from_mono hle (from_append hfrom hfrom2),
                          runs := runs_append (runs_single_step hstep) hrun2, done := hdone }⟩
                  | incomplete =>
                    simp only [hr] at hsome
                    split at hsome
                    · rename_i hnotin
                      simp only [Option.some.injEq] at hsome
                      have hdue : q.nd.since a + q.nd.vars.retransTimer ≤ next_t := by omega
                      obtain ⟨q', sim_step_retrans_post⟩ :=
                        sim_step_retrans si hle hnod_next (fun s' hs' => (hno_ready_all s' hs').2)
                          hc (Or.inl hr) hnotin.1 hnotin.2 hdue (owedUp_room_of_nil hroom hup)
                      have hstep := sim_step_retrans_post.step
                      have hrq := sim_step_retrans_post.routers_eq
                      have hown := sim_step_retrans_post.own
                      have hfrom := sim_step_retrans_post.from_time
                      have si' := sim_step_retrans_post.sim_inv
                      have hlt := sim_step_retrans_post.rank_lt
                      obtain ⟨ext, q_fin, ih_post⟩ := ih q' next_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
                      have hown2 := ih_post.own
                      have hfrom2 := ih_post.from_at
                      have hrun2 := ih_post.runs
                      have hdone := ih_post.done
                      exact ⟨[.nud next_t a (.retransTimeout (q.nd.sent a))] ++ ext, q_fin,
                          { own := own_append (fun e' he' => by simp at he'; subst he'; exact hown) hown2,
                            from_at := from_mono hle (from_append hfrom hfrom2),
                            runs := runs_append (runs_single_step hstep) hrun2, done := hdone }⟩
                    · cases hsome
                  | probe =>
                    simp only [hr] at hsome
                    split at hsome
                    · rename_i hnotin
                      simp only [Option.some.injEq] at hsome
                      have hdue : q.nd.since a + q.nd.vars.retransTimer ≤ next_t := by omega
                      obtain ⟨q', sim_step_retrans_post⟩ :=
                        sim_step_retrans si hle hnod_next (fun s' hs' => (hno_ready_all s' hs').2)
                          hc (Or.inr hr) hnotin.1 hnotin.2 hdue (owedUp_room_of_nil hroom hup)
                      have hstep := sim_step_retrans_post.step
                      have hrq := sim_step_retrans_post.routers_eq
                      have hown := sim_step_retrans_post.own
                      have hfrom := sim_step_retrans_post.from_time
                      have si' := sim_step_retrans_post.sim_inv
                      have hlt := sim_step_retrans_post.rank_lt
                      obtain ⟨ext, q_fin, ih_post⟩ := ih q' next_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
                      have hown2 := ih_post.own
                      have hfrom2 := ih_post.from_at
                      have hrun2 := ih_post.runs
                      have hdone := ih_post.done
                      exact ⟨[.nud next_t a (.retransTimeout (q.nd.sent a))] ++ ext, q_fin,
                          { own := own_append (fun e' he' => by simp at he'; subst he'; exact hown) hown2,
                            from_at := from_mono hle (from_append hfrom hfrom2),
                            runs := runs_append (runs_single_step hstep) hrun2, done := hdone }⟩
                    · cases hsome
              · -- Case 5c: owedNs timer
                rw [List.mem_map] at h3
                obtain ⟨⟨a, act⟩, hmem, hm_eq⟩ := h3
                have hne_ns : q.nd.owedNs ≠ [] := fun h => by rw [h] at hmem; cases hmem
                have hass_ex : ∃ src, q.nd.assigned src = true := by
                  by_contra hno
                  exact huns ⟨hne_ns, hno⟩
                obtain ⟨src, hsrc⟩ := hass_ex
                dsimp only at hm_eq
                have hdue : max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + q.nd.vars.retransTimer ≤ next_t := by omega
                obtain ⟨e, q', sim_step_ns_post⟩ :=
                  sim_step_ns si hle hnod_next hmem hsrc hdue
                have hstep := sim_step_ns_post.step
                have hrq := sim_step_ns_post.routers_eq
                have hown := sim_step_ns_post.own
                have hfrom := sim_step_ns_post.from_time
                have si' := sim_step_ns_post.sim_inv
                have hlt := sim_step_ns_post.rank_lt
                obtain ⟨ext, q_fin, ih_post⟩ := ih q' next_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
                have hown2 := ih_post.own
                have hfrom2 := ih_post.from_at
                have hrun2 := ih_post.runs
                have hdone := ih_post.done
                exact ⟨[e] ++ ext, q_fin,
                    { own := own_append (fun e' he' => by simp at he'; subst he'; exact hown) hown2,
                      from_at := from_mono hle (from_append hfrom hfrom2),
                      runs := runs_append (runs_single_step hstep) hrun2, done := hdone }⟩

/-- Build `SimInv` from `StateInv` (after draining `q.arp.owed`) with ZERO extra side-conditions. -/
theorem stateInv_to_simInv {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {t : Nat}
    (inv : StateInv c s q)
    (hnm : q.nd.missedDeadline = false)
    (hnod : ¬ q.nd.Overdue c t)
    (hclk : q.arp.clock ≤ t)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm live)
    (hnodrop : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live) :
    ∃ dom rdom, SimInv c dom rdom { q with arp := { q.arp with owed := [] } } t := by
  let cacheDom : List Ip6 :=
    s.nd.cache.val.filterMap fun n =>
      if n.address != 0#u128 &&
          (match n.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false)
      then some (ip6Of n.address) else none
  let naDom : List Ip6 :=
    live.filterMap fun sol => if isUnspecified sol.ip.src = false then some sol.ip.src else none
  let dom : List Ip6 := listDedup (cacheDom ++ naDom)
  let rdom : List Ip6 :=
    s.nd.routers.val.filterMap fun r => if r.address != 0#u128 then some (ip6Of r.address) else none
  have hmem_dom : ∀ a, a ∈ dom ↔ a ∈ cacheDom ∨ a ∈ naDom := by
    intro a; simp [dom, mem_listDedup]
  refine ⟨dom, rdom, ?_⟩
  have hown_nodup : (q.nd.own.map (·.address)).Nodup := by
    rw [inv.own_eq]
    have hnd := inv.own_nodup
    have hsub : ∀ l : List nd.Own, (l.map nd.Own.address).Nodup →
        ((l.filterMap fun o => match o.state with
          | .Tentative => some (⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩ : OwnAddress)
          | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
          | .Duplicate => none).map (·.address)).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.nodup_cons] at hl
        have ih' := ih hl.2
        cases hst : x.state with
        | Duplicate => simp [hst]; exact ih'
        | Tentative =>
          simp only [List.filterMap_cons, hst, List.map_cons, List.nodup_cons]
          refine ⟨?_, ih'⟩
          intro hm
          rw [List.mem_map] at hm
          obtain ⟨y, hy, hya⟩ := hm
          rw [List.mem_filterMap] at hy
          obtain ⟨z, hz, hzeq⟩ := hy
          have haddr_eq : ip6Of z.address = ip6Of x.address := by
            cases hsz : z.state <;> simp [hsz] at hzeq
            · subst hzeq; exact hya
            · subst hzeq; exact hya
          exact hl.1 ((ip6Of_inj haddr_eq) ▸ List.mem_map.mpr ⟨z, hz, rfl⟩)
        | Assigned =>
          simp only [List.filterMap_cons, hst, List.map_cons, List.nodup_cons]
          refine ⟨?_, ih'⟩
          intro hm
          rw [List.mem_map] at hm
          obtain ⟨y, hy, hya⟩ := hm
          rw [List.mem_filterMap] at hy
          obtain ⟨z, hz, hzeq⟩ := hy
          have haddr_eq : ip6Of z.address = ip6Of x.address := by
            cases hsz : z.state <;> simp [hsz] at hzeq
            · subst hzeq; exact hya
            · subst hzeq; exact hya
          exact hl.1 ((ip6Of_inj haddr_eq) ▸ List.mem_map.mpr ⟨z, hz, rfl⟩)
    exact hsub _ hnd
  have howedNs_nodup_raw : (s.nd.cache.val.filterMap fun n =>
      if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)).Nodup := by
    have hlen8 : s.nd.cache.val.length = 8 := s.nd.cache.property
    have haux : ∀ (l : List nd.Neighbour6),
        (∀ i j, i < l.length → j < l.length → i ≠ j →
          ∀ n1 n2, l[i]? = some n1 → l[j]? = some n2 →
            n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address) →
        (l.filterMap fun n =>
          if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)).Nodup := by
      intro l hnd
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hxs : ∀ i j, i < xs.length → j < xs.length → i ≠ j →
            ∀ n1 n2, xs[i]? = some n1 → xs[j]? = some n2 →
              n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address := by
          intro i j hi hj hne n1 n2 h1 h2
          exact hnd (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega) n1 n2 h1 h2
        have ih' := ih hxs
        simp only [List.filterMap_cons]
        by_cases hxz : x.address = 0#u128
        · simp only [hxz, beq_self_eq_true, ↓reduceIte]; exact ih'
        · have hxb : (x.address == 0#u128) = false := beq_false_of_ne hxz
          simp only [hxb, Bool.false_eq_true, ↓reduceIte]
          cases hwn : readSolicit x.want_ns with
          | none => exact ih'
          | some act =>
            simp only [Option.map_some, List.nodup_cons]
            refine ⟨?_, ih'⟩
            intro hm
            rw [List.mem_filterMap] at hm
            obtain ⟨y, hy, hyeq⟩ := hm
            obtain ⟨j, hj, hjg⟩ := List.getElem_of_mem hy
            by_cases hyz : y.address = 0#u128
            · simp [hyz] at hyeq
            · have hyzb : (y.address == 0#u128) = false := beq_false_of_ne hyz
              simp only [hyzb, Bool.false_eq_true, ↓reduceIte] at hyeq
              cases hwy : readSolicit y.want_ns with
              | none => simp [hwy] at hyeq
              | some acty =>
                simp only [hwy, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hyeq
                have haddr_eq := ip6Of_inj hyeq.1
                have hne := hnd 0 (j + 1) (by simp) (by simp; omega) (by omega) x y rfl
                  (by rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hj, hjg]) hxz hyz
                exact hne haddr_eq.symm
    exact haux s.nd.cache.val (fun i j hi hj => inv.cache_nodup i j (by omega) (by omega))
  have hfind_cache : ∀ a en, q.nd.cache a = some en →
      ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧ n.failed = false ∧
        readEntry n.entry = en := by
    intro a en hc
    rw [inv.cache_eq] at hc
    cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a)) with
    | none => rw [hf] at hc; cases hc
    | some n =>
      rw [hf] at hc
      have hlive : n.failed = false := by
        cases hfl : n.failed
        · rfl
        · simp [hfl] at hc
      simp only [Option.bind_some, hlive, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      exact ⟨n, hm, hp.1, hp.2, hlive, hc⟩
  have huniq_cache : ∀ n1 n2, n1 ∈ s.nd.cache.val → n2 ∈ s.nd.cache.val →
      n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → ip6Of n1.address = ip6Of n2.address → n1 = n2 := by
    intro n1 n2 h1 h2 hnz1 hnz2 heq
    have haddr := ip6Of_inj heq
    obtain ⟨i1, hi1, hg1⟩ := List.getElem_of_mem h1
    obtain ⟨i2, hi2, hg2⟩ := List.getElem_of_mem h2
    have hlen8 : s.nd.cache.val.length = 8 := s.nd.cache.property
    by_cases hij : i1 = i2
    · subst hij; rw [← hg1, ← hg2]
    · exfalso
      exact inv.cache_nodup i1 i2 (by omega) (by omega) hij n1 n2
        (by rw [List.getElem?_eq_getElem hi1, hg1]) (by rw [List.getElem?_eq_getElem hi2, hg2])
        hnz1 hnz2 haddr
  refine
    { dom_nodup := nodup_listDedup _
      dom_valid := fun a ha => by
        rw [hmem_dom] at ha
        rcases ha with hc | hna
        · rw [List.mem_filterMap] at hc
          obtain ⟨n, hn_mem, hneq⟩ := hc
          by_cases hcond : (n.address != 0#u128 &&
              (match n.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false)) = true
          · simp only [hcond, ↓reduceIte, Option.some.injEq] at hneq; subst hneq
            simp only [Bool.and_eq_true, bne_iff_ne] at hcond
            have hnm := inv.cache_nonmcast n hn_mem hcond.1
            have hact : n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe := by
              cases hr : n.entry.reach <;> simp [hr] at hcond
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            have hne1 := (inv.cache_fields n hn_mem hcond.1).2.2.2.2.2.2.2.1 hact
            exact ⟨by rw [isUnspecified_ip6Of]; simp only [decide_eq_false_iff_not]; exact hcond.1,
                   by rw [isLoopback_ip6Of]; simp only [decide_eq_false_iff_not]; exact hne1,
                   by rw [isMulticast_ip6Of]; simp only [decide_eq_false_iff_not]; exact hnm⟩
          · simp only [hcond, ↓reduceIte] at hneq; cases hneq
        · rw [List.mem_filterMap] at hna
          obtain ⟨sol, hsol_mem, hsoleq⟩ := hna
          by_cases hunspec : isUnspecified sol.ip.src = false
          · simp only [hunspec, ↓reduceIte, Option.some.injEq] at hsoleq; subst hsoleq
            obtain ⟨out, -, hrel⟩ := forall₂_mem_right hnodrop hsol_mem
            exact ⟨hunspec, hrel.src_nonloopback, hrel.src_nonmcast⟩
          · simp only [hunspec, ↓reduceIte] at hsoleq; cases hsoleq
      arp_owed_nil := rfl
      clock_le := hclk
      ipv6_enabled := inv.ipv6_enabled
      missed_false := hnm
      not_overdue := hnod
      transmits_one := by rw [inv.transmits_eq, inv.dad_one]; rfl
      bareIp_false := inv.bareIp_false
      mtu_bounds := by rw [inv.vars_eq]; exact inv.mtu_bounds
      own_nodup := hown_nodup
      own_valid := fun o ho => by
        rw [inv.own_eq, List.mem_filterMap] at ho
        obtain ⟨o', ho'_take, ho'_eq⟩ := ho
        obtain ⟨i, hi_len, ho'_get⟩ : ∃ i < s.nd.own_len.val, s.nd.own.val[i]? = some o' := by
          obtain ⟨i, hi, hg⟩ := List.getElem_of_mem ho'_take
          have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
          have hown_le := inv.own_len_le
          have hi1 : i < s.nd.own_len.val := by simp [List.length_take] at hi; omega
          refine ⟨i, hi1, ?_⟩
          rw [List.getElem?_eq_getElem (by omega), ← hg, List.getElem_take]
        obtain ⟨hn0, hn1, hnm⟩ := inv.own_nonzero i hi_len o' ho'_get
        cases hs' : o'.state with
        | Tentative =>
          simp only [hs', Option.some.injEq] at ho'_eq; subst ho'_eq
          exact ⟨by rw [isUnspecified_ip6Of]; simp only [decide_eq_false_iff_not]; exact hn0,
                 by rw [isLoopback_ip6Of]; simp only [decide_eq_false_iff_not]; exact hn1,
                 by rw [isMulticast_ip6Of]; simp only [decide_eq_false_iff_not]; exact hnm,
                 rfl, rfl, fun b hb => by cases hb⟩
        | Assigned =>
          simp only [hs', Option.some.injEq] at ho'_eq; subst ho'_eq
          exact ⟨by rw [isUnspecified_ip6Of]; simp only [decide_eq_false_iff_not]; exact hn0,
                 by rw [isLoopback_ip6Of]; simp only [decide_eq_false_iff_not]; exact hn1,
                 by rw [isMulticast_ip6Of]; simp only [decide_eq_false_iff_not]; exact hnm,
                 rfl, rfl, fun b hb => by cases hb; rfl⟩
        | Duplicate => simp [hs'] at ho'_eq
      dad_inv := fun o ho d hst => by
        rw [inv.own_eq, List.mem_filterMap] at ho
        obtain ⟨o', ho'_take, ho'_eq⟩ := ho
        obtain ⟨i, hi_len, ho'_get⟩ : ∃ i < s.nd.own_len.val, s.nd.own.val[i]? = some o' := by
          obtain ⟨i, hi, hg⟩ := List.getElem_of_mem ho'_take
          have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
          have hown_le := inv.own_len_le
          have hi1 : i < s.nd.own_len.val := by simp [List.length_take] at hi; omega
          refine ⟨i, hi1, ?_⟩
          rw [List.getElem?_eq_getElem (by omega), ← hg, List.getElem_take]
        cases hs' : o'.state with
        | Tentative =>
          simp only [hs', Option.some.injEq] at ho'_eq; subst ho'_eq
          cases hst
          exact (inv.own_dad_inv i hi_len o' ho'_get hs').1
        | Assigned => simp only [hs', Option.some.injEq] at ho'_eq; subst ho'_eq; cases hst
        | Duplicate => simp [hs'] at ho'_eq
      cache_dom := fun a en hc hr => by
        obtain ⟨n, hn_mem, hnz, ha_eq, -, hen_eq⟩ := hfind_cache a en hc
        rw [hmem_dom]; left
        rw [List.mem_filterMap]
        refine ⟨n, hn_mem, ?_⟩
        have hbz : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
        have hrm : (match n.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false) = true := by
          cases hnr : n.entry.reach <;> simp [← hen_eq, readEntry, readReach, hnr] at hr ⊢
        simp [hbz, hrm, ha_eq]
      cache_link := fun a en hc hne => by
        obtain ⟨n, -, -, -, -, hen_eq⟩ := hfind_cache a en hc
        rw [← hen_eq] at hne ⊢
        cases hnr : n.entry.reach with
        | Incomplete => simp [readEntry, readReach, hnr] at hne
        | Reachable | Stale | Delay | Probe => exact ⟨macOf n.entry.link, by simp [readEntry, hnr]⟩
      sent_le := fun a en hc _ => by
        obtain ⟨n, hn_mem, hnz, ha_eq, hlive, -⟩ := hfind_cache a en hc
        obtain ⟨-, -, hsent_eq, hsent_le, -⟩ := inv.cache_fields n hn_mem hnz
        rw [← ha_eq, ← hsent_eq hlive]; exact hsent_le
      owedNs_nodup := inv.owedNs_perm.nodup_iff.mpr howedNs_nodup_raw
      owedNs_uniq := fun a act₁ act₂ h1 h2 => by
        have hm1 := inv.owedNs_perm.mem_iff.mp h1
        have hm2 := inv.owedNs_perm.mem_iff.mp h2
        rw [List.mem_filterMap] at hm1 hm2
        obtain ⟨n1, hn1, he1⟩ := hm1
        obtain ⟨n2, hn2, he2⟩ := hm2
        by_cases hz1 : n1.address = 0#u128
        · simp [hz1] at he1
        · by_cases hz2 : n2.address = 0#u128
          · simp [hz2] at he2
          · have hb1 : (n1.address == 0#u128) = false := beq_false_of_ne hz1
            have hb2 : (n2.address == 0#u128) = false := beq_false_of_ne hz2
            simp only [hb1, Bool.false_eq_true, ↓reduceIte] at he1
            simp only [hb2, Bool.false_eq_true, ↓reduceIte] at he2
            cases hw1 : readSolicit n1.want_ns <;> simp [hw1] at he1
            cases hw2 : readSolicit n2.want_ns <;> simp [hw2] at he2
            have hn_eq := huniq_cache n1 n2 hn1 hn2 hz1 hz2 (by rw [he1.1, he2.1])
            subst hn_eq
            rw [hw1] at hw2; cases hw2; rw [← he1.2, ← he2.2]
      owedNs_inv := fun a act hmem => by
        have hm := inv.owedNs_perm.mem_iff.mp hmem
        rw [List.mem_filterMap] at hm
        obtain ⟨n, hn_mem, hneq⟩ := hm
        by_cases hnz : n.address = 0#u128
        · simp [hnz] at hneq
        · have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
          simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hneq
          cases hwn : n.want_ns with
          | Nothing => simp [hwn, readSolicit] at hneq
          | Multicast =>
            simp only [hwn, readSolicit, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hneq
            obtain ⟨ha_eq, hact_eq⟩ := hneq
            obtain ⟨-, -, hsent_eq, -, -, hwm, hwn_inv, -⟩ := inv.cache_fields n hn_mem hnz
            have hlive := LinkLayerNdCore.live_of_want inv hn_mem hnz (by rw [hwn]; intro h; cases h)
            have hinc : n.entry.reach = .Incomplete := hwm hwn
            have hslt : n.sent.val < 3 := (hwn_inv (by rw [hwn]; intro h; cases h)).1
            have hfind_n : q.nd.cache a = some (readEntry n.entry) := by
              rw [inv.cache_eq]
              cases hf : s.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = a)) with
              | none =>
                have hnone := List.find?_eq_none.mp hf n hn_mem
                have hbz' : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
                simp [hbz', ha_eq] at hnone
              | some n' =>
                have hm' := List.mem_of_find?_eq_some hf
                have hp' := List.find?_some hf
                simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp'
                have heq' := huniq_cache n n' hn_mem hm' hnz hp'.1 (by rw [ha_eq, hp'.2])
                subst heq'; simp [hlive]
            refine ⟨by rw [hmem_dom]; left; rw [List.mem_filterMap]; exact ⟨n, hn_mem, by simp [bne_iff_ne.mpr hnz, hinc, ha_eq]⟩,
              by rw [← ha_eq, ← hsent_eq hlive]; exact hslt,
              Or.inl ⟨hact_eq.symm, readEntry n.entry, hfind_n, by simp [readEntry, readReach, hinc]⟩⟩
          | Unicast =>
            simp only [hwn, readSolicit, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hneq
            obtain ⟨ha_eq, hact_eq⟩ := hneq
            obtain ⟨-, -, hsent_eq, -, hwu, -, hwn_inv, -⟩ := inv.cache_fields n hn_mem hnz
            have hlive := LinkLayerNdCore.live_of_want inv hn_mem hnz (by rw [hwn]; intro h; cases h)
            have hne_inc : n.entry.reach ≠ .Incomplete := hwu hwn
            have hwn_res := hwn_inv (by rw [hwn]; intro h; cases h)
            have hprb : n.entry.reach = .Probe := by
              rcases hwn_res.2 with h | h
              · exact absurd h hne_inc
              · exact h
            have hfind_n : q.nd.cache a = some (readEntry n.entry) := by
              rw [inv.cache_eq]
              cases hf : s.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = a)) with
              | none =>
                have hnone := List.find?_eq_none.mp hf n hn_mem
                have hbz' : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
                simp [hbz', ha_eq] at hnone
              | some n' =>
                have hm' := List.mem_of_find?_eq_some hf
                have hp' := List.find?_some hf
                simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp'
                have heq' := huniq_cache n n' hn_mem hm' hnz hp'.1 (by rw [ha_eq, hp'.2])
                subst heq'; simp [hlive]
            refine ⟨by rw [hmem_dom]; left; rw [List.mem_filterMap]; exact ⟨n, hn_mem, by simp [bne_iff_ne.mpr hnz, hprb, ha_eq]⟩,
              by rw [← ha_eq, ← hsent_eq hlive]; exact hwn_res.1,
              Or.inr ⟨hact_eq.symm, readEntry n.entry, hfind_n, by simp [readEntry, readReach, hprb]⟩⟩
      owedNa_inv := fun sol hsol => by
        have hlive_mem := hperm.mem_iff.mp hsol
        obtain ⟨out, -, hrel⟩ := forall₂_mem_right hnodrop hlive_mem
        obtain ⟨hrecv, -, -, -, -, -, hass, -, -, hloop, hmcast, htype, hok, htgt⟩ := hrel
        refine ⟨Nat.le_trans hrecv hclk, hass, hloop, hmcast, fun hu => ?_, htype, hok, htgt⟩
        rw [hmem_dom]; right; rw [List.mem_filterMap]
        exact ⟨sol, hlive_mem, by simp [hu]⟩
      routers_dom := fun a d hr => by
        rw [inv.routers_eq] at hr
        cases hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a)) with
        | none => rw [hf] at hr; cases hr
        | some r =>
          have hm := List.mem_of_find?_eq_some hf
          have hp := List.find?_some hf
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
          rw [List.mem_filterMap]
          exact ⟨r, hm, by simp [bne_iff_ne.mpr hp.1, hp.2]⟩ }

/-- Constructive `Recoverable`: any `StateInv` state with no missed deadline, not overdue at `t`,
`q.arp.clock ≤ t`, and `dropped = []` is `Recoverable` from `t` (zero extra side-conditions). -/
theorem not_overdue_recoverable {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State} {t : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (inv : StateInv c s q)
    (hnm : q.nd.missedDeadline = false)
    (hnod : ¬ q.nd.Overdue c t)
    (hclk : q.arp.clock ≤ t)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm live)
    (hnodrop : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live) :
    (_root_.Link.Calls.rfc c).Recoverable l t := by
  obtain ⟨ext1, hown1, htime1, hrun1⟩ :=
    drain_arp_owed inv.bareIp_false q.arp.owed.length q rfl (arp_owed_encodable_of_stateInv inv)
  obtain ⟨dom, rdom, si⟩ := stateInv_to_simInv inv hnm hnod hclk hperm hnodrop
  obtain ⟨ext2, q_fin, sim_finish_post⟩ :=
    sim_finish (fun k hk => by rw [inv.maxResolutionOwedUp_eq] at hk; cases hk; decide) (simRank dom { q with arp := { q.arp with owed := [] } } +
      simRouters rdom { q with arp := { q.arp with owed := [] } })
      { q with arp := { q.arp with owed := [] } } t (le_refl _) si
  have hown2 := sim_finish_post.own
  have hfrom2 := sim_finish_post.from_at
  have hrun2 := sim_finish_post.runs
  have hdone := sim_finish_post.done
  refine ⟨ext1 ++ ext2, own_append hown1 hown2, ?_, q_fin, ?_, hdone⟩
  · apply from_append
    · intro e he t' ht; rw [htime1 e he] at ht; cases ht
    · exact hfrom2
  · exact runs_append hrun (runs_append hrun1 hrun2)

/-! ### Top-level `MeetsRfc` wrappers (`OnTime`, `wake`, `quiescent_finished`) -/

/-- General `OnTime` helper directly from post-step `StateInv` (no dropped NAs, not overdue at `t`). -/
theorem onTime_of_not_overdue {c : _root_.Link.Calls.Config} {s' : ArrayLink}
    {l es : List _root_.Link.Calls.Ev} {q' : _root_.Link.Calls.State} {t t' : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) (l ++ es) q')
    (inv' : StateInv c s' q')
    (hnm : q'.nd.missedDeadline = false)
    (hnod : ¬ q'.nd.Overdue c t)
    (hclk : q'.arp.clock ≤ t)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q'.nd.owedNa.Perm live)
    (hnodrop : List.Forall₂ (NdNaRel c q' s'.address)
      (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live) :
    Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es t t' :=
  fun _ => not_overdue_recoverable hrun inv' hnm hnod hclk hperm hnodrop

/-- General `OnTime` helper for `LinkLayer/Top/Deps/`: discharges `OnTime` by assuming pre-step
recoverability (`missedDeadline = false`, `¬ Overdue c t'`, and `dropped = []`) and showing the
post-step state preserves them at `t`. -/
theorem onTime_of_stateInv {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {l es : List _root_.Link.Calls.Ev} {q q' : _root_.Link.Calls.State} {t t' : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (inv : StateInv c s q) (inv' : StateInv c s' q')
    (hclk_pre : s.now.val ≤ t') (hclk_post : q'.arp.clock ≤ t)
    (hpres :
      q.nd.missedDeadline = false →
      ¬ q.nd.Overdue c t' →
      (∀ live, q.nd.owedNa.Perm live →
        List.Forall₂ (NdNaRel c q s.address)
          (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live →
        q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧
          ∃ live', q'.nd.owedNa.Perm live' ∧
            List.Forall₂ (NdNaRel c q' s'.address)
              (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live')) :
    Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es t t' := by
  intro hrec
  have hnm : q.nd.missedDeadline = false := by
    cases hm : q.nd.missedDeadline
    · rfl
    · exact absurd hrec (missedDeadline_not_recoverable hrun hm t')
  have hnod : ¬ q.nd.Overdue c t' := fun hod => overdue_not_recoverable hrun hod hrec
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
  have hdrop_nil : dropped = [] := by
    cases hd : dropped with
    | nil => rfl
    | cons x rest =>
      exfalso
      have hx : x ∈ dropped := by rw [hd]; exact List.mem_cons_self
      exact dropped_not_recoverable inv hrun hperm hdrop hx t' hclk_pre hrec
  rw [hdrop_nil, List.nil_append] at hperm
  obtain ⟨hnm', hnod', live', hperm', hlive'⟩ := hpres hnm hnod live hperm hlive
  exact not_overdue_recoverable (runs_append hrun hrun_es) inv' hnm' hnod' hclk_post hperm' hlive'

/-- Exact `MeetsRfc.wake` theorem for `ArrayLink`. -/
theorem wake_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q) :
    ∃ w : U64, linkLayer.wake s = ok w ∧
      ((_root_.Link.Calls.rfc c).Recoverable l ((_root_.Link.Calls.rfc c).latest l) →
        ∀ t, ¬ (_root_.Link.Calls.rfc c).Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨_, w, wake_eval_post⟩ := wake_eval s inv.owed_start_lt inv.owed_len_le
  have hw := wake_eval_post.wake_run
  refine ⟨w, hw, ?_⟩
  intro hrec t hnrec
  have hclk_le : s.now.val ≤ (_root_.Link.Calls.rfc c).latest l := by
    rw [← inv.clock_eq]; exact runs_clock_le_latest hrun
  have hnm : q.nd.missedDeadline = false := by
    cases hm : q.nd.missedDeadline
    · rfl
    · exact absurd hrec (missedDeadline_not_recoverable hrun hm _)
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
  have hdrop_nil : dropped = [] := by
    cases hd : dropped with
    | nil => rfl
    | cons x rest =>
      exfalso
      exact dropped_not_recoverable inv hrun hperm hdrop
        (by rw [hd]; exact List.mem_cons_self) _ hclk_le hrec
  rw [hdrop_nil, List.nil_append] at hperm
  have hlatest_lt : (_root_.Link.Calls.rfc c).latest l < t := by
    by_contra hle
    exact hnrec (hrec.mono (by omega))
  have hnow_lt : s.now.val < t := by omega
  have hnot_ok : ¬ (w.val = U64.max ∨ t ≤ w.val) := by
    intro h
    have hnod := wake_not_overdue inv hperm hlive hw hnow_lt h
    exact hnrec (not_overdue_recoverable hrun inv hnm hnod (by rw [inv.clock_eq]; omega) hperm hlive)
  push Not at hnot_ok
  exact ⟨hnot_ok.1, by omega⟩

/-- Exact `MeetsRfc.prepare` (`o = none`) quiescence theorem (`Recoverable → Finished`). -/
theorem quiescent_finished {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    {w : U64} (hw : linkLayer.wake s = ok w) (hw_max : w.val = U64.max)
    (howed0 : s.owed_len.val = 0)
    (htable_fresh : ∀ ea ∈ q.arp.table, q.arp.clock < ea.2 + c.station.timeout)
    (hrec : (_root_.Link.Calls.rfc c).Recoverable l ((_root_.Link.Calls.rfc c).latest l)) :
    (_root_.Link.Calls.rfc c).Finished l := by
  have hclk_le : s.now.val ≤ (_root_.Link.Calls.rfc c).latest l := by
    rw [← inv.clock_eq]; exact runs_clock_le_latest hrun
  have hnm : q.nd.missedDeadline = false := by
    cases hm : q.nd.missedDeadline
    · rfl
    · exact absurd hrec (missedDeadline_not_recoverable hrun hm _)
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
  have hdrop_nil : dropped = [] := by
    cases hd : dropped with
    | nil => rfl
    | cons x rest =>
      exfalso
      exact dropped_not_recoverable inv hrun hperm hdrop
        (by rw [hd]; exact List.mem_cons_self) _ hclk_le hrec
  rw [hdrop_nil, List.nil_append] at hperm
  exact ⟨q, hrun, quiescent_finished_state inv hw hw_max howed0 hnm hperm hlive htable_fresh⟩

/-- Quiescence variant when `s.owed` has been pruned (`hpruned` implies `s.owed_len.val = 0`). -/
theorem quiescent_finished_of_pruned {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    {w : U64} (hw : linkLayer.wake s = ok w) (hw_max : w.val = U64.max)
    (hpruned : ∀ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 →
      out.target_link = .Resolve →
      ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination)
    (htable_fresh : ∀ ea ∈ q.arp.table, q.arp.clock < ea.2 + c.station.timeout)
    (hrec : (_root_.Link.Calls.rfc c).Recoverable l ((_root_.Link.Calls.rfc c).latest l)) :
    (_root_.Link.Calls.rfc c).Finished l :=
  quiescent_finished inv hrun hw hw_max
    (quiescent_owed_empty_of_pruned inv hw hw_max hpruned).1 htable_fresh hrec

/-! ## Section 5: Combined progress rank `linkRank` -/

/-- Pure `Nat` value of `discovery.Link.next_due`. -/
def pureNextDue (s : ArrayLink) : Nat :=
  let d0 := s.nd.solicit_at.val
  let d1 := (s.nd.own.val.take s.nd.own_len.val).foldl
    (fun acc o => match o.state with | .Tentative => min acc o.deadline.val | _ => acc) d0
  let d2 := s.nd.cache.val.foldl (fun acc n =>
    if n.address == 0#u128 then acc
    else
      let acc1 := min acc n.deadline.val
      match n.want_ns with
      | .Nothing => acc1
      | _ => min acc1 (activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val))) d1
  s.nd.routers.val.foldl (fun acc r =>
    if r.address == 0#u128 then acc else min acc r.until.val) d2

/-- Progress weight of one Neighbor Cache slot.
Notice `(want_ns == Nothing)` has HIGHER weight than `(want_ns ≠ Nothing)` so
that `neighbour_timer` moving `(sent, Nothing) → (sent, Multicast/Unicast)`
strictly decreases the weight even when `ns_unheld` delays immediate emission. -/
def cacheSlotWeight (n : nd.Neighbour6) : Nat :=
  if n.address == 0#u128 then 0
  else if n.failed then 1
  else match n.entry.reach with
    | .Reachable => 60
    | .Delay => 40
    | .Incomplete | .Probe =>
        4 * (4 - n.sent.val) + (match n.want_ns with | .Nothing => 2 | _ => 0)
    | .Stale => 0

abbrev liveCacheMatches (destination : U128) (n : nd.Neighbour6) : Bool :=
  n.address != 0#u128 && !n.failed && n.address == destination

end LinkLayerProgress
