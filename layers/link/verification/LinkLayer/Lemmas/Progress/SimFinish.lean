import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Progress.Agree
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.Progress.SimInv
import LinkLayer.Lemmas.Progress.SimStep

/-! # Progress, recoverability, `wake`, quiescence, and `linkRank` for `Link<Arrays>`

This file: `simDeadlines`, `SimFinishPost`, `sim_finish`. -/
open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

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
      -- Priority 2: ready owedNa (including any known-source queued NA under `answerOnlyKnownNs`)
      by_cases hready_ex : ∃ s ∈ q.nd.owedNa,
          c.answerOnlyKnownNs = true ∨ isUnspecified s.ip.src = true ∨
          (q.nd.cache s.ip.src).any (·.reach != .incomplete) = true
      · obtain ⟨s, hs, hready⟩ := hready_ex
        obtain ⟨es, q', sim_step_na_post⟩ : ∃ es q', SimStepNaPost c dom rdom q cur_t es q' := by
          by_cases hexp : (q.nd.own.any fun o => o.address == s.target && o.anycast) = true ∧
              s.received + maxAnycastDelayTime < cur_t
          · by_cases hcr : isUnspecified s.ip.src = true ∨
                (q.nd.cache s.ip.src).any (·.reach != .incomplete) = true
            · by_cases hmv : q.nd.Moved cur_t (s.received + maxAnycastDelayTime) (fun _ => True)
              · exact sim_step_na si hs (fun _ => Or.inr hmv) hready
              · exact absurd ⟨si.ipv6_enabled,
                  Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hs, hexp.1, hcr, hexp.2, hmv⟩)))⟩ si.not_overdue
            · push Not at hcr
              have hspec : isUnspecified s.ip.src = false := Bool.eq_false_iff.mpr hcr.1
              have hunres : (q.nd.cache s.ip.src).all (·.reach == .incomplete) = true := by
                cases hc : q.nd.cache s.ip.src with
                | none => rfl
                | some en =>
                  have hne := hcr.2
                  rw [hc] at hne
                  simp only [Option.any_some, bne_iff_ne, ne_eq, not_not] at hne
                  simp [Option.all_some, hne]
              exact sim_step_expire_anycast si hs hexp.1 hexp.2 hspec hunres
          · refine sim_step_na si hs (fun hany => Or.inl ?_) hready
            by_contra hlt
            exact hexp ⟨hany, by omega⟩
        have hruns := sim_step_na_post.runs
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
        exact ⟨es ++ ext, q_fin,
            { own := own_append hown hown2,
              from_at := from_append hfrom hfrom2,
              runs := runs_append hruns hrun2, done := hdone }⟩
      · have hno_ready_all : ∀ s ∈ q.nd.owedNa,
            isUnspecified s.ip.src = false ∧ (q.nd.cache s.ip.src).any (·.reach != .incomplete) = false := by
          intro s hs
          have hnot : ¬ (isUnspecified s.ip.src = true ∨ (q.nd.cache s.ip.src).any (·.reach != .incomplete) = true) :=
            fun hc => hready_ex ⟨s, hs, Or.inr hc⟩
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
                  · exact hready_ex ⟨s, hs, Or.inr hready⟩
                  · have hdl_mem : d ∈ rls := List.mem_filterMap.mpr ⟨a, si.routers_dom a d hra, hra⟩
                    have h1 := hm_min _ (List.mem_append_left _ (List.mem_append_right _ hdl_mem)); omega
              by_cases hrl : m ∈ rls
              · -- Case 5d: a default router's lifetime ended
                obtain ⟨r, -, hr⟩ := List.mem_filterMap.mp hrl
                obtain ⟨sel, q', sim_step_routerExpires_post⟩ :=
                  sim_step_routerExpires si hle hnod_next hr hm_le
                have hstep := sim_step_routerExpires_post.step
                have hown := sim_step_routerExpires_post.own
                have hfrom := sim_step_routerExpires_post.from_time
                have si' := sim_step_routerExpires_post.sim_inv
                have hrank_le := sim_step_routerExpires_post.rank_le
                have hlt := sim_step_routerExpires_post.routers_lt
                obtain ⟨ext, q_fin, ih_post⟩ := ih q' next_t (by omega) si'
                have hown2 := ih_post.own
                have hfrom2 := ih_post.from_at
                have hrun2 := ih_post.runs
                have hdone := ih_post.done
                exact ⟨[.routerExpires next_t r sel] ++ ext, q_fin,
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

end LinkLayerProgress
