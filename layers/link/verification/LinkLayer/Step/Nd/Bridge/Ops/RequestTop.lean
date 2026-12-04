import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Ops.Request
import LinkLayer.Lemmas.Nd.Core.DropOldest
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Core.Sending6
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Progress.Encode

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

This file: `request_top_spec`, `confirm6_top_spec`, `timers_top_spec`, `prune_owed_top_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdBridge

/-- Bridge for `LinkLayerTop.TopDeps.request_spec`. -/
theorem request_top_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (rq : fictionet_interface_packets.AddressRequest) :
    ∃ s' es q',
      discovery.Link.request Mem s s.now rq = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [.request (readAddressRequest rq)] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [.answerDone] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) := by
  obtain ⟨s', own', reports, q', hreq, hstep, _, inv'⟩ := LinkLayerNdCore.request_spec inv rq
  have hs'_now : s'.now.val = s.now.val := by
    have hclk : q'.arp.clock = s.now.val := by
      rcases hstep with ⟨_, _, _, ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> rfl
    rw [← inv'.clock_eq, hclk]
  refine ⟨s', [.request s.now.val (readAddressRequest rq) own' reports], q', hreq,
    runs_single hstep, by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
    by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
    by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
    by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
    fun e he => by simp at he; subst he; exact Or.inr rfl, inv', ?_⟩
  intro hclean
  have hown_valid : ∀ o ∈ q.nd.own,
      _root_.Link.Nd.isUnspecified o.address = false ∧
      _root_.Link.Nd.isLoopback o.address = false ∧
      _root_.Link.Nd.isMulticast o.address = false := by
    intro o ho
    have hwf := LinkLayerNdWire.sender_wellFormed inv
    have hmem : (q.nd.sender c).assigned o.address ∨ (q.nd.sender c).dadInProgress o.address := by
      unfold _root_.Link.Calls.NdState.sender _root_.Link.Calls.NdState.assigned
      cases hst : o.status with
      | assigned _ => left; exact List.any_eq_true.mpr ⟨o, ho, by simp [hst]⟩
      | tentative d =>
        right
        dsimp only
        unfold _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test
        rw [Option.isSome_iff_exists]
        cases hf : q.nd.own.findSome? _ with
        | some d' => exact ⟨d', rfl⟩
        | none =>
          have hnone := List.findSome?_eq_none_iff.mp hf o ho
          simp [hst] at hnone
    exact hwf.2.2.2.1 o.address (hmem.elim Or.inl (fun h => Or.inr (Or.inr h)))
  obtain ⟨hnm', hnod'⟩ := step_request_preserves_not_overdue hstep hclean.1 hclean.2.1 hown_valid
  have := cleanAt_of_not_overdue inv' hnm' (by rw [hs'_now]; exact hnod')
  rwa [hs'_now] at this

/-- Bridge for `LinkLayerTop.TopDeps.confirm6_spec`. -/
theorem confirm6_top_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (cf : fictionet_interface_packets.Confirm) :
    ∃ s' es q',
      discovery.Link.confirm6 Mem s s.now cf = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [.confirm (readConfirm cf)] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [.answerDone] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) := by
  obtain ⟨s', es_tail, q', hcf, hrun, hsil, _, inv'⟩ := LinkLayerNdCore.confirm6_spec inv cf
  -- Split `Runs _ _ (.confirm ... :: es_tail) q'` into first step `q → q1` and silent tail `q1 → q'`
  have hsplit : ∀ {S E : Type} {Step : S → E → S → Prop} {q0 qf : S} {e0 : E} {tl : List E},
      Machines.Rfc.Runs (fun x => x = q0) Step (e0 :: tl) qf →
      ∃ q1, Step q0 e0 q1 ∧ Machines.Rfc.Runs (fun x => x = q1) Step tl qf := by
    intro S E Step q0 qf e0 tl hr
    generalize hl : e0 :: tl = xs at hr
    induction hr generalizing tl with
    | nil _ => cases hl
    | snoc hpre hst ih =>
      cases tl with
      | nil =>
        have hlen := congrArg List.length hl; simp at hlen
        subst hlen; simp only [List.nil_append, List.cons.injEq, and_true] at hl; subst hl
        generalize h0 : ([] : List E) = l0 at hpre
        cases hpre with
        | nil h => subst h; exact ⟨_, hst, .nil rfl⟩
        | snoc _ _ => simp at h0
      | cons e1 tl' =>
        have h1 := congrArg List.dropLast hl
        simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
          List.append_nil] at h1
        obtain ⟨q1, hst1, hrun1⟩ := ih h1
        have h2 := congrArg (fun l => l.getLast?) hl
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq,
          List.getLast_cons (List.cons_ne_nil e1 tl')] at h2
        have hrecons : (e1 :: tl').dropLast ++ [(e1 :: tl').getLast (List.cons_ne_nil _ _)] = e1 :: tl' :=
          List.dropLast_append_getLast (List.cons_ne_nil _ _)
        rw [h2] at hrecons
        exact ⟨q1, hst1, hrecons ▸ .snoc hrun1 hst⟩
  obtain ⟨q1, hst1, hrun_tail⟩ := hsplit hrun
  have hq1_clk : q1.arp.clock = s.now.val := by
    rcases hst1 with ⟨_, _, _, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩ <;> rfl
  have hs'_now : s'.now.val = s.now.val := by
    rw [← inv'.clock_eq, runs_clock_const hrun_tail (fun e he => (hsil e he).time_eq) hq1_clk]
  refine ⟨s', .confirm s.now.val (readConfirm cf) :: es_tail, q', hcf, hrun,
    by rw [List.flatMap_cons, flatMap_silent_below hsil]; rfl,
    by rw [List.flatMap_cons, flatMap_silent_above hsil]; rfl,
    by rw [List.flatMap_cons, flatMap_silent_up hsil]; rfl,
    by rw [List.flatMap_cons, flatMap_silent_down hsil]; rfl,
    fun e he => by
      rcases List.mem_cons.mp he with rfl | ht
      · exact Or.inr rfl
      · exact (hsil e ht).time_eq,
    inv', ?_⟩
  intro hclean
  obtain ⟨hnm1, hnod1, hmatch1⟩ := step_confirm_preserves_not_overdue hst1 hclean.1 hclean.2.1 (owedNsMatched_of_stateInv inv)
  obtain ⟨hnm', hnod'⟩ := runs_silent_preserves_not_overdue hrun_tail hsil hnm1 hnod1 hmatch1
  have := cleanAt_of_not_overdue inv' hnm' (by rw [hs'_now]; exact hnod')
  rwa [hs'_now] at this

/-! ## Section 5: `timers_top_spec` and `prune_owed_top_spec` -/

/-- Bridge for `LinkLayerTop.TopDeps.timers_spec` (all non-rank conjuncts). -/
theorem timers_top_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hdue_le : s.due.val ≤ s.now.val) :
    ∃ s' es q',
      discovery.Link.timers Mem s s.now = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) ∧
      s'.now = s.now ∧ s'.addresses_len = s.addresses_len ∧
      s'.neighbours = s.neighbours ∧ s'.unheld_since = s.unheld_since ∧
      s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val := by
  obtain ⟨s', es, q', htim, hruns, hsil, hnow', _,
    ⟨halen, hnb, hunh, hkm, had, _, hup_mono, _⟩, inv'⟩ := LinkLayerNdCore.timers_spec inv hdue_le
  refine ⟨s', es, q', htim, hruns, flatMap_silent_below hsil, flatMap_silent_above hsil,
    flatMap_silent_up hsil, flatMap_silent_down hsil, fun e he => (hsil e he).time_eq,
    inv', ?_, hnow', halen, hnb, hunh, hkm, had, hup_mono⟩
  intro hclean
  obtain ⟨hnm', hnod'⟩ := runs_silent_preserves_not_overdue hruns hsil hclean.1 hclean.2.1 (owedNsMatched_of_stateInv inv)
  exact hnow' ▸ cleanAt_of_not_overdue inv' hnm' (hnow'.symm ▸ hnod')

/-- Bridge for `LinkLayerTop.TopDeps.prune_owed_spec` (all non-rank conjuncts, including
all 3 post-prune invariants). -/
theorem prune_owed_top_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ s' es q',
      discovery.Link.prune_owed Mem s s.now = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) ∧
      s'.now = s.now ∧ s'.addresses_len = s.addresses_len ∧
      s'.neighbours = s.neighbours ∧ s'.unheld_since = s.unheld_since ∧
      s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      (∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
        (∀ t0 : U64, out.anycast_at = .At t0 → s'.now.val ≤ t0.val + 1000) ∧
        (out.target_link = .Known → _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
          ∃ en, q'.nd.cache (ip6Of out.destination) = some en ∧
            en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out.to)) ∧
        (s'.due = core.num.U64.MAX → s'.owed_up_len = 0#usize → out.target_link = .Resolve →
          ∃ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination)) := by
  obtain ⟨s', es, q', hpr, hruns, hsil, hnow', hnoexp, hknown, hmax_res,
    ⟨halen, hnb, hunh, hkm, had, hup_mono, _, _, _⟩, inv'⟩ := LinkLayerNdCore.prune_owed_spec inv
  refine ⟨s', es, q', hpr, hruns, flatMap_silent_below hsil, flatMap_silent_above hsil,
    flatMap_silent_up hsil, flatMap_silent_down hsil, fun e he => (hsil e he).time_eq,
    inv', ?_, hnow', halen, hnb, hunh, hkm, had, hup_mono, ?_⟩
  · intro hclean
    obtain ⟨hnm', hnod'⟩ := runs_silent_preserves_not_overdue hruns hsil hclean.1 hclean.2.1 (owedNsMatched_of_stateInv inv)
    exact hnow' ▸ cleanAt_of_not_overdue inv' hnm' (hnow'.symm ▸ hnod')
  · intro out hout
    refine ⟨fun t0 ht0 => by
        have := hnoexp out (list_mem_owedNds_iff.mpr hout) t0 ht0; omega,
      fun hk hnm => hknown out hout hk hnm,
      fun hmax hup0 hres => hmax_res hmax hup0 out hout hres⟩

end LinkLayerNdBridge
