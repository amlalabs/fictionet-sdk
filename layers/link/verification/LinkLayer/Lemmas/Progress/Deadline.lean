import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory

/-! # Progress, recoverability, `wake`, quiescence, and `linkRank` for `Link<Arrays>`

Provides the progress and deadline infrastructure for proving `MeetsRfc` on
`ArrayLink` against `Link.Calls.rfc`:

1. **Deadline monotonicity & state-level impossibility**:
   `step_missedDeadline_mono`, `runs_missedDeadline_mono`,
   `missedDeadline_not_finishable`, `overdue_mono`,
   `untimed_own_preserves_overdue`, `overdue_not_done`,
   `timed_step_sets_missed`, `overdue_not_finishable`,
   `dropped_not_finishable`.
2. **Constructive ND Ethernet encoding builders**:
   `encodes_in_eth_of_encodes`, `build_dadNs_encodes`, `build_ns_encodes`,
   `build_na_encodes` (building `Link.Nd.EncodesInEthernet` directly from
   `Link.Nd.build` and `Link.Model.frame`).
3. **Constructive `Recoverable` (`not_overdue_recoverable`)**:
   Min-deadline finite-state simulation showing that any `StateInv` state with
   `missedDeadline = false`, `¬ Overdue c t`, `dropped = []`, and non-loopback /
   non-multicast-source obligations can be finished by `Own` events `From t`.
4. **`ready_owed_offset`, `wake`, and quiescence**:
   `ready_owed_offset_spec`, `wake_eval`, `wake_not_overdue`,
   `quiescent_owed_empty_of_pruned`, `quiescent_finished_state`.
5. **Combined progress rank `linkRank`**:
   `pureNextDue`, `pureExactArpDue`, `cacheSlotWeight`, `unresolvedNoCacheCount`,
   `linkRank`, and monotonicity / strict-decrease lemmas across `advance`,
   `timers`, `prune_owed`, and `request_header`.

This file: `setEntry_missedDeadline`, `act_missedDeadline`, `step_missedDeadline_mono`, `runs_missedDeadline_mono`, `missedDeadline_not_finishable`, `overdue_mono`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerProgress

/-! ## Section 1: `missedDeadline` & `Overdue` monotonicity and state-level impossibility -/

theorem setEntry_missedDeadline (n : _root_.Link.Calls.NdState) (t : Nat) (a : Ip6)
    (e : Option Entry) (conf : Bool) :
    (n.setEntry t a e conf).missedDeadline = n.missedDeadline := rfl

theorem act_missedDeadline (n : _root_.Link.Calls.NdState) (a : Ip6) (acts : List Action) :
    (n.act a acts).missedDeadline = n.missedDeadline := rfl

theorem step_missedDeadline_mono {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (hm : q.nd.missedDeadline = true) :
    q'.nd.missedDeadline = true := by
  cases e with
  | station se =>
    obtain ⟨arp', m, -, hmiss, rfl, -⟩ := hstep
    cases se with
    | arp _ _ t _ _ | request t _ _ _ _ | flush t _ _ =>
      exact hmiss.mpr (Or.inl hm)
    | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ | reply _ _ | send _ _ | taken | holdBack | forget _ _ =>
      simpa [hmiss] using hm
  | ipv6DisabledDrop _ _ =>
    obtain ⟨-, -, -, -, rfl⟩ := hstep
    exact hm
  | tick t =>
    obtain ⟨-, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inl hm)
  | arpResolutionFailed _ =>
    obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := hstep
    exact hm
  | nd _ _ t _ _ out _ =>
    obtain ⟨-, -, -, -, -, m, hmiss, hrest⟩ := hstep
    have hm' : m = true := hmiss.mpr (Or.inl hm)
    cases out with
    | discard =>
      obtain ⟨-, rfl⟩ := hrest
      exact hm'
    | accept body os =>
      obtain ⟨n', -, -, rfl⟩ := hrest
      simp [hm']
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ =>
    obtain ⟨-, -, -, pre, post, m, -, hmiss, -, -, -, -, -, rfl⟩ := hstep
    exact hmiss.mpr (Or.inl hm)
  | dropUnresolvedNa t _ =>
    obtain ⟨-, -, pre, post, m, -, hmiss, -, -, -, rfl⟩ := hstep
    exact hmiss.mpr (Or.inl hm)
  | expireUnresolvedAnycastNa t _ =>
    obtain ⟨-, -, pre, post, m, -, hmiss, -, -, -, -, rfl⟩ := hstep
    exact hmiss.mpr (Or.inl hm)
  | ns t _ _ _ _ _ _ _ =>
    obtain ⟨-, -, -, -, -, -, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inl hm)
  | nsUnsendable t _ _ =>
    obtain ⟨-, -, -, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inl hm)
  | dadNs t _ _ _ _ _ _ =>
    obtain ⟨-, -, -, d, -, -, -, -, -, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inl hm)
  | dadEnd t _ =>
    obtain ⟨-, d, -, -, n', m, -, hmiss, rfl⟩ := hstep
    have hm' : m = true := hmiss.mpr (Or.inl hm)
    simp [hm']
  | rs t _ _ _ _ _ =>
    obtain ⟨-, -, -, -, -, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inl hm)
  | nud t _ ev =>
    obtain ⟨-, -, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inl hm)
  | resolve t _ =>
    obtain ⟨-, -, -, -, -, -, -, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inl hm)
  | send6 t f hop r w =>
    obtain ⟨-, -, -, -, -, -, -, -, m, hmiss, hrest⟩ := hstep
    have hm' : m = true := hmiss.mpr (Or.inl hm)
    by_cases hmc : isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest
      subst hrest
      split <;> simp [hm']
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨en, m', -, -, -, -, rfl⟩ := hrest
      rw [act_missedDeadline, setEntry_missedDeadline]
      split <;> simp [hm']
  | collect t _ =>
    obtain ⟨-, en, m, -, -, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inl hm)
  | collectDest _ =>
    subst hstep
    exact hm
  | collectRouter t _ =>
    obtain ⟨-, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inl hm)
  | routerExpires t _ =>
    obtain ⟨-, d, -, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inl hm)
  | age t _ _ =>
    obtain ⟨-, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inl hm)
  | address4 rq =>
    cases rq with
    | install _ =>
      subst hstep
      split <;> exact hm
    | withdraw _ =>
      subst hstep
      exact hm
  | request t _ _ _ =>
    obtain ⟨-, m, hmiss, hdisj⟩ := hstep
    rcases hdisj with ⟨-, -, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact hmiss.mpr (Or.inl hm)
    · exact hmiss.mpr (Or.inl hm)
  | confirm t _ =>
    obtain ⟨-, m, hmiss, hrest⟩ := hstep
    rcases hrest with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · exact hmiss.mpr (Or.inl hm)
    · exact hmiss.mpr (Or.inl hm)
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ =>
    obtain ⟨-, rfl⟩ := hstep
    exact hm
  | deviceRefusedSend _ _ _ =>
    subst hstep
    exact hm
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q dropped q' at hstep
    cases dropped with
    | dadNs t a =>
      obtain ⟨-, -, -, d, -, -, -, m, hmiss, rfl⟩ := hstep
      exact hmiss.mpr (Or.inl hm)
    | keep => subst hstep; exact hm
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _
    | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at hstep
      exact step_missedDeadline_mono hstep hm
  | up _ =>
    obtain ⟨pre, post, -, rfl⟩ := hstep
    exact hm
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨-, rfl, -⟩ := hstep
    exact hm
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

theorem runs_missedDeadline_mono {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hruns : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hm : q.nd.missedDeadline = true) :
    q'.nd.missedDeadline = true := by
  induction hruns with
  | nil h => subst h; exact hm
  | snoc _ hstep ih => exact step_missedDeadline_mono hstep ih

theorem missedDeadline_not_finishable {c : _root_.Link.Calls.Config}
    {q : _root_.Link.Calls.State} (hm : q.nd.missedDeadline = true) :
    ∀ ext q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ext q' →
      ¬ _root_.Link.Calls.Done c q' := by
  intro ext q' hruns hdone
  have hm' := runs_missedDeadline_mono hruns hm
  have hf := hdone.2.2.1
  rw [hm'] at hf
  cases hf

theorem overdue_mono {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t₁ t₂ : Nat} (hod : n.Overdue c t₁) (hle : t₁ ≤ t₂) :
    n.Overdue c t₂ := by
  refine ⟨hod.1, ?_⟩
  rcases hod.2 with ⟨a, d, htest, hcase⟩ | ⟨a, en, hcache, hcase⟩ | ⟨a, act, hmem, hlt⟩ |
    ⟨s, hs, hany, hready, hlt⟩ | ⟨a, d, hr, hlt⟩
  · left
    refine ⟨a, d, htest, ?_⟩
    rcases hcase with ⟨hlt1, hlt2⟩ | ⟨heq, hlt2⟩
    · exact Or.inl ⟨hlt1, Nat.lt_of_lt_of_le hlt2 hle⟩
    · exact Or.inr ⟨heq, Nat.lt_of_lt_of_le hlt2 hle⟩
  · right; left
    refine ⟨a, en, hcache, ?_⟩
    rcases hcase with ⟨hr, hlt⟩ | ⟨hr, h1, h2, hlt⟩
    · exact Or.inl ⟨hr, Nat.lt_of_lt_of_le hlt hle⟩
    · exact Or.inr ⟨hr, h1, h2, Nat.lt_of_lt_of_le hlt hle⟩
  · right; right; left
    exact ⟨a, act, hmem, Nat.lt_of_lt_of_le hlt hle⟩
  · right; right; right; left
    exact ⟨s, hs, hany, hready, Nat.lt_of_lt_of_le hlt hle⟩
  · right; right; right; right
    exact ⟨a, d, hr, Nat.lt_of_lt_of_le hlt hle⟩

theorem untimed_own_preserves_overdue {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev} {t : Nat}
    (hstep : _root_.Link.Calls.Step c q e q')
    (hown : (_root_.Link.Calls.rfc c).Own e)
    (huntimed : (_root_.Link.Calls.rfc c).time e = none)
    (hod : q.nd.Overdue c t) :
    q'.nd.Overdue c t := by
  cases e with
  | station se =>
    cases se with
    | reply _ _ | holdBack | forget _ _ =>
      obtain ⟨arp', m, -, rfl, rfl, -⟩ := hstep
      exact hod
    | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ =>
      have := hown.1; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at this
    | send _ _ | taken =>
      have := hown.2; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at this
    | arp _ _ _ _ _ | request _ _ _ _ _ | flush _ _ _ =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at huntimed
  | arpResolutionFailed _ =>
    obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := hstep
    exact hod
  | collectDest d =>
    subst hstep
    exact hod
  | up u =>
    obtain ⟨pre, post, -, rfl⟩ := hstep
    exact hod
  | ipv6DisabledDrop _ _ | deviceRefusedOwn _ _ | bareIpIn _ _ =>
    have := hown.1; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at this
  | address4 _ | queryReport _ _ | queryParameters _ | sendRefused _ _ _ | deviceRefusedSend _ _ _ | bareIpOut _ =>
    have := hown.2; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at this
  | tick _ | nd _ _ _ _ _ _ _ | na _ _ _ _ _ _ _ _ | dropUnresolvedNa _ _
  | expireUnresolvedAnycastNa _ _ | ns _ _ _ _ _ _ _ _ | nsUnsendable _ _ _
  | dadNs _ _ _ _ _ _ _ | dadEnd _ _ | rs _ _ _ _ _ _ | nud _ _ _ | resolve _ _
  | send6 _ _ _ _ _ | collect _ _ | collectRouter _ _ | routerExpires _ _
  | age _ _ _ | request _ _ _ _ | confirm _ _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at huntimed

theorem overdue_not_done {c : _root_.Link.Calls.Config}
    {q : _root_.Link.Calls.State} {t : Nat}
    (hod : q.nd.Overdue c t) :
    ¬ _root_.Link.Calls.Done c q := by
  intro hdone
  obtain ⟨-, -, -, h6⟩ := hdone
  obtain ⟨hona, hons, htent, hcache, hrout, -⟩ := h6 hod.1
  rcases hod.2 with ⟨a, d, htest, -⟩ | ⟨a, en, hc, hcase⟩ | ⟨a, act, hmem, -⟩ | ⟨s, hs, -⟩ |
    ⟨a, d, hr, -⟩
  · unfold _root_.Link.Calls.NdState.test at htest
    rw [List.findSome?_eq_some_iff] at htest
    obtain ⟨l₁, o, l₂, hown_eq, hres, -⟩ := htest
    have ho : o ∈ q.nd.own := by rw [hown_eq]; simp
    split at hres
    · cases hs : o.status with
      | tentative d' => exact htent o ho d' hs
      | assigned _ => simp [hs] at hres
    · cases hres
  · rcases hcache a en hc with hr | hs
    · rcases hcase with ⟨hd, -⟩ | ⟨hi | hp, -⟩ <;> rw [hr] at * <;> cases ‹_›
    · rcases hcase with ⟨hd, -⟩ | ⟨hi | hp, -⟩ <;> rw [hs] at * <;> cases ‹_›
  · rw [hons] at hmem; cases hmem
  · rw [hona] at hs; cases hs
  · rw [hrout a] at hr; cases hr

theorem timed_step_sets_missed {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev} {t' : Nat}
    (hstep : _root_.Link.Calls.Step c q e q')
    (htime : (_root_.Link.Calls.rfc c).time e = some t')
    (hod : q.nd.Overdue c t') :
    q'.nd.missedDeadline = true := by
  cases e with
  | station se =>
    obtain ⟨arp', m, -, hmiss, rfl, -⟩ := hstep
    cases se with
    | arp _ _ t _ _ | request t _ _ _ _ | flush t _ _ =>
      have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
      subst ht
      exact hmiss.mpr (Or.inr hod)
    | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ | reply _ _ | send _ _ | taken | holdBack | forget _ _ =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at htime
  | tick t =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inr hod)
  | arpResolutionFailed _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at htime
  | nd _ _ t _ _ out _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, -, -, -, -, m, hmiss, hrest⟩ := hstep
    have hm' : m = true := hmiss.mpr (Or.inr hod)
    cases out with
    | discard =>
      obtain ⟨-, rfl⟩ := hrest
      exact hm'
    | accept body os =>
      obtain ⟨n', -, -, rfl⟩ := hrest
      simp [hm']
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, -, -, pre, post, m, -, hmiss, -, -, -, -, -, rfl⟩ := hstep
    exact hmiss.mpr (Or.inr hod)
  | dropUnresolvedNa t _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, -, pre, post, m, -, hmiss, -, -, -, rfl⟩ := hstep
    exact hmiss.mpr (Or.inr hod)
  | expireUnresolvedAnycastNa t _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, -, pre, post, m, -, hmiss, -, -, -, -, rfl⟩ := hstep
    exact hmiss.mpr (Or.inr hod)
  | ns t _ _ _ _ _ _ _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, -, -, -, -, -, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inr hod)
  | nsUnsendable t _ _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, -, -, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inr hod)
  | dadNs t _ _ _ _ _ _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, -, -, d, -, -, -, -, -, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inr hod)
  | dadEnd t _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, d, -, -, n', m, -, hmiss, rfl⟩ := hstep
    have hm' : m = true := hmiss.mpr (Or.inr hod)
    simp [hm']
  | rs t _ _ _ _ _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, -, -, -, -, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inr hod)
  | nud t _ ev =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, -, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inr hod)
  | resolve t _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, -, -, -, -, -, -, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inr hod)
  | send6 t f hop r w =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, -, -, -, -, -, -, -, m, hmiss, hrest⟩ := hstep
    have hm' : m = true := hmiss.mpr (Or.inr hod)
    by_cases hmc : isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest
      subst hrest
      split <;> simp [hm']
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨en, m', -, -, -, -, rfl⟩ := hrest
      rw [act_missedDeadline, setEntry_missedDeadline]
      split <;> simp [hm']
  | collect t _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, en, m, -, -, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inr hod)
  | collectRouter t _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inr hod)
  | routerExpires t _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, d, -, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inr hod)
  | age t _ _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, -, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inr hod)
  | request t _ _ _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, m, hmiss, hdisj⟩ := hstep
    rcases hdisj with ⟨-, -, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact hmiss.mpr (Or.inr hod)
    · exact hmiss.mpr (Or.inr hod)
  | confirm t _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, m, hmiss, hrest⟩ := hstep
    rcases hrest with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · exact hmiss.mpr (Or.inr hod)
    · exact hmiss.mpr (Or.inr hod)
  | ipv6DisabledDrop _ _ | collectDest _ | address4 _ | queryReport _ _
  | queryParameters _ | sendRefused _ _ _ | deviceRefusedSend _ _ _
  | up _ | bareIpIn _ _ | bareIpOut _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at htime
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q dropped q' at hstep
    have htm : dropped.time = some t' := by
      simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    cases dropped with
    | dadNs t a =>
      have ht : t = t' := by simpa [_root_.Link.Calls.OwnRefused.time] using htm
      subst ht
      obtain ⟨-, -, -, d, -, -, -, m, hmiss, rfl⟩ := hstep
      exact hmiss.mpr (Or.inr hod)
    | keep => cases htm
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _
    | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at hstep
      rw [_root_.Link.Calls.ownRefused_time_eq c _ (fun _ _ h => by cases h)] at htm
      exact timed_step_sets_missed hstep htm hod
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

theorem runs_nil_eq {Q E : Type} {step : Q → E → Q → Prop} {q q' : Q}
    (h : Machines.Rfc.Runs (fun x => x = q) step [] q') : q' = q := by
  generalize hl : ([] : List E) = l at h
  cases h with
  | nil h0 => exact h0
  | snoc _ _ =>
    have := congrArg List.length hl
    simp at this

theorem runs_cons_split {Q E : Type} {step : Q → E → Q → Prop} {q q' : Q} {e : E} {es : List E}
    (h : Machines.Rfc.Runs (fun x => x = q) step (e :: es) q') :
    ∃ q₁, step q e q₁ ∧ Machines.Rfc.Runs (fun x => x = q₁) step es q' := by
  induction es using List.reverseRecOn generalizing q' with
  | nil =>
    generalize hl : [e] = l at h
    cases h with
    | nil _ => cases hl
    | snoc r s =>
      rename_i log q₀ e'
      have hlen := congrArg List.length hl
      simp at hlen
      subst hlen
      simp at hl
      subst hl
      have hq₀ : q₀ = q := runs_nil_eq r
      subst hq₀
      exact ⟨q', s, .nil rfl⟩
  | append_singleton xs x ih =>
    generalize hl : (e :: (xs ++ [x])) = l at h
    cases h with
    | nil _ => cases hl
    | snoc r s =>
      rename_i log q₀ e'
      have heq : (e :: xs) ++ [x] = log ++ [e'] := by simpa using hl
      have hlog := List.append_inj_left' heq rfl
      subst hlog
      have hx : x = e' := by
        have := List.append_inj_right' heq rfl
        simpa using this
      subst hx
      obtain ⟨q₁, hs1, hr1⟩ := ih r
      exact ⟨q₁, hs1, .snoc hr1 s⟩

theorem overdue_not_finishable {c : _root_.Link.Calls.Config}
    {q : _root_.Link.Calls.State} {t : Nat} (hod : q.nd.Overdue c t) :
    ∀ ext q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ext q' →
      (∀ e ∈ ext, (_root_.Link.Calls.rfc c).Own e) →
      (_root_.Link.Calls.rfc c).From t ext →
      ¬ _root_.Link.Calls.Done c q' := by
  intro ext
  induction ext generalizing q with
  | nil =>
    intro q' hruns _ _
    have hq : q' = q := runs_nil_eq hruns
    subst hq
    exact overdue_not_done hod
  | cons e rest ih =>
    intro q' hruns hown hfrom hdone
    obtain ⟨q₁, hstep, hruns₁⟩ := runs_cons_split hruns
    have hown_e := hown e (by simp)
    cases htime : (_root_.Link.Calls.rfc c).time e with
    | none =>
      have hod₁ := untimed_own_preserves_overdue hstep hown_e htime hod
      exact ih hod₁ q' hruns₁ (fun x hx => hown x (by simp [hx]))
        (fun x hx t' ht' => hfrom x (by simp [hx]) t' ht') hdone
    | some t' =>
      have hle : t ≤ t' := hfrom e (by simp) t' htime
      have hod' := overdue_mono hod hle
      have hm₁ := timed_step_sets_missed hstep htime hod'
      exact missedDeadline_not_finishable hm₁ rest q' hruns₁ hdone

theorem dropped_not_finishable {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {dropped live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm (dropped ++ live))
    (hdrop : ∀ x ∈ dropped, q.nd.missedDeadline = true ∨
      ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
        (isUnspecified x.ip.src = true ∨
          (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
        x.received + 1000 < s.now.val))
    {x : _root_.Link.Calls.Solicited} (hx : x ∈ dropped)
    {t : Nat} (ht : s.now.val ≤ t) :
    ∀ ext q', Machines.Rfc.Runs (fun y => y = q) (_root_.Link.Calls.Step c) ext q' →
      (∀ e ∈ ext, (_root_.Link.Calls.rfc c).Own e) →
      (_root_.Link.Calls.rfc c).From t ext →
      ¬ _root_.Link.Calls.Done c q' := by
  rcases hdrop x hx with hm | ⟨hany, hready, hlt⟩
  · intro ext q' hruns _ _
    exact missedDeadline_not_finishable hm ext q' hruns
  · have hod : q.nd.Overdue c t := by
      refine ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, hany, hready, ?_⟩)))⟩
      · exact hperm.mem_iff.mpr (List.mem_append_left live hx)
      · have hmax : maxAnycastDelayTime = 1000 := rfl
        omega
    exact overdue_not_finishable hod

/-! ### Log determinism (`StateAgree`, `runs_agree`) and full `not_recoverable` theorems -/

/-- Two `Link.Calls.State` values agree on everything observable in `Overdue`,
`missedDeadline`, `Done`, and `Step` transitions (everything except the randomly
sampled `vars.reachableTime` and list ordering of `owedNa`/`owedNs`/`owedUp`). -/
structure StateAgree (q₁ q₂ : _root_.Link.Calls.State) : Prop where
  arp_eq : q₁.arp = q₂.arp
  addrs4_eq : q₁.addrs4 = q₂.addrs4
  dups_eq : q₁.dups = q₂.dups
  cache_eq : q₁.nd.cache = q₂.nd.cache
  since_eq : q₁.nd.since = q₂.nd.since
  sent_eq : q₁.nd.sent = q₂.nd.sent
  own_eq : q₁.nd.own = q₂.nd.own
  started_eq : q₁.nd.started = q₂.nd.started
  dadTimes_eq : q₁.nd.dadTimes = q₂.nd.dadTimes
  routers_eq : q₁.nd.routers = q₂.nd.routers
  dest_eq : q₁.nd.dest = q₂.nd.dest
  linkMtu_eq : q₁.nd.vars.linkMtu = q₂.nd.vars.linkMtu
  curHopLimit_eq : q₁.nd.vars.curHopLimit = q₂.nd.vars.curHopLimit
  baseReachable_eq : q₁.nd.vars.baseReachableTime = q₂.nd.vars.baseReachableTime
  retransTimer_eq : q₁.nd.vars.retransTimer = q₂.nd.vars.retransTimer
  owedNa_perm : q₁.nd.owedNa.Perm q₂.nd.owedNa
  owedNs_perm : q₁.nd.owedNs.Perm q₂.nd.owedNs
  nsTimes_eq : q₁.nd.nsTimes = q₂.nd.nsTimes
  rs_eq : q₁.nd.rs = q₂.nd.rs
  ras_eq : q₁.nd.ras = q₂.nd.ras
  enabled_eq : q₁.nd.enabled = q₂.nd.enabled
  owedUp_perm : q₁.nd.owedUp.Perm q₂.nd.owedUp
  ipv6Disabled_eq : q₁.nd.ipv6Disabled = q₂.nd.ipv6Disabled
  retransChangedAt_eq : q₁.nd.retransChangedAt = q₂.nd.retransChangedAt
  dadFinished_eq : q₁.nd.dadFinished = q₂.nd.dadFinished
  missedDeadline_eq : q₁.nd.missedDeadline = q₂.nd.missedDeadline
  dadRefused_eq : q₁.nd.dadRefused = q₂.nd.dadRefused

theorem StateAgree.refl (q : _root_.Link.Calls.State) : StateAgree q q :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .refl _, .refl _, rfl, rfl, rfl, rfl, .refl _, rfl, rfl, rfl, rfl, rfl⟩

theorem StateAgree.test_eq {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) :
    q₁.nd.test = q₂.nd.test := by
  funext a; simp [_root_.Link.Calls.NdState.test, h.own_eq]

theorem StateAgree.tentative_eq {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) :
    q₁.nd.tentative = q₂.nd.tentative := by
  funext a; simp [_root_.Link.Calls.NdState.tentative, h.test_eq]

theorem StateAgree.assigned_eq {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) :
    q₁.nd.assigned = q₂.nd.assigned := by
  funext a; simp [_root_.Link.Calls.NdState.assigned, h.own_eq]

theorem StateAgree.overdue_iff {c : _root_.Link.Calls.Config}
    {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) (t : Nat) :
    q₁.nd.Overdue c t ↔ q₂.nd.Overdue c t := by
  unfold _root_.Link.Calls.NdState.Overdue
  rw [h.ipv6Disabled_eq, h.test_eq, h.dadTimes_eq, h.started_eq, h.retransTimer_eq,
    h.retransChangedAt_eq, h.cache_eq, h.since_eq, h.nsTimes_eq, h.own_eq, h.routers_eq,
    show q₁.nd.dadRetryAt = q₂.nd.dadRetryAt by
      funext a; simp [_root_.Link.Calls.NdState.dadRetryAt, h.dadRefused_eq, h.retransTimer_eq]]
  simp only [h.owedNs_perm.mem_iff, h.owedNa_perm.mem_iff]

theorem StateAgree.missedAt_eq {c : _root_.Link.Calls.Config}
    {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) (t : Nat) {m₁ m₂ : Bool}
    (h1 : _root_.Link.Calls.missedAt c q₁.nd t m₁)
    (h2 : _root_.Link.Calls.missedAt c q₂.nd t m₂) : m₁ = m₂ := by
  unfold _root_.Link.Calls.missedAt at h1 h2
  apply Bool.eq_iff_iff.mpr
  rw [h1, h2, h.missedDeadline_eq, h.overdue_iff t]

theorem station_step_det {sc : _root_.Link.Station.Config} {arp arp₁ arp₂ : _root_.Link.Station.State}
    {se : _root_.Link.Station.Ev}
    (h1 : _root_.Link.Station.Step sc arp se arp₁)
    (h2 : _root_.Link.Station.Step sc arp se arp₂) : arp₁ = arp₂ := by
  cases se with
  | bad _ _ => rw [h1.2, h2.2]
  | ip _ _ _ => rw [h1.2.2.2, h2.2.2.2]
  | arp _ _ _ _ _ => rw [h1.2.2.2.2.2.2, h2.2.2.2.2.2.2]
  | arpBad _ _ _ => rw [h1.2.2.2, h2.2.2.2]
  | arpIgnored _ _ => rw [h1.2.2.2, h2.2.2.2]
  | reply _ _ =>
    obtain ⟨o₁, r₁, heq1, -, rfl⟩ := h1
    obtain ⟨o₂, r₂, heq2, -, rfl⟩ := h2
    rw [heq1] at heq2; cases heq2; rfl
  | request _ _ _ _ _ => rw [h1.2.2.2.2.2, h2.2.2.2.2.2]
  | send _ _ => rw [h1.2, h2.2]
  | flush _ _ _ => rw [h1.2.2.2, h2.2.2.2]
  | taken => rw [h1, h2]
  | holdBack => rw [h1.2, h2.2]
  | forget _ _ => rw [h1.2.2, h2.2.2]

theorem perm_remove_middle {α : Type} {l₁ l₂ pre₁ post₁ pre₂ post₂ : List α} {x : α}
    (hperm : l₁.Perm l₂) (h1 : l₁ = pre₁ ++ x :: post₁) (h2 : l₂ = pre₂ ++ x :: post₂) :
    (pre₁ ++ post₁).Perm (pre₂ ++ post₂) := by
  subst h1; subst h2
  exact ((List.perm_middle.symm.trans hperm).trans List.perm_middle).cons_inv

theorem StateAgree.setEntry_agree {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    (t : Nat) (a : Ip6) (e : Option Entry) (conf : Bool) :
    StateAgree { q₁ with nd := q₁.nd.setEntry t a e conf }
               { q₂ with nd := q₂.nd.setEntry t a e conf } := by
  have hm : decide ((q₁.nd.cache a).map (·.reach) ≠ e.map (·.reach)) =
            decide ((q₂.nd.cache a).map (·.reach) ≠ e.map (·.reach)) := by rw [h.cache_eq]
  refine
    { arp_eq := h.arp_eq, addrs4_eq := h.addrs4_eq, dups_eq := h.dups_eq
      cache_eq := by funext x; simp [_root_.Link.Calls.NdState.setEntry, h.cache_eq]
      since_eq := by funext x; simp [_root_.Link.Calls.NdState.setEntry, hm, h.since_eq]
      sent_eq := by funext x; simp [_root_.Link.Calls.NdState.setEntry, hm, h.sent_eq]
      own_eq := h.own_eq, started_eq := h.started_eq, dadTimes_eq := h.dadTimes_eq, dadRefused_eq := h.dadRefused_eq
      routers_eq := h.routers_eq, dest_eq := h.dest_eq
      linkMtu_eq := h.linkMtu_eq, curHopLimit_eq := h.curHopLimit_eq
      baseReachable_eq := h.baseReachable_eq, retransTimer_eq := h.retransTimer_eq
      owedNa_perm := h.owedNa_perm
      owedNs_perm := by
        simp only [_root_.Link.Calls.NdState.setEntry]
        exact h.owedNs_perm.filter _
      nsTimes_eq := h.nsTimes_eq, rs_eq := h.rs_eq, ras_eq := h.ras_eq
      enabled_eq := h.enabled_eq, owedUp_perm := h.owedUp_perm
      ipv6Disabled_eq := h.ipv6Disabled_eq, retransChangedAt_eq := h.retransChangedAt_eq
      dadFinished_eq := h.dadFinished_eq
      missedDeadline_eq := h.missedDeadline_eq }

/-- A retained failure row is outside the agreement, so an observed entry
agrees exactly as `setEntry` does. -/
theorem StateAgree.setObservedEntry_agree {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    (t : Nat) (a : Ip6) (e : Option Entry) (conf : Bool) :
    StateAgree { q₁ with nd := q₁.nd.setObservedEntry t a e conf }
               { q₂ with nd := q₂.nd.setObservedEntry t a e conf } :=
  { h.setEntry_agree t a e conf with }

theorem StateAgree.act_agree {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    (a : Ip6) (acts : List Action) (cap : Option Nat := none) :
    StateAgree { q₁ with nd := q₁.nd.act a acts cap }
               { q₂ with nd := q₂.nd.act a acts cap } :=
  { arp_eq := h.arp_eq, addrs4_eq := h.addrs4_eq, dups_eq := h.dups_eq
    cache_eq := h.cache_eq, since_eq := h.since_eq, sent_eq := h.sent_eq
    own_eq := h.own_eq, started_eq := h.started_eq, dadTimes_eq := h.dadTimes_eq, dadRefused_eq := h.dadRefused_eq
    routers_eq := by
      simp only [_root_.Link.Calls.NdState.act]; split
      · funext x; simp [h.routers_eq]
      · exact h.routers_eq
    dest_eq := by
      simp only [_root_.Link.Calls.NdState.act]; split
      · rw [h.dest_eq]
      · exact h.dest_eq
    linkMtu_eq := h.linkMtu_eq, curHopLimit_eq := h.curHopLimit_eq
    baseReachable_eq := h.baseReachable_eq, retransTimer_eq := h.retransTimer_eq
    owedNa_perm := by
      simp only [_root_.Link.Calls.NdState.act]; split
      · exact h.owedNa_perm.filter _
      · exact h.owedNa_perm
    owedNs_perm := by
      simp only [_root_.Link.Calls.NdState.act]
      exact h.owedNs_perm.append_right _
    nsTimes_eq := h.nsTimes_eq, rs_eq := h.rs_eq, ras_eq := h.ras_eq
    enabled_eq := h.enabled_eq
    owedUp_perm := by
      simp only [_root_.Link.Calls.NdState.act]
      exact _root_.Link.Calls.pushOwedUp_perm h.owedUp_perm
    ipv6Disabled_eq := h.ipv6Disabled_eq, retransChangedAt_eq := h.retransChangedAt_eq
    dadFinished_eq := h.dadFinished_eq
    missedDeadline_eq := h.missedDeadline_eq }

/-- A neighbor timer's result agrees whichever of two agreeing states it is
applied to: the terminal-completion guard reads the cache entry and the
length of `owedUp`, which agree, and the failure cooldown it may record is
outside the agreement. -/
theorem StateAgree.applyNud_agree {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    (cap : Option Nat) (t : Nat) (a : Ip6) (ev : Event) :
    StateAgree { q₁ with nd := q₁.nd.applyNud cap t a ev }
               { q₂ with nd := q₂.nd.applyNud cap t a ev } := by
  have hlen : q₁.nd.owedUp.length = q₂.nd.owedUp.length := h.owedUp_perm.length_eq
  have hact := (h.setEntry_agree t a (nudStep (q₂.nd.cache a) ev).1 false).act_agree a
    (nudStep (q₂.nd.cache a) ev).2 cap
  unfold _root_.Link.Calls.NdState.applyNud
  dsimp only
  rw [h.cache_eq, hlen]
  split
  · exact { h with }
  · cases ev with
    | retransTimeout _ =>
      dsimp only
      split
      · exact { hact with since_eq := by funext x; dsimp only; rw [hact.since_eq] }
      · exact { hact with since_eq := by funext x; dsimp only; rw [hact.since_eq] }
    | send _ | upperConfirm | reachableTimeout | delayTimeout | linkFailure =>
      dsimp only
      split
      · exact { hact with }
      · exact { hact with }

theorem ends_agree {c : _root_.Link.Calls.Config}
    {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    {a : Ip6} {v : DadVerdict} {n₁' n₂' : _root_.Link.Calls.NdState}
    (he1 : q₁.nd.Ends c a v n₁') (he2 : q₂.nd.Ends c a v n₂')
    (hdis_eq : n₁'.ipv6Disabled = n₂'.ipv6Disabled)
    (hbefore_false : v = .duplicate → q₁.nd.ipv6Disabled = false) :
    StateAgree { q₁ with nd := n₁' } { q₂ with nd := n₂' } := by
  obtain ⟨own₁', rep₁, ⟨d₁, -, hrep₁, hown₁⟩, hn₁'⟩ := he1
  obtain ⟨own₂', rep₂, ⟨d₂, -, hrep₂, hown₂⟩, hn₂'⟩ := he2
  have hrep_eq : rep₁ = rep₂ := by
    cases v with
    | pending => simp [DadVerdict.report] at hrep₁ hrep₂; rw [hrep₁, hrep₂]
    | unique => simp [DadVerdict.report] at hrep₁ hrep₂; rw [hrep₁, hrep₂]
    | duplicate =>
      have hbf1 := hbefore_false rfl
      have hbf2 : q₂.nd.ipv6Disabled = false := by rw [← h.ipv6Disabled_eq, hbf1]
      simp only [DadVerdict.report, Option.toList_some] at hrep₁ hrep₂
      rw [hn₁', hn₂'] at hdis_eq
      simp only [hrep₁, hrep₂, hbf1, hbf2, List.any_cons, List.any_nil, Bool.or_false,
        Bool.false_or] at hdis_eq
      rw [hrep₁, hrep₂, hdis_eq]
  have hown'_eq : own₁' = own₂' := by
    cases v <;> simp only [h.own_eq] at hown₁ hown₂ <;> rw [hown₁, hown₂]
  have hdis_val : (q₁.nd.ipv6Disabled || rep₁.any fun | .duplicate _ d => d | _ => false) =
                  (q₂.nd.ipv6Disabled || rep₂.any fun | .duplicate _ d => d | _ => false) := by
    rw [h.ipv6Disabled_eq, hrep_eq]
  rw [hn₁', hn₂']
  refine
    { arp_eq := h.arp_eq, addrs4_eq := h.addrs4_eq, dups_eq := h.dups_eq
      cache_eq := by
        dsimp only; rw [h.ipv6Disabled_eq, hrep_eq]; split
        · rfl
        · exact h.cache_eq
      since_eq := h.since_eq, sent_eq := h.sent_eq
      own_eq := by dsimp only; rw [h.ipv6Disabled_eq, hrep_eq, hown'_eq]
      started_eq := h.started_eq, dadTimes_eq := h.dadTimes_eq, dadRefused_eq := h.dadRefused_eq
      routers_eq := h.routers_eq, dest_eq := h.dest_eq
      linkMtu_eq := h.linkMtu_eq, curHopLimit_eq := h.curHopLimit_eq
      baseReachable_eq := h.baseReachable_eq, retransTimer_eq := h.retransTimer_eq
      owedNa_perm := by
        dsimp only; rw [h.ipv6Disabled_eq, hrep_eq]; split
        · exact .refl _
        · exact h.owedNa_perm
      owedNs_perm := by
        dsimp only; rw [h.ipv6Disabled_eq, hrep_eq]; split
        · exact .refl _
        · exact h.owedNs_perm
      nsTimes_eq := h.nsTimes_eq, rs_eq := h.rs_eq, ras_eq := h.ras_eq
      enabled_eq := h.enabled_eq
      owedUp_perm := by dsimp only; rw [hrep_eq]; exact _root_.Link.Calls.pushOwedUp_perm h.owedUp_perm
      ipv6Disabled_eq := hdis_val
      retransChangedAt_eq := h.retransChangedAt_eq
      dadFinished_eq := h.dadFinished_eq, missedDeadline_eq := h.missedDeadline_eq }

theorem step_agree_nd {c : _root_.Link.Calls.Config}
    {q₁ q₂ q₁' q₂' : _root_.Link.Calls.State}
    {b : _root_.Link.Bytes} {f : Frame} {t : Nat} {ip : IpFields} {icmp : _root_.Link.Bytes}
    {out : Outcome} {disableIpv6 : Bool}
    (h : StateAgree q₁ q₂)
    (h1 : _root_.Link.Calls.Step c q₁ (.nd b f t ip icmp out disableIpv6) q₁')
    (h2 : _root_.Link.Calls.Step c q₂ (.nd b f t ip icmp out disableIpv6) q₂') :
    StateAgree q₁' q₂' := by
  obtain ⟨-, -, -, -, hrx1, m₁, hm1, hrest1⟩ := h1
  obtain ⟨-, -, -, -, hrx2, m₂, hm2, hrest2⟩ := h2
  have hm := h.missedAt_eq t hm1 hm2
  cases out with
  | discard =>
    obtain ⟨-, rfl⟩ := hrest1; obtain ⟨-, rfl⟩ := hrest2
    exact { h with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                   missedDeadline_eq := hm }
  | routerRedirect => cases hrest1
  | accept body os =>
    have hbf : q₁.nd.ipv6Disabled = false := by
      cases hd : q₁.nd.ipv6Disabled
      · rfl
      · simp [hd] at hrx1
    obtain ⟨n₁', hacc1, hdis1, rfl⟩ := hrest1
    obtain ⟨n₂', hacc2, hdis2, rfl⟩ := hrest2
    have hdis_eq : n₁'.ipv6Disabled = n₂'.ipv6Disabled := by
      rw [hdis1, hdis2, h.ipv6Disabled_eq]
    have hnd_agree : StateAgree { q₁ with nd := n₁' } { q₂ with nd := n₂' } := by
      cases body with
      | ns target =>
        simp only [_root_.Link.Calls.Accepts] at hacc1 hacc2
        rw [h.test_eq] at hacc1
        cases ht : q₂.nd.test target with
        | some d =>
          rw [ht] at hacc1 hacc2; dsimp only at hacc1 hacc2
          cases hv : (dadOnNs c.loopback ip.src d).2 with
          | pending =>
            simp only [hv] at hacc1 hacc2
            rw [hacc1, hacc2]
            exact { h with own_eq := by simp [_root_.Link.Calls.NdState.setTest, h.own_eq] }
          | duplicate =>
            simp only [hv] at hacc1 hacc2
            have hset : StateAgree { q₁ with nd := q₁.nd.setTest target (dadOnNs c.loopback ip.src d).1 }
                                   { q₂ with nd := q₂.nd.setTest target (dadOnNs c.loopback ip.src d).1 } :=
              { h with own_eq := by simp [_root_.Link.Calls.NdState.setTest, h.own_eq] }
            exact ends_agree hset hacc1 hacc2 hdis_eq (fun _ => hbf)
          | unique =>
            simp only [hv] at hacc1 hacc2
            have hset : StateAgree { q₁ with nd := q₁.nd.setTest target (dadOnNs c.loopback ip.src d).1 }
                                   { q₂ with nd := q₂.nd.setTest target (dadOnNs c.loopback ip.src d).1 } :=
              { h with own_eq := by simp [_root_.Link.Calls.NdState.setTest, h.own_eq] }
            exact ends_agree hset hacc1 hacc2 hdis_eq (fun hc => by cases hc)
        | none =>
          rw [ht] at hacc1 hacc2; dsimp only at hacc1 hacc2
          rw [h.assigned_eq] at hacc1
          by_cases ha : q₂.nd.assigned target = true
          · simp only [ha, ↓reduceIte] at hacc1 hacc2
            rw [hacc1, hacc2]
            have hse := h.setEntry_agree t ip.src (nsLearn ip.src (_root_.Link.Calls.slla os) (q₂.nd.cache ip.src)) false
            rw [h.cache_eq]
            exact { hse with owedNa_perm := hse.owedNa_perm.append_right _ }
          · simp only [ha, ↓reduceIte] at hacc1 hacc2
            rw [hacc1, hacc2]; exact h
      | na router sol ov target =>
        simp only [_root_.Link.Calls.Accepts] at hacc1 hacc2
        rw [h.test_eq] at hacc1
        cases ht : q₂.nd.test target with
        | some d =>
          rw [ht] at hacc1 hacc2
          exact ends_agree h hacc1 hacc2 hdis_eq (fun _ => hbf)
        | none =>
          rw [ht] at hacc1 hacc2
          rw [h.assigned_eq] at hacc1
          by_cases ha : q₂.nd.assigned target = true
          · simp only [ha, ↓reduceIte] at hacc1 hacc2
            rw [hacc1, hacc2]; exact h
          · simp only [ha, ↓reduceIte] at hacc1 hacc2
            rw [h.cache_eq] at hacc1
            rw [hacc1, hacc2]
            set r := naUpdate router sol ov (_root_.Link.Calls.tlla os) (q₂.nd.cache target)
            exact (h.setObservedEntry_agree t target r.1 (sol && r.1.any (·.reach == .reachable))).act_agree target r.2
      | ra hop _ _ lifetime reachable retrans =>
        obtain ⟨s₁, v₁, -, hv1, hn1'⟩ := hacc1
        obtain ⟨s₂, v₂, -, hv2, hn2'⟩ := hacc2
        have hse := h.setEntry_agree t ip.src (raLearn (_root_.Link.Calls.slla os) (q₂.nd.cache ip.src)) false
        have hdl : routerUpdate t lifetime (q₁.nd.routers ip.src) =
                   routerUpdate t lifetime (q₂.nd.routers ip.src) := by rw [h.routers_eq]
        have hmtu : v₁.linkMtu = v₂.linkMtu := by rw [hv1, hv2]; simp [raVariables, h.linkMtu_eq]
        have hhop : v₁.curHopLimit = v₂.curHopLimit := by rw [hv1, hv2]; simp [raVariables, h.curHopLimit_eq]
        have hbase : v₁.baseReachableTime = v₂.baseReachableTime := by rw [hv1, hv2]; simp [raVariables, h.baseReachable_eq]
        have hret : v₁.retransTimer = v₂.retransTimer := by rw [hv1, hv2]; simp [raVariables, h.retransTimer_eq]
        have hpar1 : v₁.parameters = v₂.parameters := by simp [Variables.parameters, hmtu, hhop]
        have hpar0 : q₁.nd.vars.parameters = q₂.nd.vars.parameters := by
          simp [Variables.parameters, h.linkMtu_eq, h.curHopLimit_eq]
        rw [hn1', hn2']
        refine
          { arp_eq := h.arp_eq, addrs4_eq := h.addrs4_eq, dups_eq := h.dups_eq
            cache_eq := by dsimp only; rw [h.cache_eq]; exact hse.cache_eq
            since_eq := by dsimp only; rw [h.cache_eq]; exact hse.since_eq
            sent_eq := by dsimp only; rw [h.cache_eq]; exact hse.sent_eq
            own_eq := h.own_eq, started_eq := h.started_eq, dadTimes_eq := h.dadTimes_eq, dadRefused_eq := h.dadRefused_eq
            routers_eq := by funext x; dsimp only; rw [hdl, h.routers_eq]
            dest_eq := by dsimp only; rw [h.routers_eq, h.dest_eq]
            linkMtu_eq := hmtu, curHopLimit_eq := hhop
            baseReachable_eq := hbase, retransTimer_eq := hret
            owedNa_perm := h.owedNa_perm
            owedNs_perm := by dsimp only; rw [h.cache_eq]; exact hse.owedNs_perm
            nsTimes_eq := h.nsTimes_eq, rs_eq := h.rs_eq
            ras_eq := by dsimp only; rw [h.ras_eq]
            enabled_eq := h.enabled_eq
            owedUp_perm := by dsimp only; rw [hpar1, hpar0]; exact _root_.Link.Calls.pushOwedUp_perm h.owedUp_perm
            ipv6Disabled_eq := h.ipv6Disabled_eq
            retransChangedAt_eq := by dsimp only; rw [h.retransChangedAt_eq, hret, h.retransTimer_eq]
            dadFinished_eq := h.dadFinished_eq
            missedDeadline_eq := h.missedDeadline_eq }
      | redirect target dest =>
        simp only [_root_.Link.Calls.Accepts] at hacc1 hacc2
        rw [hacc1, hacc2, h.cache_eq]
        have hse := h.setEntry_agree t target (redirectLearn target dest (_root_.Link.Calls.tlla os) (q₂.nd.cache target)) false
        exact { hse with dest_eq := by dsimp only; rw [h.dest_eq] }
      | rs =>
        simp only [_root_.Link.Calls.Accepts] at hacc1 hacc2
        rw [hacc1, hacc2]; exact h
    exact { hnd_agree with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            dups_eq := by
              cases body <;> dsimp only
              · exact h.dups_eq
              · exact h.dups_eq
              · rw [h.tentative_eq, hnd_agree.tentative_eq, hnd_agree.assigned_eq,
                    hnd_agree.ipv6Disabled_eq, h.dups_eq]
              · rw [h.tentative_eq, hnd_agree.tentative_eq, hnd_agree.assigned_eq,
                    hnd_agree.ipv6Disabled_eq, h.dups_eq]
              · exact h.dups_eq
            missedDeadline_eq := by dsimp only; rw [hnd_agree.missedDeadline_eq, hm] }

end LinkLayerProgress
