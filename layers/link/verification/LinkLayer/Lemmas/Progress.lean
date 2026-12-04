import LinkLayer.Inv.State
import LinkLayer.Step.Arp
import LinkLayer.Step.Nd.Core
import RfcFormLinkCalls
import LayerRfc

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
   `timers`, `prune_owed`, and `request_header`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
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

theorem step_agree_send6 {c : _root_.Link.Calls.Config}
    {q₁ q₂ q₁' q₂' : _root_.Link.Calls.State}
    {t : Nat} {f : _root_.StackBoundary.Frame} {hop : Ip6} {r : _root_.Link.Eth.Request} {w : _root_.Link.Bytes}
    (h : StateAgree q₁ q₂)
    (h1 : _root_.Link.Calls.Step c q₁ (.send6 t f hop r w) q₁')
    (h2 : _root_.Link.Calls.Step c q₂ (.send6 t f hop r w) q₂') :
    StateAgree q₁' q₂' := by
  obtain ⟨-, -, -, -, -, -, -, -, m₁, hm1, hrest1⟩ := h1
  obtain ⟨-, -, -, -, -, -, -, -, m₂, hm2, hrest2⟩ := h2
  have hm := h.missedAt_eq t hm1 hm2
  let dst := ip6At f.bytes 24
  let qt₁ : _root_.Link.Calls.State := { q₁.at t with nd := { q₁.nd with missedDeadline := m₁ } }
  let qt₂ : _root_.Link.Calls.State := { q₂.at t with nd := { q₂.nd with missedDeadline := m₂ } }
  let s₁ : _root_.Link.Calls.State :=
    if isMulticast hop || isMulticast dst || isUnspecified dst then qt₁
    else { qt₁ with nd := { qt₁.nd with dest := qt₁.nd.dest.sent dst hop } }
  let s₂ : _root_.Link.Calls.State :=
    if isMulticast hop || isMulticast dst || isUnspecified dst then qt₂
    else { qt₂ with nd := { qt₂.nd with dest := qt₂.nd.dest.sent dst hop } }
  have hs_agree : StateAgree s₁ s₂ := by
    dsimp only [s₁, s₂, qt₁, qt₂]
    split
    · exact { h with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq], missedDeadline_eq := hm }
    · exact { h with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                     dest_eq := by dsimp only; rw [h.dest_eq], missedDeadline_eq := hm }
  change (if isMulticast hop then q₁' = s₁ else
    ∃ en m', q₁.nd.cache hop = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some m' ∧ r.dst = m' ∧
      let st := nudStep (some en) (.send en.isRouter)
      q₁' = { s₁ with nd := (s₁.nd.setEntry t hop st.1 false).act hop st.2 }) at hrest1
  change (if isMulticast hop then q₂' = s₂ else
    ∃ en m', q₂.nd.cache hop = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some m' ∧ r.dst = m' ∧
      let st := nudStep (some en) (.send en.isRouter)
      q₂' = { s₂ with nd := (s₂.nd.setEntry t hop st.1 false).act hop st.2 }) at hrest2
  by_cases hmc : isMulticast hop = true
  · simp only [hmc, ↓reduceIte] at hrest1 hrest2
    rw [hrest1, hrest2]; exact hs_agree
  · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest1 hrest2
    obtain ⟨en₁, _, hc1, -, -, -, hq1'⟩ := hrest1
    obtain ⟨en₂, _, hc2, -, -, -, hq2'⟩ := hrest2
    rw [h.cache_eq, hc2] at hc1; cases hc1
    rw [hq1', hq2']
    exact (hs_agree.setEntry_agree t hop (nudStep (some en₁) (.send en₁.isRouter)).1 false).act_agree hop
      (nudStep (some en₁) (.send en₁.isRouter)).2

theorem step_agree {c : _root_.Link.Calls.Config}
    {q₁ q₂ q₁' q₂' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (h : StateAgree q₁ q₂)
    (h1 : _root_.Link.Calls.Step c q₁ e q₁')
    (h2 : _root_.Link.Calls.Step c q₂ e q₂') :
    StateAgree q₁' q₂' := by
  cases e with
  | station se =>
    obtain ⟨arp₁, m₁, hs1, hm1, rfl, -⟩ := h1
    obtain ⟨arp₂, m₂, hs2, hm2, rfl, -⟩ := h2
    have hst_eq : q₁.station c = q₂.station c := by simp [_root_.Link.Calls.State.station, h.addrs4_eq]
    rw [hst_eq, h.arp_eq] at hs1
    have harp := station_step_det hs1 hs2
    have hm : m₁ = m₂ := by
      cases se with
      | arp _ _ t _ _ | request t _ _ _ _ | flush t _ _ => exact h.missedAt_eq t hm1 hm2
      | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ | reply _ _ | send _ _ | taken | holdBack | forget _ _ =>
        rw [hm1, hm2, h.missedDeadline_eq]
    exact { h with arp_eq := harp, missedDeadline_eq := hm }
  | ipv6DisabledDrop _ _ =>
    obtain ⟨-, -, -, -, rfl⟩ := h1; obtain ⟨-, -, -, -, rfl⟩ := h2; exact h
  | tick t =>
    obtain ⟨-, m₁, hm1, rfl⟩ := h1; obtain ⟨-, m₂, hm2, rfl⟩ := h2
    exact { h with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                   missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | arpResolutionFailed _ =>
    obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := h1
    obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := h2
    exact { h with owedUp_perm := h.owedUp_perm.append_right _ }
  | nd _ _ _ _ _ _ _ => exact step_agree_nd h h1 h2
  | na t s reply opts ip icmp r w =>
    obtain ⟨-, -, -, pre₁, post₁, m₁, hna1, hm1, -, -, -, -, -, rfl⟩ := h1
    obtain ⟨-, -, -, pre₂, post₂, m₂, hna2, hm2, -, -, -, -, -, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            owedNa_perm := perm_remove_middle h.owedNa_perm hna1 hna2
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | dropUnresolvedNa t s =>
    obtain ⟨-, -, pre₁, post₁, m₁, hna1, hm1, -, -, -, rfl⟩ := h1
    obtain ⟨-, -, pre₂, post₂, m₂, hna2, hm2, -, -, -, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            owedNa_perm := perm_remove_middle h.owedNa_perm hna1 hna2
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | expireUnresolvedAnycastNa t s =>
    obtain ⟨-, -, pre₁, post₁, m₁, hna1, hm1, -, -, -, -, rfl⟩ := h1
    obtain ⟨-, -, pre₂, post₂, m₂, hna2, hm2, -, -, -, -, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            owedNa_perm := perm_remove_middle h.owedNa_perm hna1 hna2
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | ns t target act _ _ _ _ _ =>
    obtain ⟨-, -, -, -, -, -, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, -, -, -, -, -, -, m₂, hm2, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            owedNs_perm := h.owedNs_perm.erase (target, act)
            nsTimes_eq := by funext x; dsimp only; rw [h.nsTimes_eq]
            sent_eq := by funext x; dsimp only; rw [h.sent_eq]
            since_eq := by funext x; dsimp only; rw [h.since_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | nsUnsendable t target act =>
    obtain ⟨-, -, -, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, -, -, -, m₂, hm2, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            owedNs_perm := h.owedNs_perm.erase (target, act)
            sent_eq := by funext x; dsimp only; rw [h.sent_eq]
            since_eq := by funext x; dsimp only; rw [h.since_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | dadNs t a _ _ _ _ _ =>
    obtain ⟨-, -, -, d₁, ht1, -, -, -, -, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, -, -, d₂, ht2, -, -, -, -, -, m₂, hm2, rfl⟩ := h2
    rw [h.test_eq, ht2] at ht1; cases ht1
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            own_eq := by simp [_root_.Link.Calls.NdState.setTest, h.own_eq]
            dadTimes_eq := by funext x; dsimp only; rw [h.dadTimes_eq]
            dadRefused_eq := by funext x; dsimp only; rw [h.dadRefused_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | dadEnd t a =>
    obtain ⟨-, d₁, -, -, n₁', m₁, he1, hm1, rfl⟩ := h1
    obtain ⟨-, d₂, -, -, n₂', m₂, he2, hm2, rfl⟩ := h2
    have hdis_eq : n₁'.ipv6Disabled = n₂'.ipv6Disabled := by
      obtain ⟨own₁', rep₁, ⟨d₁', -, hrep₁, -⟩, hn₁'⟩ := he1
      obtain ⟨own₂', rep₂, ⟨d₂', -, hrep₂, -⟩, hn₂'⟩ := he2
      simp only [DadVerdict.report, Option.toList_some] at hrep₁ hrep₂
      rw [hn₁', hn₂']; simp [hrep₁, hrep₂, h.ipv6Disabled_eq]
    have hnd := ends_agree h he1 he2 hdis_eq (fun hc => by cases hc)
    exact { hnd with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            dadFinished_eq := by dsimp only; rw [hnd.dadFinished_eq]
            missedDeadline_eq := by dsimp only; rw [hnd.missedDeadline_eq, h.missedAt_eq t hm1 hm2] }
  | rs t _ _ _ _ _ =>
    obtain ⟨-, -, -, -, -, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, -, -, -, -, -, m₂, hm2, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            rs_eq := by dsimp only; rw [h.rs_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | nud t a ev =>
    obtain ⟨-, -, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, -, -, m₂, hm2, rfl⟩ := h2
    have hn := h.applyNud_agree c.resolutionOwedUp t a ev
    exact { hn with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | resolve t a =>
    obtain ⟨-, -, -, -, -, -, -, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, -, -, -, -, -, -, -, m₂, hm2, rfl⟩ := h2
    have hact := (h.setEntry_agree t a (nudStep none (.send (q₂.nd.routers a).isSome)).1 false).act_agree a (nudStep none (.send (q₂.nd.routers a).isSome)).2
    rw [h.routers_eq]
    exact { hact with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | send6 t f hop r w => exact step_agree_send6 h h1 h2
  | collect t a =>
    obtain ⟨-, _, m₁, -, -, hm1, rfl⟩ := h1
    obtain ⟨-, _, m₂, -, -, hm2, rfl⟩ := h2
    have hse := h.setEntry_agree t a none false
    exact { hse with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                     missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | collectDest d =>
    subst h1; subst h2
    exact { h with dest_eq := by dsimp only; rw [h.dest_eq] }
  | collectRouter t a =>
    obtain ⟨-, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, -, m₂, hm2, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            routers_eq := by funext x; dsimp only; rw [h.routers_eq]
            dest_eq := by dsimp only; rw [h.dest_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | routerExpires t a =>
    obtain ⟨-, _, -, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, _, -, -, m₂, hm2, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            routers_eq := by funext x; dsimp only; rw [h.routers_eq]
            dest_eq := by dsimp only; rw [h.dest_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | age t own' reports =>
    obtain ⟨-, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, -, m₂, hm2, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            own_eq := rfl
            owedNa_perm := by simp only [_root_.Link.Calls.filterAssignedNa]; exact h.owedNa_perm.filter _
            owedUp_perm := _root_.Link.Calls.pushOwedUp_perm h.owedUp_perm
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | address4 rq =>
    cases rq with
    | install a =>
      subst h1; subst h2
      simp only [h.addrs4_eq]
      split
      · exact { h with addrs4_eq := rfl }
      · exact h
    | withdraw a =>
      subst h1; subst h2
      exact { h with addrs4_eq := by dsimp only; rw [h.addrs4_eq] }
  | request t rq own' reports =>
    obtain ⟨-, m₁, hm1, h1'⟩ := h1
    obtain ⟨-, m₂, hm2, h2'⟩ := h2
    have hmeq := h.missedAt_eq t hm1 hm2
    rcases h1' with ⟨hc1, -, -, rfl⟩ | ⟨-, hc1, rfl⟩
    · rcases h2' with ⟨-, -, -, rfl⟩ | ⟨-, hc2, rfl⟩
      · exact { h with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                       missedDeadline_eq := hmeq }
      · exfalso
        cases rq with
        | withdraw _ => exact hc1.elim
        | install a _ pref val =>
          rcases hc1 with hinv | ⟨hsf, hpv⟩ | ⟨hcap, hno, hnd⟩
          · exact hinv hc2.1
          · rcases hc2.2.1 with hst | ⟨hp, hv⟩
            · rw [hsf] at hst; cases hst
            · rcases hpv with hp' | hv'
              · cases pref <;> simp at hp hp'
              · cases val <;> simp at hv hv'
          · rw [← h.own_eq, ← h.dups_eq] at hc2
            rcases hc2.2.2 with hf | ho | hd
            · rw [hcap] at hf; cases hf
            · simp [ho] at hno
            · simp [hd] at hnd
    · rcases h2' with ⟨hc2, -, -, rfl⟩ | ⟨-, -, rfl⟩
      · exfalso
        cases rq with
        | withdraw _ => exact hc2.elim
        | install a _ pref val =>
          rcases hc2 with hinv | ⟨hsf, hpv⟩ | ⟨hcap, hno, hnd⟩
          · exact hinv hc1.1
          · rcases hc1.2.1 with hst | ⟨hp, hv⟩
            · rw [hsf] at hst; cases hst
            · rcases hpv with hp' | hv'
              · cases pref <;> simp at hp hp'
              · cases val <;> simp at hv hv'
          · rw [h.own_eq, h.dups_eq] at hc1
            rcases hc1.2.2 with hf | ho | hd
            · rw [hcap] at hf; cases hf
            · simp [ho] at hno
            · simp [hd] at hnd
      · exact { h with
                arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
                dups_eq := by cases rq <;> simp [h.dups_eq]
                own_eq := rfl
                owedNa_perm := by
                  simp only [_root_.Link.Calls.filterAssignedNa]
                  cases rq with
                  | install a anycast _ _ =>
                    simp only [h.own_eq]
                    exact (h.owedNa_perm.filter _).filter _
                  | withdraw _ => exact h.owedNa_perm.filter _
                owedUp_perm := by
                  dsimp only
                  rw [h.owedUp_perm.length_eq]
                  split
                  · exact h.owedUp_perm
                  · exact h.owedUp_perm.append_right _
                started_eq := by cases rq <;> (funext x; simp [h.started_eq])
                dadTimes_eq := by cases rq <;> (funext x; simp [h.dadTimes_eq])
                dadRefused_eq := by cases rq <;> (funext x; simp [h.dadRefused_eq])
                enabled_eq := by cases rq <;> simp [h.enabled_eq]
                missedDeadline_eq := hmeq }
  | confirm t cf =>
    obtain ⟨-, m₁, hm1, hrest1⟩ := h1
    obtain ⟨-, m₂, hm2, hrest2⟩ := h2
    have hm := h.missedAt_eq t hm1 hm2
    rcases hrest1 with ⟨a₁, ha1, rfl⟩ | ⟨hno1, rfl⟩
    · rcases hrest2 with ⟨a₂, ha2, rfl⟩ | ⟨hno2, rfl⟩
      · have ha : a₁ = a₂ := by
          apply Vector.ext; intro j hj
          have := congrArg (fun l => l[j]?) (ha1.trans ha2.symm)
          simpa [Vector.getElem?_toList, hj] using this
        subst ha
        have hact := (h.setEntry_agree t a₁ (nudStep (q₂.nd.cache a₁) (Confirm.event cf)).1
            ((nudStep (q₂.nd.cache a₁) (Confirm.event cf)).1.any (·.reach == .reachable))).act_agree a₁
            (nudStep (q₂.nd.cache a₁) (Confirm.event cf)).2
        rw [h.cache_eq]
        exact { hact with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                          missedDeadline_eq := hm }
      · exact absurd ⟨a₁, ha1⟩ hno2
    · rcases hrest2 with ⟨a₂, ha2, rfl⟩ | ⟨-, rfl⟩
      · exact absurd ⟨a₂, ha2⟩ hno1
      · exact { h with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                       missedDeadline_eq := hm }
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ =>
    obtain ⟨-, rfl⟩ := h1; obtain ⟨-, rfl⟩ := h2; exact h
  | deviceRefusedSend _ _ _ =>
    subst h1; subst h2; exact h
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q₁ dropped q₁' at h1
    change _root_.Link.Calls.StepOwn c q₂ dropped q₂' at h2
    cases dropped with
    | dadNs t a =>
      obtain ⟨-, -, -, d₁, -, -, -, m₁, hm1, rfl⟩ := h1
      obtain ⟨-, -, -, d₂, -, -, -, m₂, hm2, rfl⟩ := h2
      exact { h with
              arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
              dadRefused_eq := by simp [h.dadRefused_eq]
              missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
    | keep => rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at h1 h2; subst h1; subst h2; exact h
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _
    | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at h1 h2
      exact step_agree h h1 h2
  | up u =>
    obtain ⟨pre₁, post₁, hu1, rfl⟩ := h1
    obtain ⟨pre₂, post₂, hu2, rfl⟩ := h2
    exact { h with owedUp_perm := perm_remove_middle h.owedUp_perm hu1 hu2 }
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨-, rfl, -⟩ := h1; obtain ⟨-, rfl, -⟩ := h2; exact h
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

theorem runs_agree {c : _root_.Link.Calls.Config} {l : List _root_.Link.Calls.Ev}
    {q₁ q₂ : _root_.Link.Calls.State}
    (h1 : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q₁)
    (h2 : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q₂) :
    StateAgree q₁ q₂ := by
  induction l using List.reverseRecOn generalizing q₁ q₂ with
  | nil =>
    have e1 := runs_nil_eq h1
    have e2 := runs_nil_eq h2
    rw [e1, e2]; exact .refl _
  | append_singleton xs x ih =>
    generalize hl1 : xs ++ [x] = l1 at h1
    cases h1 with
    | nil _ => simp at hl1
    | snoc r1 s1 =>
      rename_i log1 p1 e1
      have hlog1 := List.append_inj_left' hl1 rfl
      have he1 : x = e1 := by have := List.append_inj_right' hl1 rfl; simpa using this
      subst hlog1; subst he1
      generalize hl2 : xs ++ [x] = l2 at h2
      cases h2 with
      | nil _ => simp at hl2
      | snoc r2 s2 =>
        rename_i log2 p2 e2
        have hlog2 := List.append_inj_left' hl2 rfl
        have he2 : x = e2 := by have := List.append_inj_right' hl2 rfl; simpa using this
        subst hlog2; subst he2
        exact step_agree (ih r1 r2) s1 s2

theorem runs_split_append {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop}
    {l₁ l₂ : List E} {q' : Q}
    (h : Machines.Rfc.Runs init step (l₁ ++ l₂) q') :
    ∃ q, Machines.Rfc.Runs init step l₁ q ∧ Machines.Rfc.Runs (fun x => x = q) step l₂ q' := by
  induction l₂ using List.reverseRecOn generalizing q' with
  | nil =>
    simp only [List.append_nil] at h
    exact ⟨q', h, .nil rfl⟩
  | append_singleton xs x ih =>
    rw [← List.append_assoc] at h
    generalize hl : (l₁ ++ xs) ++ [x] = l at h
    cases h with
    | nil _ => simp at hl
    | snoc r s =>
      rename_i log p e
      have hlog := List.append_inj_left' hl rfl
      have he : x = e := by have := List.append_inj_right' hl rfl; simpa using this
      subst hlog; subst he
      obtain ⟨q, hr1, hr2⟩ := ih r
      exact ⟨q, hr1, .snoc hr2 s⟩

theorem step_clock_eq {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (h : _root_.Link.Calls.Step c q e q') :
    q'.arp.clock = match (_root_.Link.Calls.rfc c).time e with
      | none => q.arp.clock
      | some t => t := by
  simp only [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
  cases e with
  | station se =>
    obtain ⟨arp', -, hs, -, rfl, -⟩ := h
    cases se with
    | bad _ _ => rw [hs.2]
    | ip _ _ _ => rw [hs.2.2.2]
    | arp _ _ t _ _ => rw [hs.2.2.2.2.2.2]
    | arpBad _ _ _ => rw [hs.2.2.2]
    | arpIgnored _ _ => rw [hs.2.2.2]
    | reply _ _ => obtain ⟨_, _, -, -, rfl⟩ := hs; rfl
    | request t _ _ _ _ => rw [hs.2.2.2.2.2]
    | send _ _ => rw [hs.2]
    | flush t _ _ => rw [hs.2.2.2]
    | taken => rw [hs]
    | holdBack => rw [hs.2]
    | forget _ _ => rw [hs.2.2]
  | ipv6DisabledDrop _ _ => obtain ⟨-, -, -, -, rfl⟩ := h; rfl
  | tick t => obtain ⟨-, -, -, rfl⟩ := h; rfl
  | arpResolutionFailed _ => obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := h; rfl
  | nd _ _ t _ _ out _ =>
    obtain ⟨-, -, -, -, -, _, -, hrest⟩ := h
    cases out with
    | discard => obtain ⟨-, rfl⟩ := hrest; rfl
    | accept _ _ => obtain ⟨_, -, -, rfl⟩ := hrest; rfl
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ => obtain ⟨-, -, -, _, _, _, -, -, -, -, -, -, -, rfl⟩ := h; rfl
  | dropUnresolvedNa t _ => obtain ⟨-, -, _, _, _, -, -, -, -, -, rfl⟩ := h; rfl
  | expireUnresolvedAnycastNa t _ => obtain ⟨-, -, _, _, _, -, -, -, -, -, -, rfl⟩ := h; rfl
  | ns t _ _ _ _ _ _ _ => obtain ⟨-, -, -, -, -, -, -, _, -, rfl⟩ := h; rfl
  | nsUnsendable t _ _ => obtain ⟨-, -, -, -, _, -, rfl⟩ := h; rfl
  | dadNs t _ _ _ _ _ _ => obtain ⟨-, -, -, _, -, -, -, -, -, -, _, -, rfl⟩ := h; rfl
  | dadEnd t _ => obtain ⟨-, _, -, -, _, _, -, -, rfl⟩ := h; rfl
  | rs t _ _ _ _ _ => obtain ⟨-, -, -, -, -, -, _, -, rfl⟩ := h; rfl
  | nud t _ _ => obtain ⟨-, -, -, _, -, rfl⟩ := h; rfl
  | resolve t _ => obtain ⟨-, -, -, -, -, -, -, -, _, -, rfl⟩ := h; rfl
  | send6 t _ hop _ _ =>
    obtain ⟨-, -, -, -, -, -, -, -, _, -, hrest⟩ := h
    dsimp only at hrest
    by_cases hmc : isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest; subst hrest; split <;> rfl
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨_, _, -, -, -, -, rfl⟩ := hrest; split <;> rfl
  | collect t _ => obtain ⟨-, _, _, -, -, -, rfl⟩ := h; rfl
  | collectDest _ => subst h; rfl
  | collectRouter t _ => obtain ⟨-, -, _, -, rfl⟩ := h; rfl
  | routerExpires t _ => obtain ⟨-, _, -, -, _, -, rfl⟩ := h; rfl
  | age t _ _ => obtain ⟨-, -, _, -, rfl⟩ := h; rfl
  | address4 rq =>
    cases rq with
    | install _ => subst h; split <;> rfl
    | withdraw _ => subst h; rfl
  | request t _ _ _ =>
    obtain ⟨-, _, -, hrest⟩ := h
    rcases hrest with ⟨-, -, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
  | confirm t _ =>
    obtain ⟨-, _, -, hrest⟩ := h
    rcases hrest with ⟨_, -, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ => obtain ⟨-, rfl⟩ := h; rfl
  | deviceRefusedSend _ _ _ => subst h; rfl
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q dropped q' at h
    change q'.arp.clock = match dropped.time with | none => q.arp.clock | some t => t
    cases dropped with
    | dadNs t a =>
      obtain ⟨-, -, -, d, -, -, -, m, -, rfl⟩ := h; rfl
    | keep =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at h; subst h; rfl
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _
    | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at h
      rw [_root_.Link.Calls.ownRefused_time_eq c _ (fun _ _ h => by cases h)]
      exact step_clock_eq h
  | up _ => obtain ⟨_, _, -, rfl⟩ := h; rfl
  | bareIpIn _ _ | bareIpOut _ => obtain ⟨-, rfl, -⟩ := h; rfl
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

theorem latest_append_singleton {E B U W D : Type} (r : Machines.Rfc E B U W D)
    (l : List E) (e : E) :
    r.latest (l ++ [e]) = max (r.latest l) ((r.time e).getD 0) := by
  induction l with
  | nil => simp [Machines.Rfc.latest]
  | cons x xs ih =>
    simp only [List.cons_append, Machines.Rfc.latest, ih]
    omega

theorem runs_clock_le_latest {c : _root_.Link.Calls.Config} {l : List _root_.Link.Calls.Ev}
    {q : _root_.Link.Calls.State}
    (h : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q) :
    q.arp.clock ≤ (_root_.Link.Calls.rfc c).latest l := by
  induction h with
  | nil h0 => subst h0; simp [_root_.Link.Calls.State.initial, Machines.Rfc.latest]
  | @snoc log p q' e _ hstep ih =>
    rw [latest_append_singleton, step_clock_eq hstep]
    cases (_root_.Link.Calls.rfc c).time e with
    | none => simp only [Option.getD_none]; omega
    | some t => simp only [Option.getD_some]; omega

theorem missedDeadline_not_recoverable {c : _root_.Link.Calls.Config}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q)
    (hm : q.nd.missedDeadline = true) :
    ∀ t, ¬ (_root_.Link.Calls.rfc c).Recoverable l t := by
  rintro t ⟨ext, -, -, q_fin, hrun_all, hdone⟩
  obtain ⟨q₁, hrun₁, hrun_ext⟩ := runs_split_append hrun_all
  have hag := runs_agree hrun hrun₁
  have hm₁ : q₁.nd.missedDeadline = true := by rw [← hag.missedDeadline_eq]; exact hm
  exact missedDeadline_not_finishable hm₁ ext q_fin hrun_ext hdone

theorem overdue_not_recoverable {c : _root_.Link.Calls.Config}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State} {t : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q)
    (hod : q.nd.Overdue c t) :
    ¬ (_root_.Link.Calls.rfc c).Recoverable l t := by
  rintro ⟨ext, hown, hfrom, q_fin, hrun_all, hdone⟩
  obtain ⟨q₁, hrun₁, hrun_ext⟩ := runs_split_append hrun_all
  have hag := runs_agree hrun hrun₁
  have hod₁ : q₁.nd.Overdue c t := (hag.overdue_iff t).mp hod
  exact overdue_not_finishable hod₁ ext q_fin hrun_ext hown hfrom hdone

theorem dropped_not_recoverable {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q)
    {dropped live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm (dropped ++ live))
    (hdrop : ∀ x ∈ dropped, q.nd.missedDeadline = true ∨
      ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
        (isUnspecified x.ip.src = true ∨
          (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
        x.received + 1000 < s.now.val))
    {x : _root_.Link.Calls.Solicited} (hx : x ∈ dropped) :
    ∀ t, s.now.val ≤ t → ¬ (_root_.Link.Calls.rfc c).Recoverable l t := by
  intro t ht ⟨ext, hown, hfrom, q_fin, hrun_all, hdone⟩
  obtain ⟨q₁, hrun₁, hrun_ext⟩ := runs_split_append hrun_all
  have hag := runs_agree hrun hrun₁
  rcases hdrop x hx with hm | ⟨hany, hready, hlt⟩
  · have hm₁ : q₁.nd.missedDeadline = true := by rw [← hag.missedDeadline_eq]; exact hm
    exact missedDeadline_not_finishable hm₁ ext q_fin hrun_ext hdone
  · have hod : q.nd.Overdue c t := by
      refine ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, hany, hready, ?_⟩)))⟩
      · exact hperm.mem_iff.mpr (List.mem_append_left live hx)
      · have hmax : maxAnycastDelayTime = 1000 := rfl
        omega
    exact overdue_not_finishable ((hag.overdue_iff t).mp hod) ext q_fin hrun_ext hown hfrom hdone

/-! ## Section 2: Constructive ND Ethernet encoding builders -/

theorem u16_length (n : Nat) : (_root_.Link.u16 n).length = 2 := by
  rw [_root_.Link.u16_eq]; rfl

theorem byteAt_append_left_lt {a b : _root_.Link.Bytes} {i : Nat} (hi : i < a.length) :
    _root_.Link.byteAt (a ++ b) i = _root_.Link.byteAt a i := by
  unfold _root_.Link.byteAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem byteAt_append_right_ge {a b : _root_.Link.Bytes} {i : Nat} (hi : a.length ≤ i) :
    _root_.Link.byteAt (a ++ b) i = _root_.Link.byteAt b (i - a.length) := by
  unfold _root_.Link.byteAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem ip6At_append_right_ge {a b : _root_.Link.Bytes} {i : Nat} (hi : a.length ≤ i) :
    ip6At (a ++ b) i = ip6At b (i - a.length) := by
  apply Vector.ext
  intro j hj
  simp only [ip6At, Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), show i + j - a.length = (i - a.length) + j by omega]

theorem ip6At_of_toList (v : Ip6) (rest : _root_.Link.Bytes) :
    ip6At (v.toList ++ rest) 0 = v := by
  apply Vector.ext
  intro j hj
  simp only [ip6At, Vector.getElem_ofFn, Nat.zero_add, List.getD_eq_getElem?_getD]
  have hlt : j < v.toList.length := by simp [hj]
  rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
  simp

theorem encodes_in_eth_of_encodes {s : Sender} {cause : Cause} {body : Body}
    {opts : List RawOption} {ip : IpFields} {icmp : _root_.Link.Bytes} {dstMac : Mac}
    (henc : _root_.Link.Nd.Encodes s cause body opts ip icmp)
    (hext : ip.extensionHeaders = []) (hsec : ip.securityOverhead = 0)
    (hcdst : ip.checksumDestination = none)
    (hmcast : isMulticast ip.dst = true → dstMac = multicastMac ip.dst) :
    ∃ r w, r.dst = dstMac ∧ EncodesInEthernet s cause body opts ip icmp r w := by
  have hwf : s.WellFormed := henc.1
  have hhop : ip.hopLimit = 255 := henc.2.2.2.2.2.2.2.2.2.1
  have hmtu_le : ip.packetSize icmp.length ≤ s.linkMtu := henc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmtu_max : s.linkMtu ≤ maxEthernetMtu := hwf.2.1
  have hpsize : ip.packetSize icmp.length = 40 + icmp.length := by
    simp [IpFields.packetSize, hext, hsec]
  have hicmp_le : icmp.length ≤ 1460 := by
    have : maxEthernetMtu = 1500 := rfl
    omega
  let hdr : _root_.Link.Bytes :=
    [0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length ++ [58, 255] ++ ip.src.toList ++ ip.dst.toList
  let pkt : _root_.Link.Bytes := hdr ++ icmp
  let r : Request := ⟨dstMac, s.mac, none, .typed etherTypeIPv6 pkt⟩
  have hhdr_len : hdr.length = 40 := by
    simp [hdr, u16_length]
  have hpkt_len : pkt.length = 40 + icmp.length := by
    simp [pkt, hhdr_len]
  have hsend : _root_.Link.Model.sendable r = true := by
    simp only [_root_.Link.Model.sendable, r, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    have hhl := _root_.Link.Eth.header_length ⟨dstMac, s.mac, none, .typed etherTypeIPv6 pkt⟩
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hhl
    refine ⟨⟨⟨hwf.2.2.1, ?_⟩, ?_⟩, trivial⟩
    · rw [hhl]; simp only [Client.data, hpkt_len, FrameLimit.withoutFcs]; omega
    · exact ⟨⟨by decide, by decide⟩, by decide⟩
  have heth : _root_.Link.Eth.Encodes r (_root_.Link.Model.frame r) :=
    (_root_.Link.Model.encodes_frame hsend).1
  have hmatch : Ipv6PacketMatches {} true ip icmp pkt := by
    refine ⟨hdr, icmp, none, rfl, hhdr_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcdst⟩
    · simp [hdr, _root_.Link.byteAt]
    · have h4 : _root_.Link.be16At hdr 4 = icmp.length := by
        have h1 : hdr = [0x60, 0, 0, 0] ++ (_root_.Link.u16 icmp.length ++ ([58, 255] ++ ip.src.toList ++ ip.dst.toList)) := by
          simp [hdr, List.append_assoc]
        rw [h1]
        have hlen4 : ([0x60, 0, 0, 0] : _root_.Link.Bytes).length = 4 := rfl
        have := _root_.Link.be16At_append_right [0x60, 0, 0, 0]
          (_root_.Link.u16 icmp.length ++ ([58, 255] ++ ip.src.toList ++ ip.dst.toList)) 0
        rw [hlen4, Nat.add_zero] at this
        rw [this, _root_.Link.be16At_u16 icmp.length (by omega)]
      exact h4
    · have h7 : _root_.Link.byteAt hdr 7 = 255 := by
        have h1 : hdr = ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length) ++ ([58, 255] ++ ip.src.toList ++ ip.dst.toList) := by
          simp [hdr, List.append_assoc]
        rw [h1, byteAt_append_right_ge (by simp [u16_length])]
        simp [u16_length, _root_.Link.byteAt]
      rw [h7, hhop]
    · have h8 : ip6At hdr 8 = ip.src := by
        have h1 : hdr = ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length ++ [58, 255]) ++ (ip.src.toList ++ ip.dst.toList) := by
          simp [hdr, List.append_assoc]
        rw [h1, ip6At_append_right_ge (by simp [u16_length])]
        have hlen8 : ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length ++ [58, 255]).length = 8 := by
          simp [u16_length]
        rw [hlen8, Nat.sub_self, ip6At_of_toList]
      exact h8
    · have h24 : ip6At hdr 24 = ip.dst := by
        have h1 : hdr = ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length ++ [58, 255] ++ ip.src.toList) ++ (ip.dst.toList ++ []) := by
          simp [hdr, List.append_assoc]
        rw [h1, ip6At_append_right_ge (by simp [u16_length])]
        have hlen24 : ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length ++ [58, 255] ++ ip.src.toList).length = 24 := by
          simp [u16_length]
        rw [hlen24, Nat.sub_self, ip6At_of_toList]
      exact h24
    · have h6 : _root_.Link.byteAt hdr 6 = 58 := by
        have h1 : hdr = ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length) ++ ([58, 255] ++ ip.src.toList ++ ip.dst.toList) := by
          simp [hdr, List.append_assoc]
        rw [h1, byteAt_append_right_ge (by simp [u16_length])]
        simp [u16_length, _root_.Link.byteAt]
      rw [h6, hext, hsec]
      exact .upper true
    · simp [hext, hsec]
  exact ⟨r, _root_.Link.Model.frame r, rfl, henc, rfl, ⟨⟨pkt, rfl⟩, rfl, hmcast⟩, heth,
    pkt, rfl, hmatch, Or.inl hsec⟩

theorem solicitedNode_not_unspecified (a : Ip6) : isUnspecified (solicitedNode a) = false := by
  unfold isUnspecified
  rw [List.all_eq_false]
  refine ⟨(solicitedNode a).toList[0]'(by simp), List.getElem_mem _, ?_⟩
  simp [solicitedNode]

theorem solicitedNode_not_loopback (a : Ip6) : isLoopback (solicitedNode a) = false := by
  unfold isLoopback
  apply beq_false_of_ne
  intro h
  have h0 := congrArg (fun v : Ip6 => v[0]) h
  simp [solicitedNode, loopback] at h0

theorem solicitedNode_is_multicast (a : Ip6) : isMulticast (solicitedNode a) = true := by
  simp [isMulticast, solicitedNode]

theorem solicitedNode_is_solicitedNode (a : Ip6) : isSolicitedNode (solicitedNode a) = true := by
  unfold isSolicitedNode
  apply beq_iff_eq.mpr
  apply Vector.ext
  intro j hj
  simp only [solicitedNode, Vector.getElem_ofFn]
  split
  · rfl
  · simp [List.getD_eq_getElem?_getD, Vector.getElem?_toList, hj, ‹¬ j < 13›]

theorem allNodes_props :
    isUnspecified allNodes = false ∧ isLoopback allNodes = false ∧ isMulticast allNodes = true := by
  decide

theorem checksum_build (ip : IpFields) (body : Body) (opts : List RawOption) :
    let icmp := build ip body opts
    _root_.Link.be16At icmp 2 = checksumFor ip icmp := by
  dsimp only [build]
  set z := unsummed body opts
  have hz_ge : 4 ≤ z.length := by simp [z, unsummed]
  have ht2 : z.take 2 = [UInt8.ofNat body.kind.type, 0] := by simp [z, unsummed]
  have ht2_len : (z.take 2).length = 2 := by rw [ht2]; rfl
  have hu16_len : (_root_.Link.u16 (checksumFor ip z)).length = 2 := u16_length _
  have hlen : (z.take 2 ++ _root_.Link.u16 (checksumFor ip z) ++ z.drop 4).length = z.length := by
    simp [ht2_len, hu16_len]; omega
  have hcs_lt : checksumFor ip z < 65536 := by
    unfold checksumFor; dsimp only; omega
  have hbe : _root_.Link.be16At (z.take 2 ++ _root_.Link.u16 (checksumFor ip z) ++ z.drop 4) 2 =
      checksumFor ip z := by
    rw [List.append_assoc]
    have h1 := _root_.Link.be16At_append_right (z.take 2)
      (_root_.Link.u16 (checksumFor ip z) ++ z.drop 4) 0
    rw [ht2_len, Nat.add_zero] at h1
    rw [h1, _root_.Link.be16At_u16 _ hcs_lt]
  have hcs_eq : checksumFor ip (z.take 2 ++ _root_.Link.u16 (checksumFor ip z) ++ z.drop 4) =
      checksumFor ip z := by
    set cs := checksumFor ip z
    have ht : (z.take 2 ++ _root_.Link.u16 cs ++ z.drop 4).take 2 = z.take 2 := by
      rw [List.append_assoc, List.take_left' ht2_len]
    have hd : (z.take 2 ++ _root_.Link.u16 cs ++ z.drop 4).drop 4 = z.drop 4 := by
      exact List.drop_left' (by simp [ht2_len, hu16_len])
    change 0xFFFF - onesSum (pseudoHeader ip.src ip.pseudoDestination
        (z.take 2 ++ _root_.Link.u16 cs ++ z.drop 4).length ++
        ((z.take 2 ++ _root_.Link.u16 cs ++ z.drop 4).take 2 ++ [0, 0] ++
          (z.take 2 ++ _root_.Link.u16 cs ++ z.drop 4).drop 4)) = cs
    rw [hlen, ht, hd]
    rfl
  rw [hbe, hcs_eq]

theorem build_common_ns (ip : IpFields) (target : Ip6) (opts : List RawOption) :
    let icmp := build ip (.ns target) opts
    icmp.length = 24 + (opts.flatMap RawOption.bytes).length ∧
    _root_.Link.byteAt icmp 0 = Kind.neighborSolicitation.type ∧
    _root_.Link.byteAt icmp 1 = 0 ∧
    bodyOf .neighborSolicitation icmp = .ns target ∧
    icmp.drop 24 = opts.flatMap RawOption.bytes ∧
    fixedReservedZero .neighborSolicitation icmp ∧
    _root_.Link.be16At icmp 2 = checksumFor ip icmp := by
  dsimp only
  set z := unsummed (.ns target) opts
  set icmp := build ip (.ns target) opts
  have ht2 : z.take 2 = [UInt8.ofNat 135, 0] := rfl
  have hd4 : z.drop 4 = [0, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes := by
    simp [z, unsummed, afterChecksum]
  have hicmp_eq : icmp = [UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
      ([0, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) := by
    simp [icmp, build, z, ht2, hd4]
  have h4_len : ([UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z)).length = 4 := by
    simp [u16_length]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, checksum_build ip (.ns target) opts⟩
  · rw [hicmp_eq]; simp [u16_length]; omega
  · rw [hicmp_eq, List.append_assoc, byteAt_append_left_lt (by decide)]; decide
  · rw [hicmp_eq, List.append_assoc, byteAt_append_left_lt (by decide)]; decide
  · simp only [bodyOf, Body.ns.injEq]
    rw [hicmp_eq]
    have h8 : ([UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [0, 0, 0, 0]).length = 8 := by
      simp [u16_length]
    have hrew : [UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
        ([0, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) =
        ([UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [0, 0, 0, 0]) ++
        (target.toList ++ opts.flatMap RawOption.bytes) := by
      simp [List.append_assoc]
    rw [hrew, ip6At_append_right_ge (by omega), h8, Nat.sub_self, ip6At_of_toList]
  · rw [hicmp_eq]
    have hrew : [UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
        ([0, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) =
        ([UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [0, 0, 0, 0] ++ target.toList) ++
        opts.flatMap RawOption.bytes := by
      simp [List.append_assoc]
    rw [hrew]
    exact List.drop_left' (by simp [u16_length])
  · intro i hi4 hi8
    rw [hicmp_eq, byteAt_append_right_ge (by omega), h4_len]
    obtain rfl | rfl | rfl | rfl : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals simp [_root_.Link.byteAt]

theorem build_common_na (ip : IpFields) (r so o : Bool) (target : Ip6) (opts : List RawOption) :
    let icmp := build ip (.na r so o target) opts
    icmp.length = 24 + (opts.flatMap RawOption.bytes).length ∧
    _root_.Link.byteAt icmp 0 = Kind.neighborAdvertisement.type ∧
    _root_.Link.byteAt icmp 1 = 0 ∧
    bodyOf .neighborAdvertisement icmp = .na r so o target ∧
    icmp.drop 24 = opts.flatMap RawOption.bytes ∧
    fixedReservedZero .neighborAdvertisement icmp ∧
    _root_.Link.be16At icmp 2 = checksumFor ip icmp := by
  dsimp only
  set z := unsummed (.na r so o target) opts
  set icmp := build ip (.na r so o target) opts
  let flags : UInt8 := UInt8.ofNat ((if r then 128 else 0) + (if so then 64 else 0) + (if o then 32 else 0))
  have ht2 : z.take 2 = [UInt8.ofNat 136, 0] := rfl
  have hd4 : z.drop 4 = [flags, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes := by
    simp [z, unsummed, afterChecksum, flags]
  have hicmp_eq : icmp = [UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
      ([flags, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) := by
    simp [icmp, build, z, ht2, hd4]
  have h4_len : ([UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z)).length = 4 := by
    simp [u16_length]
  have hb4 : _root_.Link.byteAt icmp 4 = (if r then 128 else 0) + (if so then 64 else 0) + (if o then 32 else 0) := by
    rw [hicmp_eq, byteAt_append_right_ge (by omega), h4_len]
    simp only [Nat.sub_self, List.cons_append, _root_.Link.byteAt, List.getD_cons_zero, flags,
      UInt8.toNat_ofNat]
    cases r <;> cases so <;> cases o <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, checksum_build ip (.na r so o target) opts⟩
  · rw [hicmp_eq]; simp [u16_length]; omega
  · rw [hicmp_eq, List.append_assoc, byteAt_append_left_lt (by decide)]; decide
  · rw [hicmp_eq, List.append_assoc, byteAt_append_left_lt (by decide)]; decide
  · simp only [bodyOf, Body.na.injEq, hb4]
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases r <;> cases so <;> cases o <;> decide
    · cases r <;> cases so <;> cases o <;> decide
    · cases r <;> cases so <;> cases o <;> decide
    · rw [hicmp_eq]
      have h8 : ([UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [flags, 0, 0, 0]).length = 8 := by
        simp [u16_length]
      have hrew : [UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
          ([flags, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) =
          ([UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [flags, 0, 0, 0]) ++
          (target.toList ++ opts.flatMap RawOption.bytes) := by
        simp [List.append_assoc]
      rw [hrew, ip6At_append_right_ge (by omega), h8, Nat.sub_self, ip6At_of_toList]
  · rw [hicmp_eq]
    have hrew : [UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
        ([flags, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) =
        ([UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [flags, 0, 0, 0] ++ target.toList) ++
        opts.flatMap RawOption.bytes := by
      simp [List.append_assoc]
    rw [hrew]
    exact List.drop_left' (by simp [u16_length])
  · refine ⟨?_, fun i hi5 hi8 => ?_⟩
    · rw [hb4]; cases r <;> cases so <;> cases o <;> decide
    · rw [hicmp_eq, byteAt_append_right_ge (by omega), h4_len]
      obtain rfl | rfl | rfl : i = 5 ∨ i = 6 ∨ i = 7 := by omega
      all_goals simp [_root_.Link.byteAt]

theorem build_dadNs_encodes {s : Sender} (hwf : s.WellFormed)
    {target : Ip6} (htent : s.dadInProgress target) :
    ∃ opts ip icmp r w,
      ip.src = unspecified ∧ ip.dst = solicitedNode target ∧
      EncodesInEthernet s .none (.ns target) opts ip icmp r w := by
  let ip : IpFields := ⟨unspecified, solicitedNode target, 255, [], 0, none⟩
  let icmp := build ip (.ns target) []
  obtain ⟨hlen, h0, h1, hbody, hdrop, hres, hcs⟩ := build_common_ns ip target []
  have htarget_ok := hwf.2.2.2.1 target (Or.inr (Or.inr htent))
  have hlen24 : icmp.length = 24 := by simpa [icmp] using hlen
  have henc : _root_.Link.Nd.Encodes s .none (.ns target) [] ip icmp := by
    refine ⟨hwf, by simp [Body.kind, Kind.fixedLen, hlen24], h0, h1, hbody, hdrop, hres, hcs,
      (by simp), rfl, solicitedNode_not_unspecified target, solicitedNode_not_loopback target,
      (by simp only [ip]; decide), ?_, ?_⟩
    · have := hwf.1
      simp only [IpFields.packetSize, ip, hlen24, List.length_nil, minLinkMtu] at this ⊢
      omega
    · refine ⟨Or.inr ⟨by simp only [ip]; decide, htent⟩, Or.inl rfl, htarget_ok.2.2, htarget_ok.1, htarget_ok.2.1,
        fun _ => ⟨by simp [hasOption], solicitedNode_is_solicitedNode target⟩,
        fun h => by
          have hu : isUnspecified unspecified = true := by decide
          simp [ip, hu] at h⟩
  obtain ⟨r, w, -, heie⟩ := encodes_in_eth_of_encodes (dstMac := multicastMac (solicitedNode target))
    henc rfl rfl rfl (fun _ => rfl)
  exact ⟨[], ip, icmp, r, w, rfl, rfl, heie⟩

theorem build_ns_multicast_encodes {s : Sender} (hwf : s.WellFormed)
    {src target : Ip6} (hsrc : s.assigned src)
    (ht_unspec : isUnspecified target = false)
    (ht_loop : isLoopback target = false)
    (ht_mcast : isMulticast target = false) :
    ∃ opts ip icmp r w,
      ip.src = src ∧ ip.dst = solicitedNode target ∧
      EncodesInEthernet s .none (.ns target) opts ip icmp r w := by
  let opt : RawOption := ⟨optSourceLinkAddr, 1, s.mac.toList⟩
  let ip : IpFields := ⟨src, solicitedNode target, 255, [], 0, none⟩
  let icmp := build ip (.ns target) [opt]
  obtain ⟨hlen, h0, h1, hbody, hdrop, hres, hcs⟩ := build_common_ns ip target [opt]
  have hsrc_ok := hwf.2.2.2.1 src (Or.inl hsrc)
  have hlen32 : icmp.length = 32 := by
    simpa [icmp, opt, RawOption.bytes] using hlen
  have henc : _root_.Link.Nd.Encodes s .none (.ns target) [opt] ip icmp := by
    refine ⟨hwf, by simp [Body.kind, Kind.fixedLen, hlen32], h0, h1, hbody, hdrop, hres, hcs,
      ?_, rfl, solicitedNode_not_unspecified target, solicitedNode_not_loopback target,
      hsrc_ok.2.1, ?_, ?_⟩
    · intro o ho
      simp only [List.mem_singleton] at ho; subst ho
      refine ⟨?_, ?_⟩
      · refine ⟨by simp [opt, optSourceLinkAddr], by simp [opt], by simp [opt], by simp [opt],
          fun _ => ⟨rfl, by simp [opt]⟩,
          fun h => by simp [opt, optSourceLinkAddr, optPrefixInfo] at h,
          fun h => by simp [opt, optSourceLinkAddr, optRedirectedHeader] at h,
          fun h => by simp [opt, optSourceLinkAddr, optMtu] at h⟩
      · exact ⟨fun _ => rfl, fun h => by simp [opt, optSourceLinkAddr, optTargetLinkAddr] at h⟩
    · have := hwf.1
      simp only [IpFields.packetSize, ip, hlen32, List.length_nil, minLinkMtu] at this ⊢
      omega
    · refine ⟨Or.inl hsrc, Or.inl rfl, ht_mcast, ht_unspec, ht_loop,
        fun h => by simp [ip, hsrc_ok.1] at h,
        fun _ _ => by simp [hasOption, opt]⟩
  obtain ⟨r, w, -, heie⟩ := encodes_in_eth_of_encodes (dstMac := multicastMac (solicitedNode target))
    henc rfl rfl rfl (fun _ => rfl)
  exact ⟨[opt], ip, icmp, r, w, rfl, rfl, heie⟩

theorem build_ns_unicast_encodes {s : Sender} (hwf : s.WellFormed)
    {src target : Ip6} {dstMac : Mac} (hsrc : s.assigned src)
    (ht_unspec : isUnspecified target = false)
    (ht_loop : isLoopback target = false)
    (ht_mcast : isMulticast target = false) :
    ∃ opts ip icmp r w,
      ip.src = src ∧ ip.dst = target ∧ r.dst = dstMac ∧
      EncodesInEthernet s .none (.ns target) opts ip icmp r w := by
  let ip : IpFields := ⟨src, target, 255, [], 0, none⟩
  let icmp := build ip (.ns target) []
  obtain ⟨hlen, h0, h1, hbody, hdrop, hres, hcs⟩ := build_common_ns ip target []
  have hsrc_ok := hwf.2.2.2.1 src (Or.inl hsrc)
  have hlen24 : icmp.length = 24 := by simpa [icmp] using hlen
  have henc : _root_.Link.Nd.Encodes s .none (.ns target) [] ip icmp := by
    refine ⟨hwf, by simp [Body.kind, Kind.fixedLen, hlen24], h0, h1, hbody, hdrop, hres, hcs,
      (by simp), rfl, ht_unspec, ht_loop, hsrc_ok.2.1, ?_, ?_⟩
    · have := hwf.1
      simp only [IpFields.packetSize, ip, hlen24, List.length_nil, minLinkMtu] at this ⊢
      omega
    · refine ⟨Or.inl hsrc, Or.inr rfl, ht_mcast, ht_unspec, ht_loop,
        fun h => by simp [ip, hsrc_ok.1] at h,
        fun _ hm => by simp [ip, ht_mcast] at hm⟩
  obtain ⟨r, w, hrdst, heie⟩ := encodes_in_eth_of_encodes (dstMac := dstMac)
    henc rfl rfl rfl (fun hm => by simp [ip, ht_mcast] at hm)
  exact ⟨[], ip, icmp, r, w, rfl, rfl, hrdst, heie⟩

theorem isUnspecified_iff_eq (a : Ip6) : isUnspecified a = true ↔ a = unspecified := by
  constructor
  · intro h
    unfold isUnspecified at h
    rw [List.all_eq_true] at h
    apply Vector.ext
    intro j hj
    have hj' : a.toList[j]'(by simp [hj]) ∈ a.toList := List.getElem_mem _
    have h0 := beq_iff_eq.mp (h _ hj')
    simpa [unspecified] using h0
  · intro h; subst h; decide

theorem build_na_encodes {s : Sender} (hwf : s.WellFormed) (hrole : s.role = .host)
    (hprox : ∀ a, ¬ s.proxied a)
    (sol : _root_.Link.Calls.Solicited) (anyc : Bool) (dstMac : Mac)
    (hass : s.assigned sol.target)
    (hsrc_loop : isLoopback sol.ip.src = false)
    (hsrc_mcast : isUnspecified sol.ip.src = false → isMulticast sol.ip.src = false)
    (hns_type : _root_.Link.byteAt sol.icmp 0 = Kind.neighborSolicitation.type)
    (hns_ok : commonBroken .neighborSolicitation sol.ip sol.icmp = [])
    (hns_tgt : ip6At sol.icmp 8 = sol.target)
    (hdst_mac : isMulticast (if isUnspecified sol.ip.src then allNodes else sol.ip.src) = true →
      dstMac = multicastMac (if isUnspecified sol.ip.src then allNodes else sol.ip.src)) :
    let rep := naReply false s.mac sol.ip.src sol.ip.dst sol.target anyc false true
    ∃ opts ip icmp r w,
      ip.dst = rep.destination ∧ r.dst = dstMac ∧
      hasOption opts optTargetLinkAddr = rep.tlla.isSome ∧
      EncodesInEthernet s (.answers sol.ip sol.icmp)
        (.na rep.router rep.solicited rep.override rep.target) opts ip icmp r w := by
  dsimp only
  set rep := naReply false s.mac sol.ip.src sol.ip.dst sol.target anyc false true
  have hdst_eq : rep.destination = (if isUnspecified sol.ip.src then allNodes else sol.ip.src) := by
    simp only [rep, naReply]
    by_cases hu : sol.ip.src = unspecified
    · have hut : isUnspecified sol.ip.src = true := (isUnspecified_iff_eq _).mpr hu
      rw [ite_eq_left_of_eq_true _ _ (eq_true hu), ite_eq_left_of_eq_true _ _ (eq_true hut)]
    · have huf : isUnspecified sol.ip.src = false := by
        cases h : isUnspecified sol.ip.src
        · rfl
        · exact absurd ((isUnspecified_iff_eq _).mp h) hu
      rw [ite_eq_right_of_eq_false _ _ (eq_false hu), ite_eq_right_of_eq_false _ _ (by simp [huf])]
  have hsol_eq : rep.solicited = !isUnspecified sol.ip.src := by
    simp only [rep, naReply]
    by_cases hu : sol.ip.src = unspecified
    · have hut : isUnspecified sol.ip.src = true := (isUnspecified_iff_eq _).mpr hu
      rw [hut]; simp [hu]
    · have huf : isUnspecified sol.ip.src = false := by
        cases h : isUnspecified sol.ip.src
        · rfl
        · exact absurd ((isUnspecified_iff_eq _).mp h) hu
      rw [huf]; simp [hu]
  have htlla_some : rep.tlla = some s.mac := by simp [rep, naReply]
  let opt : RawOption := ⟨optTargetLinkAddr, 1, s.mac.toList⟩
  let ip : IpFields := ⟨sol.target, rep.destination, 255, [], 0, none⟩
  let icmp := build ip (.na rep.router rep.solicited rep.override rep.target) [opt]
  obtain ⟨hlen, h0, h1, hbody, hdrop, hres, hcs⟩ :=
    build_common_na ip rep.router rep.solicited rep.override rep.target [opt]
  have htgt_ok := hwf.2.2.2.1 sol.target (Or.inl hass)
  have hnot_dad : ¬ s.dadInProgress sol.target := fun hd => hwf.2.2.2.2 sol.target hd hass
  have hdst_unspec : isUnspecified rep.destination = false := by
    rw [hdst_eq]
    cases hu : isUnspecified sol.ip.src
    · exact hu
    · exact allNodes_props.1
  have hdst_loop : isLoopback rep.destination = false := by
    rw [hdst_eq]
    cases hu : isUnspecified sol.ip.src
    · exact hsrc_loop
    · exact allNodes_props.2.1
  have hmcast_sol : isMulticast rep.destination = true → rep.solicited = false := by
    intro hm
    rw [hdst_eq] at hm
    rw [hsol_eq]
    cases hu : isUnspecified sol.ip.src
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
      rw [hsrc_mcast hu] at hm; cases hm
    · rfl
  have hlen32 : icmp.length = 32 := by
    simpa [icmp, opt, RawOption.bytes] using hlen
  have henc : _root_.Link.Nd.Encodes s (.answers sol.ip sol.icmp)
      (.na rep.router rep.solicited rep.override rep.target) [opt] ip icmp := by
    refine ⟨hwf, by simp [Body.kind, Kind.fixedLen, hlen32], h0, h1, hbody, hdrop, hres, hcs,
      ?_, rfl, hdst_unspec, hdst_loop, htgt_ok.2.1, ?_, ?_⟩
    · intro o ho
      simp only [List.mem_singleton] at ho; subst ho
      refine ⟨?_, ?_⟩
      · refine ⟨by simp [opt, optTargetLinkAddr], by simp [opt], by simp [opt], by simp [opt],
          fun _ => ⟨rfl, by simp [opt]⟩,
          fun h => by simp [opt, optTargetLinkAddr, optPrefixInfo] at h,
          fun h => by simp [opt, optTargetLinkAddr, optRedirectedHeader] at h,
          fun h => by simp [opt, optTargetLinkAddr, optMtu] at h⟩
      · exact ⟨fun h => by simp [opt, optTargetLinkAddr, optSourceLinkAddr] at h, fun _ => rfl⟩
    · have := hwf.1
      simp only [IpFields.packetSize, ip, hlen32, List.length_nil, minLinkMtu] at this ⊢
      omega
    · refine ⟨hass, ?_, htgt_ok.2.2, hmcast_sol, ?_⟩
      · simp [rep, naReply, hrole]
      · refine ⟨hns_type, hns_ok, hdst_eq, hsol_eq, hns_tgt.symm,
          Or.inl (by rwa [hns_tgt]), by rwa [hns_tgt], fun _ => by simp [hasOption, opt],
          fun hp => absurd hp (hprox _)⟩
  obtain ⟨r, w, hrdst, heie⟩ := encodes_in_eth_of_encodes (dstMac := dstMac)
    henc rfl rfl rfl (fun hm => by
      change dstMac = multicastMac rep.destination
      change isMulticast rep.destination = true at hm
      rw [hdst_eq] at hm ⊢
      exact hdst_mac hm)
  exact ⟨[opt], ip, icmp, r, w, rfl, hrdst, by simp [hasOption, opt, htlla_some], heie⟩

/-! ## Section 4: `ready_owed_offset`, `wake`, and quiescence -/

theorem ready_owed_offset_loop_spec (start len : Usize) (places : Slice Owed)
    (hs : start.val < 8) (hlen : len.val ≤ 8) (hpl : places.val.length = 8) :
    ∀ (m : Nat) (k : Usize),
      k.val ≤ len.val → len.val - k.val = m →
      ∃ off : Usize,
        discovery.Link.ready_owed_offset_loop start len places 8#usize k = ok off ∧
        k.val ≤ off.val ∧ off.val ≤ len.val ∧
        (∀ j, k.val ≤ j → j < off.val →
          ∃ out, (ringElems places.val start.val len.val 8)[j]? = some (.Nd out) ∧
            out.target_link = .Resolve) ∧
        (off.val < len.val →
          match (ringElems places.val start.val len.val 8)[off.val]? with
          | some (.Arp _) => True
          | some (.Nd out) => out.target_link = .Known
          | none => False) := by
  intro m
  induction m with
  | zero =>
    intro k hk hm
    rw [discovery.Link.ready_owed_offset_loop.eq_1]
    have hnot : ¬ (k < len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨len, rfl, hk, le_refl _, fun j hj1 hj2 => by omega, fun h => by omega⟩
  | succ m ih =>
    intro k hk hm
    rw [discovery.Link.ready_owed_offset_loop.eq_1]
    have hlt : k < len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hk8 : k.val < 8 := by omega
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec start k 8#usize hs hk8 (by decide)
    have h8v : (8#usize).val = 8 := rfl
    rw [h8v] at hidxv
    rw [hidx, Std.bind_ok]
    have hidx8 : idx.val < 8 := by rw [hidxv]; omega
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec places idx (by simp [Slice.length, hpl]; exact hidx8))
    rw [hitem, Std.bind_ok]
    have hring_k : (ringElems places.val start.val len.val 8)[k.val]? = some item := by
      rw [List.getElem?_eq_getElem (by simp [ringElems]; omega)]
      simp only [ringElems, List.getElem_map, List.getElem_range]
      have hltp : (start.val + k.val) % 8 < places.val.length := by rw [hpl]; omega
      rw [LinkStationSend.getD_eq _ _ _ hltp]
      congr 1
      rw [hitemv]; congr 1; exact hidxv.symm
    cases item with
    | Arp a =>
      refine ⟨k, rfl, le_refl _, hk, fun j hj1 hj2 => by omega, fun _ => ?_⟩
      rw [hring_k]; trivial
    | Nd out =>
      cases htl : out.target_link with
      | Known =>
        refine ⟨k, by simp [htl], le_refl _, hk, fun j hj1 hj2 => by omega, fun _ => ?_⟩
        rw [hring_k]; exact htl
      | Resolve =>
        simp only [htl, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨k2, hk2, hk2v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        rw [hk2, Std.bind_ok]
        obtain ⟨off, hoff, hoff1, hoff2, hall, hhit⟩ := ih k2 (by scalar_tac) (by scalar_tac)
        refine ⟨off, hoff, by scalar_tac, hoff2, ?_, hhit⟩
        intro j hj1 hj2
        by_cases hjk : j = k.val
        · subst hjk; exact ⟨out, hring_k, htl⟩
        · exact hall j (by scalar_tac) hj2

theorem ready_owed_offset_spec (s : ArrayLink)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    ∃ off : Usize,
      discovery.Link.ready_owed_offset Mem s = ok off ∧
      off.val ≤ s.owed_len.val ∧
      (∀ j < off.val,
        ∃ out, (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[j]? = some (.Nd out) ∧
          out.target_link = .Resolve) ∧
      (off.val < s.owed_len.val →
        match (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[off.val]? with
        | some (.Arp _) => True
        | some (.Nd out) => out.target_link = .Known
        | none => False) := by
  unfold discovery.Link.ready_owed_offset
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok]
  have hs8 : s.owed.val.length = 8 := s.owed.property
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, hs8]
  rw [hlen8]
  obtain ⟨off, hoff, -, hoff2, hall, hhit⟩ :=
    ready_owed_offset_loop_spec s.owed_start s.owed_len s.owed.to_slice hs hlen
      (by simp [hs8]) s.owed_len.val 0#usize (by scalar_tac) (by scalar_tac)
  simp only [Array.val_to_slice] at hall hhit
  exact ⟨off, hoff, hoff2, fun j hj => hall j (by scalar_tac) hj, hhit⟩

theorem wake_eval (s : ArrayLink)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    ∃ off w,
      discovery.Link.ready_owed_offset Mem s = ok off ∧
      linkLayer.wake s = ok w ∧
      off.val ≤ s.owed_len.val ∧
      w = (if (off < s.owed_len) || (s.owed_up_len > 0#usize) then 0#u64
           else if s.arp_due < s.due then s.arp_due else s.due) ∧
      (∀ j < off.val,
        ∃ out, (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[j]? = some (.Nd out) ∧
          out.target_link = .Resolve) := by
  obtain ⟨off, hoff, hoff_le, hall, -⟩ := ready_owed_offset_spec s hs hlen
  refine ⟨off,
    if (off < s.owed_len) || (s.owed_up_len > 0#usize) then 0#u64
    else if s.arp_due < s.due then s.arp_due else s.due,
    hoff, ?_, hoff_le, rfl, hall⟩
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem s = _
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
  rw [hoff, Std.bind_ok]
  split <;> [rfl; (split <;> rfl)]

theorem list_mem_owedNds_iff {l : List Owed} {out : ndwire.NdOut} :
    out ∈ owedNds l ↔ Owed.Nd out ∈ l := by
  unfold owedNds
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x with
    | Arp _ => cases h
    | Nd m => simp at h; subst h; exact hx
  · intro h
    exact ⟨.Nd out, h, rfl⟩

theorem list_mem_owedArps_iff {l : List Owed} {a : ArpOut} :
    a ∈ owedArps l ↔ Owed.Arp a ∈ l := by
  unfold owedArps
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x with
    | Arp b => simp at h; subst h; exact hx
    | Nd _ => cases h
  · intro h
    exact ⟨.Arp a, h, rfl⟩

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => cases hb
  | cons hr _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hab⟩ := ih hb'
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hab⟩ := ih ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

theorem wake_not_overdue {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm live)
    (hnodrop : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live)
    {w : U64} (hw : linkLayer.wake s = ok w)
    {t : Nat} (hnow_lt : s.now.val < t) (ht : w.val = U64.max ∨ t ≤ w.val) :
    ¬ q.nd.Overdue c t := by
  obtain ⟨off, w', -, hw', hoff_le, hw_eq, hall⟩ := wake_eval s inv.owed_start_lt inv.owed_len_le
  rw [hw'] at hw; rw [ok.injEq] at hw; subst hw
  have hready_eq : off.val = s.owed_len.val ∧ s.owed_up_len.val = 0 := by
    by_cases hc : (off < s.owed_len) || (s.owed_up_len > 0#usize)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hw_eq
      subst hw_eq
      have h0 : (0#u64).val = 0 := rfl
      have hmax := u64_max_nat
      omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
      have h1 : ¬ (off.val < s.owed_len.val) := fun h => hc.1 (by scalar_tac)
      have h2 : ¬ (0 < s.owed_up_len.val) := fun h => hc.2 (by scalar_tac)
      omega
  have hw_le_due : w'.val ≤ s.due.val := by
    have hc : ((off < s.owed_len) || (s.owed_up_len > 0#usize)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨by scalar_tac, by scalar_tac⟩
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hw_eq
    rw [hw_eq]
    split <;> rename_i h
    · scalar_tac
    · exact le_refl _
  have hdue_bound : ∀ d : Nat, s.due.val ≤ activeAt d → t ≤ d := by
    intro d hd
    unfold activeAt at hd
    have hmax := u64_max_nat
    rcases ht with hwm | htw
    · omega
    · omega
  have hvars := inv.vars_eq
  have hret_eq : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [hvars]
  have htr1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
  rintro ⟨-, ⟨a, d, htest, hcase⟩ | ⟨a, en, hc, hcase⟩ | ⟨a, act, hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ |
    ⟨a, d, hrt, hlt⟩⟩
  · -- Case 1: tentative address DAD timer
    unfold _root_.Link.Calls.NdState.test at htest
    rw [List.findSome?_eq_some_iff] at htest
    obtain ⟨l₁, ox, l₂, hown_eq, hox, -⟩ := htest
    have hox_mem : ox ∈ q.nd.own := by rw [hown_eq]; simp
    rw [inv.own_eq, List.mem_filterMap] at hox_mem
    obtain ⟨o, ho_take, ho_eq⟩ := hox_mem
    obtain ⟨i, hi_len, ho_get⟩ : ∃ i < s.nd.own_len.val, s.nd.own.val[i]? = some o := by
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho_take
      have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
      have hown_le := inv.own_len_le
      have hi1 : i < s.nd.own_len.val := by
        simp only [List.length_take] at hi; omega
      have hi2 : i < s.nd.own.val.length := by omega
      refine ⟨i, hi1, ?_⟩
      rw [List.getElem?_eq_getElem hi2]
      rw [List.getElem_take] at hget
      exact congrArg some hget
    cases hst : o.state with
    | Tentative =>
      simp only [hst, Option.some.injEq] at ho_eq
      subst ho_eq
      simp only at hox
      split at hox
      · rename_i haeq
        simp only [Option.some.injEq] at hox
        subst hox
        have hd_le := inv.due_bound.2.1 i hi_len o ho_get hst
        obtain ⟨hsent_le, -, hstart_le, hsent0, hsent1⟩ := inv.own_dad_inv i hi_len o ho_get hst
        rcases hcase with ⟨hlt1, hlt2⟩ | ⟨heq1, hlt2⟩
        · have hs0 : o.dad.sent.val = 0 := by dsimp only at hlt1; omega
          obtain ⟨hdt, hdl⟩ := hsent0 hs0
          rw [← haeq, hdt] at hlt2
          simp only [List.getLast?_nil] at hlt2
          rw [inv.dadRetryAt_eq hi_len ho_get hst] at hlt2
          have ht_le := hdue_bound _ (hdl ▸ hd_le)
          omega
        · have hs1 : o.dad.sent.val = 1 := by dsimp only at heq1; omega
          obtain ⟨hdt, -, hdl⟩ := hsent1 hs1
          rw [← haeq, hdt] at hlt2
          simp only [List.getLast?_singleton, Option.getD_some] at hlt2
          have ht_le := hdue_bound _ (hdl ▸ hd_le)
          rw [hret_eq] at hlt2
          omega
      · cases hox
    | Assigned =>
      simp only [hst, Option.some.injEq] at ho_eq
      subst ho_eq
      simp only at hox
      split at hox <;> cases hox
    | Duplicate =>
      simp [hst] at ho_eq
  · -- Case 2: Neighbor Cache entry timer
    rw [inv.cache_eq] at hc
    cases hfind : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a)) with
    | none => rw [hfind] at hc; cases hc
    | some n =>
      rw [hfind] at hc
      have hlive : n.failed = false := by
        cases hfl : n.failed
        · rfl
        · simp [hfl] at hc
      simp only [Option.bind_some, hlive, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
      subst hc
      have hn_mem := List.mem_of_find?_eq_some hfind
      have hn_pred := List.find?_some hfind
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hn_pred
      obtain ⟨hnz, haeq⟩ := hn_pred
      have hdb := (inv.due_bound.2.2.1 n hn_mem hnz).1
      obtain ⟨hsince, -, -, -, -, -, -, -, hdl, -⟩ := inv.cache_fields n hn_mem hnz
      replace hsince := hsince hlive
      replace hdl := hdl hlive
      rcases hcase with ⟨hr, hlt⟩ | ⟨hr, hnotM, hnotU, hlt⟩
      · cases hnr : n.entry.reach <;> simp [readEntry, readReach, hnr] at hr
        simp only [cacheDeadline, hnr] at hdl
        have ht_le := hdue_bound _ (hdl ▸ hdb)
        have hdp : delayFirstProbeTime = 5000 := rfl
        rw [← haeq, ← hsince, hdp] at hlt
        omega
      · have hwn : n.want_ns = .Nothing := by
          have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
          cases hwn' : n.want_ns with
          | Nothing => rfl
          | Multicast =>
            have hmem_f : (a, Action.multicastNs) ∈
                s.nd.cache.val.filterMap (fun n =>
                  if n.address == 0#u128 then none
                  else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
              rw [List.mem_filterMap]
              exact ⟨n, hn_mem, by simp [hbz, hwn', readSolicit, haeq]⟩
            exact absurd (inv.owedNs_perm.mem_iff.mpr hmem_f) hnotM
          | Unicast =>
            have hmem_f : (a, Action.unicastNs) ∈
                s.nd.cache.val.filterMap (fun n =>
                  if n.address == 0#u128 then none
                  else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
              rw [List.mem_filterMap]
              exact ⟨n, hn_mem, by simp [hbz, hwn', readSolicit, haeq]⟩
            exact absurd (inv.owedNs_perm.mem_iff.mpr hmem_f) hnotU
        cases hnr : n.entry.reach <;> simp [readEntry, readReach, hnr] at hr <;>
        · simp only [cacheDeadline, hnr, hwn] at hdl
          have ht_le := hdue_bound _ (hdl ▸ hdb)
          rw [← haeq, ← hsince, hret_eq] at hlt
          omega
  · -- Case 3: owedNs
    have hmem_f := inv.owedNs_perm.mem_iff.mp hmem
    rw [List.mem_filterMap] at hmem_f
    obtain ⟨n, hn_mem, hn_eq⟩ := hmem_f
    by_cases hnz : n.address = 0#u128
    · simp [hnz] at hn_eq
    · have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
      simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hn_eq
      have hwn : n.want_ns ≠ .Nothing := by
        intro h; rw [h] at hn_eq; cases hn_eq
      have haeq : ip6Of n.address = a := by
        cases h : n.want_ns <;> rw [h] at hn_eq <;> simp [readSolicit] at hn_eq
        · exact hn_eq.1
        · exact hn_eq.1
      have hdb := (inv.due_bound.2.2.1 n hn_mem hnz).2 hwn
      have ht_le := hdue_bound _ hdb
      have hsn : n.since.val = q.nd.since a :=
        haeq ▸ (inv.cache_fields n hn_mem hnz).1 (LinkLayerNdCore.live_of_want inv hn_mem hnz hwn)
      have hwr_le : whenReady n.ns_spaced_from s.nd.retrans_ms.val ≤
          q.nd.since a + s.nd.retrans_ms.val := by
        cases hl : n.ns_spaced_from with
        | Never => simp [whenReady]
        | At l =>
          have hll := inv.cache_spaced_le_since n hn_mem hnz l hl
          simp only [whenReady]
          omega
      rw [hret_eq] at hlt
      have hmax1 : q.nd.since a ≤ max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) :=
        le_max_right _ _
      have hmax2 : max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + s.nd.retrans_ms.val ≤
          max (max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + s.nd.retrans_ms.val)
            q.nd.retransChangedAt :=
        le_max_left _ _
      omega
  · -- Case 4: ready anycast owedNa
    obtain ⟨out, hout_mem, hrel⟩ := forall₂_mem_right hnodrop (hperm.mem_iff.mp hsol)
    have hout_ring : Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 :=
      list_mem_owedNds_iff.mp hout_mem
    obtain ⟨j, hj, hget_j⟩ := List.getElem_of_mem hout_ring
    have hj_len : j < s.owed_len.val := by simpa [ringElems] using hj
    obtain ⟨out', hout'_get, htl_res⟩ := hall j (by omega)
    have hout_eq : out' = out := by
      rw [List.getElem?_eq_getElem hj] at hout'_get
      rw [hget_j] at hout'_get
      cases hout'_get; rfl
    subst hout_eq
    obtain ⟨-, -, -, -, htl_rel, -⟩ := hrel
    simp only [htl_res] at htl_rel
    obtain ⟨hnot_mcast, hall_inc⟩ := htl_rel
    have hnot_unspec : isUnspecified sol.ip.src = false := by
      cases hu : isUnspecified sol.ip.src
      · rfl
      · have heq := (isUnspecified_iff_eq _).mp hu
        simp only [naReply, heq, ↓reduceIte, allNodes_props.2.2] at hnot_mcast
        cases hnot_mcast
    have hdst_eq : (naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
        (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).destination = sol.ip.src := by
      simp only [naReply]
      have hne : sol.ip.src ≠ unspecified := fun h => by
        rw [(isUnspecified_iff_eq _).mpr h] at hnot_unspec; cases hnot_unspec
      simp [hne]
    rw [hdst_eq] at hall_inc
    rcases hready with hu | hres
    · rw [hnot_unspec] at hu; cases hu
    · cases hc : q.nd.cache sol.ip.src with
      | none => rw [hc] at hres; cases hres
      | some en =>
        rw [hc] at hres hall_inc
        simp only [Option.any_some, Option.all_some, bne_iff_ne, beq_iff_eq] at hres hall_inc
        exact hres hall_inc
  · -- Case 5: a default router, whose deadline bounds `due`
    rw [inv.routers_eq] at hrt
    cases hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a)) with
    | none => rw [hf] at hrt; cases hrt
    | some r =>
      rw [hf] at hrt; simp only [Option.map_some, Option.some.injEq] at hrt
      have hr_mem := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      have hdb := inv.due_bound.2.2.2 r hr_mem hp.1
      have hdl := (inv.routers_fields r hr_mem hp.1).2
      rw [hdl] at hdb
      have := hdue_bound _ hdb
      omega

theorem quiescent_owed_empty_of_pruned {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {w : U64} (hw : linkLayer.wake s = ok w) (hw_max : w.val = U64.max)
    (hpruned : ∀ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 →
      out.target_link = .Resolve →
      ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination) :
    s.owed_len.val = 0 ∧ s.owed_up_len.val = 0 := by
  obtain ⟨off, w', -, hw', hoff_le, hw_eq, hall⟩ := wake_eval s inv.owed_start_lt inv.owed_len_le
  rw [hw'] at hw; rw [ok.injEq] at hw; subst hw
  have hmax := u64_max_nat
  have hready_eq : off.val = s.owed_len.val ∧ s.owed_up_len.val = 0 := by
    by_cases hc : (off < s.owed_len) || (s.owed_up_len > 0#usize)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hw_eq
      subst hw_eq; simp at hw_max; omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
      have h1 : ¬ (off.val < s.owed_len.val) := fun h => hc.1 (by scalar_tac)
      have h2 : ¬ (0 < s.owed_up_len.val) := fun h => hc.2 (by scalar_tac)
      omega
  have hdue_max : s.due.val = U64.max := by
    have hc : ((off < s.owed_len) || (s.owed_up_len > 0#usize)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨by scalar_tac, by scalar_tac⟩
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hw_eq
    rw [hw_eq] at hw_max
    split at hw_max <;> rename_i h
    · have : s.arp_due.val < s.due.val := by scalar_tac
      have := s.due.hBounds; simp [UScalarTy.numBits] at this; omega
    · exact hw_max
  refine ⟨?_, hready_eq.2⟩
  by_contra hpos
  have h0lt : 0 < off.val := by omega
  obtain ⟨out, hget, htl⟩ := hall 0 h0lt
  have hmem : Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 :=
    List.mem_of_getElem? hget
  obtain ⟨n, hn_mem, hnz, hne⟩ := hpruned out hmem htl
  obtain ⟨dropped, live, -, -, hlive⟩ := inv.owed_nd_rel
  have hmem_nd : out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) :=
    list_mem_owedNds_iff.mpr hmem
  obtain ⟨sol, -, hrel⟩ := forall₂_mem_left hlive hmem_nd
  obtain ⟨-, -, hdest_eq, -, htl_rel, -⟩ := hrel
  simp only [htl] at htl_rel
  obtain ⟨hdb1, hdb2⟩ := inv.due_bound.2.2.1 n hn_mem hnz
  cases hfl : n.failed
  · have hcq' := LinkLayerNdCore.cache_of_live inv hn_mem hnz hfl
    rw [hne] at hcq'
    have hall_inc := htl_rel.2
    rw [← hdest_eq, hcq'] at hall_inc
    simp only [Option.all_some, beq_iff_eq] at hall_inc
    have hreach_inc : n.entry.reach = .Incomplete := by
      cases hr : n.entry.reach <;> simp [readEntry, readReach, hr] at hall_inc
      rfl
    obtain ⟨-, -, -, -, -, -, -, -, hdl, -⟩ := inv.cache_fields n hn_mem hnz
    replace hdl := hdl hfl
    cases hwn : n.want_ns with
    | Nothing =>
      simp only [cacheDeadline, hreach_inc, hwn, activeAt] at hdl
      omega
    | Multicast | Unicast =>
      have hdb2' := hdb2 (by rw [hwn]; intro h; cases h)
      unfold activeAt at hdb2'
      omega
  · have hdl := (inv.cache_failed n hn_mem hnz hfl).2.2
    omega

theorem quiescent_finished_state {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {w : U64} (hw : linkLayer.wake s = ok w) (hw_max : w.val = U64.max)
    (howed0 : s.owed_len.val = 0)
    (hnm : q.nd.missedDeadline = false)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm live)
    (hnodrop : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live)
    (htable_fresh : ∀ ea ∈ q.arp.table, q.arp.clock < ea.2 + c.station.timeout) :
    _root_.Link.Calls.Done c q := by
  obtain ⟨off, w', -, hw', hoff_le, hw_eq, -⟩ := wake_eval s inv.owed_start_lt inv.owed_len_le
  rw [hw'] at hw; rw [ok.injEq] at hw; subst hw
  have hmax := u64_max_nat
  have hup0 : s.owed_up_len.val = 0 := by
    by_cases hc : (off < s.owed_len) || (s.owed_up_len > 0#usize)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hw_eq
      subst hw_eq; simp at hw_max; omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
      have h2 : ¬ (0 < s.owed_up_len.val) := fun h => hc.2 (by scalar_tac)
      omega
  have hdue_max : s.due.val = U64.max := by
    have hc : ((off < s.owed_len) || (s.owed_up_len > 0#usize)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨by scalar_tac, by scalar_tac⟩
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hw_eq
    rw [hw_eq] at hw_max
    split at hw_max <;> rename_i h
    · have : s.arp_due.val < s.due.val := by scalar_tac
      have := s.due.hBounds; simp [UScalarTy.numBits] at this; omega
    · exact hw_max
  have hring_nil : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 = [] := by
    rw [howed0]; rfl
  have harp_owed_nil : q.arp.owed = [] := by
    have h := inv.owed_arp_rel
    rw [hring_nil] at h; simp [owedArps] at h; exact h
  have howedUp_nil : q.nd.owedUp = [] := by
    rw [inv.owed_up_eq, hup0]; rfl
  have hlive_nil : live = [] := by
    rw [hring_nil] at hnodrop; simp [owedNds] at hnodrop; exact hnodrop
  have howedNa_nil : q.nd.owedNa = [] := by
    rw [hlive_nil] at hperm; exact hperm.symm.nil_eq.symm
  have howedNs_nil : q.nd.owedNs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    have hf := inv.owedNs_perm.mem_iff.mp hp
    rw [List.mem_filterMap] at hf
    obtain ⟨n, hn_mem, hn_eq⟩ := hf
    by_cases hnz : n.address = 0#u128
    · simp [hnz] at hn_eq
    · have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
      simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hn_eq
      have hwn : n.want_ns ≠ .Nothing := by intro h; rw [h] at hn_eq; cases hn_eq
      have hdb := (inv.due_bound.2.2.1 n hn_mem hnz).2 hwn
      unfold activeAt at hdb; omega
  refine ⟨⟨harp_owed_nil, htable_fresh⟩, howedUp_nil, hnm, fun _ =>
    ⟨howedNa_nil, howedNs_nil, ?_, ?_, ?_, ?_⟩⟩
  · -- No tentative own
    intro o ho d hst
    rw [inv.own_eq, List.mem_filterMap] at ho
    obtain ⟨o', ho'_take, ho'_eq⟩ := ho
    obtain ⟨i, hi_len, ho'_get⟩ : ∃ i < s.nd.own_len.val, s.nd.own.val[i]? = some o' := by
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho'_take
      have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
      have hown_le := inv.own_len_le
      have hi1 : i < s.nd.own_len.val := by simp [List.length_take] at hi; omega
      have hi2 : i < s.nd.own.val.length := by omega
      refine ⟨i, hi1, ?_⟩
      rw [List.getElem?_eq_getElem hi2, ← hget, List.getElem_take]
    cases hs' : o'.state with
    | Tentative =>
      have hdb := inv.due_bound.2.1 i hi_len o' ho'_get hs'
      obtain ⟨hsent_le, -, -, hsent0, hsent1⟩ := inv.own_dad_inv i hi_len o' ho'_get hs'
      by_cases h0 : o'.dad.sent.val = 0
      · have hdl := (hsent0 h0).2; unfold activeAt at hdl; omega
      · have hdl := (hsent1 (by omega)).2.2; unfold activeAt at hdl; omega
    | Assigned =>
      simp only [hs', Option.some.injEq] at ho'_eq
      subst ho'_eq; simp at hst
    | Duplicate => simp [hs'] at ho'_eq
  · -- Cache entries are reachable or stale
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
      subst hc
      have hn_mem := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      obtain ⟨hdb1, hdb2⟩ := inv.due_bound.2.2.1 n hn_mem hp.1
      obtain ⟨-, -, -, -, -, -, -, -, hdl, -⟩ := inv.cache_fields n hn_mem hp.1
      replace hdl := hdl hlive
      cases hr : n.entry.reach with
      | Reachable => exact Or.inl (by simp [readEntry, readReach, hr])
      | Stale => exact Or.inr (by simp [readEntry, readReach, hr])
      | Delay => simp only [cacheDeadline, hr, activeAt] at hdl; omega
      | Incomplete =>
        cases hwn : n.want_ns with
        | Nothing => simp only [cacheDeadline, hr, hwn, activeAt] at hdl; omega
        | Multicast | Unicast =>
          have h2 := hdb2 (by rw [hwn]; intro h; cases h); unfold activeAt at h2; omega
      | Probe =>
        cases hwn : n.want_ns with
        | Nothing => simp only [cacheDeadline, hr, hwn, activeAt] at hdl; omega
        | Multicast | Unicast =>
          have h2 := hdb2 (by rw [hwn]; intro h; cases h); unfold activeAt at h2; omega
  · -- No routers: a listed one would make `due` finite
    intro a
    rw [inv.routers_eq]
    cases hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a)) with
    | none => rfl
    | some r =>
      exfalso
      have hr_mem := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      have hdb := inv.due_bound.2.2.2 r hr_mem hp.1
      have hdl := (inv.routers_fields r hr_mem hp.1).2
      unfold activeAt at hdl; omega
  · -- Ages
    have hage_elem : ∀ o ∈ q.nd.own, age q.arp.clock o = (some o, none) := by
      intro o ho
      rw [inv.own_eq, List.mem_filterMap] at ho
      obtain ⟨o', -, ho'⟩ := ho
      cases hs' : o'.state with
      | Tentative =>
        simp only [hs', Option.some.injEq] at ho'; subst ho'
        rfl
      | Assigned =>
        simp only [hs', Option.some.injEq] at ho'; subst ho'
        rfl
      | Duplicate =>
        simp [hs'] at ho'
    have hages : ∀ l : List OwnAddress, (∀ o ∈ l, age q.arp.clock o = (some o, none)) →
        Ages q.arp.clock l l [] := by
      intro l hl
      induction l with
      | nil => exact ⟨rfl, rfl⟩
      | cons x xs ih =>
        have hx := hl x List.mem_cons_self
        have ⟨h1, h2⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        constructor
        · simp only [List.filterMap_cons, hx, ← h1]
        · simp only [List.filterMap_cons, hx, ← h2]
    exact hages q.nd.own hage_elem

/-! ## Section 3: Constructive `Recoverable` (`not_overdue_recoverable`) and `MeetsRfc` wrappers -/

theorem runs_append {S E : Type} {Init : S → Prop} {Step : S → E → S → Prop}
    {l₁ l₂ : List E} {q₁ q₂ : S}
    (h1 : Machines.Rfc.Runs Init Step l₁ q₁)
    (h2 : Machines.Rfc.Runs (fun x => x = q₁) Step l₂ q₂) :
    Machines.Rfc.Runs Init Step (l₁ ++ l₂) q₂ := by
  induction h2 with
  | nil h0 => subst h0; simpa using h1
  | snoc _ hstep ih =>
    rw [← List.append_assoc]
    exact Machines.Rfc.Runs.snoc ih hstep

theorem runs_single_step {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (h : _root_.Link.Calls.Step c q e q') :
    Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [e] q' := by
  have h1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([] ++ [e]) q' :=
    Machines.Rfc.Runs.snoc (Machines.Rfc.Runs.nil rfl) h
  simpa using h1

theorem from_append {E B U W D : Type} {r : Machines.Rfc E B U W D} {t : Nat} {es₁ es₂ : List E}
    (h1 : r.From t es₁) (h2 : r.From t es₂) : r.From t (es₁ ++ es₂) := by
  intro e he t' ht
  rcases List.mem_append.mp he with h | h
  · exact h1 e h t' ht
  · exact h2 e h t' ht

theorem from_mono {E B U W D : Type} {r : Machines.Rfc E B U W D} {t₁ t₂ : Nat} {es : List E}
    (hle : t₁ ≤ t₂) (h : r.From t₂ es) : r.From t₁ es :=
  fun e he t' ht => Nat.le_trans hle (h e he t' ht)

theorem own_append {E B U W D : Type} {r : Machines.Rfc E B U W D} {es₁ es₂ : List E}
    (h1 : ∀ e ∈ es₁, r.Own e) (h2 : ∀ e ∈ es₂, r.Own e) : ∀ e ∈ es₁ ++ es₂, r.Own e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h

theorem list_sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem list_sum_map_sub {α : Type} (l : List α) (f g : α → Nat) (a : α) (k : Nat)
    (hnodup : l.Nodup) (ha : a ∈ l)
    (heq : ∀ x ∈ l, x ≠ a → g x ≤ f x) (hsub : g a + k ≤ f a) :
    (l.map g).sum + k ≤ (l.map f).sum := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · have hrest := list_sum_map_le xs g f (fun y hy =>
        heq y (List.mem_cons_of_mem _ hy) (fun h => hnodup.1 (h ▸ hy)))
      omega
    · have hxne : x ≠ a := fun h => hnodup.1 (h ▸ hxs)
      have hxle := heq x List.mem_cons_self hxne
      have hrest := ih hnodup.2 hxs (fun y hy hne => heq y (List.mem_cons_of_mem _ hy) hne)
      omega

theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) (a : α) (k : Nat)
    (hnodup : l.Nodup) (ha : a ∈ l)
    (heq : ∀ x ∈ l, x ≠ a → g x ≤ f x) (hadd : g a ≤ f a + k) :
    (l.map g).sum ≤ (l.map f).sum + k := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · have hrest := list_sum_map_le xs g f (fun y hy =>
        heq y (List.mem_cons_of_mem _ hy) (fun h => hnodup.1 (h ▸ hy)))
      omega
    · have hxne : x ≠ a := fun h => hnodup.1 (h ▸ hxs)
      have hxle := heq x List.mem_cons_self hxne
      have hrest := ih hnodup.2 hxs (fun y hy hne => heq y (List.mem_cons_of_mem _ hy) hne)
      omega

def listMin : (l : List Nat) → l ≠ [] → Nat
  | [x], _ => x
  | x :: y :: rest, _ => min x (listMin (y :: rest) (by simp))

theorem listMin_mem : ∀ (l : List Nat) (h : l ≠ []), listMin l h ∈ l
  | [x], _ => List.mem_cons_self
  | x :: y :: rest, _ => by
    simp only [listMin]
    by_cases hle : x ≤ listMin (y :: rest) (by simp)
    · rw [Nat.min_eq_left hle]; exact List.mem_cons_self
    · rw [Nat.min_eq_right (by omega)]
      exact List.mem_cons_of_mem _ (listMin_mem (y :: rest) (by simp))

theorem listMin_le : ∀ (l : List Nat) (h : l ≠ []) (z : Nat), z ∈ l → listMin l h ≤ z
  | [x], _, z, hz => by simp only [List.mem_singleton] at hz; subst hz; exact le_refl _
  | x :: y :: rest, _, z, hz => by
    simp only [listMin]
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (listMin_le (y :: rest) (by simp) z hz')

theorem ages_of_valid_none (now : Nat) (own : List OwnAddress)
    (h : ∀ o ∈ own, o.validUntil = none ∧ o.preferredUntil = none ∧
      (∀ b, o.status = .assigned b → b = false)) :
    Ages now own own [] := by
  have hage : ∀ o ∈ own, age now o = (some o, none) := by
    intro o ho
    obtain ⟨hv, hp, hb⟩ := h o ho
    cases hst : o.status with
    | tentative d => simp [age, addressState, alive, hv, hp, hst]
    | assigned b =>
      have hbf := hb b hst
      subst hbf
      simp [age, addressState, alive, hv, hp, hst]
  induction own with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have hx := hage x List.mem_cons_self
    have ⟨h1, h2⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (fun y hy => hage y (List.mem_cons_of_mem _ hy))
    constructor
    · simp only [List.filterMap_cons, hx, ← h1]
    · simp only [List.filterMap_cons, hx, ← h2]

def listDedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then listDedup xs else x :: listDedup xs

theorem mem_listDedup {α : Type} [DecidableEq α] {l : List α} {a : α} :
    a ∈ listDedup l ↔ a ∈ l := by
  induction l with
  | nil => simp [listDedup]
  | cons x xs ih =>
    simp only [listDedup]
    by_cases hx : x ∈ xs
    · simp only [hx, ↓reduceIte, ih, List.mem_cons]
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun he => he ▸ hx) id⟩
    · simp only [hx, ↓reduceIte, List.mem_cons, ih]

theorem nodup_listDedup {α : Type} [DecidableEq α] (l : List α) : (listDedup l).Nodup := by
  induction l with
  | nil => simp [listDedup]
  | cons x xs ih =>
    simp only [listDedup]
    by_cases hx : x ∈ xs
    · simp only [hx, ↓reduceIte]; exact ih
    · simp only [hx, ↓reduceIte, List.nodup_cons]
      exact ⟨by rwa [mem_listDedup], ih⟩

theorem drain_arp_owed {c : _root_.Link.Calls.Config} (hbare : c.bareIp = false) :
    ∀ (n : Nat) (q : _root_.Link.Calls.State),
      q.arp.owed.length = n →
      (∀ o ∈ q.arp.owed, ∃ r w, _root_.Link.Arp.EthReplyEncodes o.st o.chk o.before o.after o.request o.reply r w) →
      ∃ ext, (∀ e ∈ ext, (_root_.Link.Calls.rfc c).Own e) ∧
        (∀ e ∈ ext, (_root_.Link.Calls.rfc c).time e = none) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ext
          { q with arp := { q.arp with owed := [] } } := by
  intro n
  induction n with
  | zero =>
    intro q hlen _
    have hnil : q.arp.owed = [] := List.eq_nil_of_length_eq_zero hlen
    refine ⟨[], (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
    have hq : { q with arp := { q.arp with owed := [] } } = q := by
      cases q with
      | mk arp addrs4 dups nd =>
        cases arp; simp only at hnil; subst hnil; rfl
    rw [hq]
    exact Machines.Rfc.Runs.nil rfl
  | succ n ih =>
    intro q hlen hall
    cases ho : q.arp.owed with
    | nil => simp [ho] at hlen
    | cons o rest =>
      obtain ⟨r, w, henc⟩ := hall o (by rw [ho]; exact List.mem_cons_self)
      let q1 : _root_.Link.Calls.State := { q with arp := { q.arp with owed := rest } }
      have hstep : _root_.Link.Calls.Step c q (.station (.reply r w)) q1 := by
        refine ⟨{ q.arp with owed := rest }, q.nd.missedDeadline, ?_, rfl, rfl,
          (fun _ _ _ h => by cases h), Or.inr hbare⟩
        exact ⟨o, rest, ho, henc, rfl⟩
      have hlen1 : q1.arp.owed.length = n := by simp [q1, ho] at hlen ⊢; omega
      have hall1 : ∀ o' ∈ q1.arp.owed, ∃ r w, _root_.Link.Arp.EthReplyEncodes o'.st o'.chk o'.before o'.after o'.request o'.reply r w :=
        fun o' ho' => hall o' (by rw [ho]; exact List.mem_cons_of_mem _ ho')
      obtain ⟨ext, hown, htime, hrun⟩ := ih q1 hlen1 hall1
      refine ⟨.station (.reply r w) :: ext, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨rfl, rfl⟩
        · exact hown e he'
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · rfl
        · exact htime e he'
      · have hcons : (.station (.reply r w) :: ext) = [.station (.reply r w)] ++ ext := rfl
        rw [hcons]
        have hqeq : { q1 with arp := { q1.arp with owed := [] } } = { q with arp := { q.arp with owed := [] } } := rfl
        rw [← hqeq]
        exact runs_append (runs_single_step hstep) hrun

theorem arp_owed_encodable_of_stateInv {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∀ o ∈ q.arp.owed, ∃ r w, _root_.Link.Arp.EthReplyEncodes o.st o.chk o.before o.after o.request o.reply r w := by
  intro o ho
  obtain ⟨arp, -, hrel⟩ := forall₂_mem_right inv.owed_arp_rel ho
  let arr : Std.Array U8 60#usize := Array.repeat 60#usize 0#u8
  let buf : Slice U8 := arr.to_slice
  obtain ⟨out', r, -, -, henc⟩ :=
    LinkLayerArp.arp_reply_step inv arp o hrel buf (by simp [buf, arr, Array.val_to_slice, arr.property])
  exact ⟨r, out'.val.map _root_.Link.ofWire, henc⟩

theorem flush_arp_table {c : _root_.Link.Calls.Config} (hbare : c.bareIp = false) (cur_t : Nat) :
    ∀ (n : Nat) (q : _root_.Link.Calls.State),
      q.arp.table.length = n →
      q.arp.clock = cur_t →
      q.nd.missedDeadline = false →
      ¬ q.nd.Overdue c cur_t →
      ∃ ext q',
        (∀ e ∈ ext, (_root_.Link.Calls.rfc c).Own e) ∧
        (_root_.Link.Calls.rfc c).From cur_t ext ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ext q' ∧
        q'.arp.owed = q.arp.owed ∧ q'.arp.clock = cur_t ∧
        q'.addrs4 = q.addrs4 ∧ q'.dups = q.dups ∧ q'.nd = q.nd ∧
        (∀ ea ∈ q'.arp.table, cur_t < ea.2 + c.station.timeout) := by
  intro n
  induction n with
  | zero =>
    intro q hlen hclk hnm hnod
    have hnil : q.arp.table = [] := List.eq_nil_of_length_eq_zero hlen
    exact ⟨[], q, (fun _ h => by cases h), (fun _ h => by cases h), Machines.Rfc.Runs.nil rfl,
      rfl, hclk, rfl, rfl, rfl, (fun ea hea => by rw [hnil] at hea; cases hea)⟩
  | succ n ih =>
    intro q hlen hclk hnm hnod
    by_cases hexp : ∃ ea ∈ q.arp.table, ea.2 + c.station.timeout ≤ cur_t
    · obtain ⟨⟨e, a⟩, hmem, hle⟩ := hexp
      let q1 : _root_.Link.Calls.State :=
        { q with arp := { q.arp with table := q.arp.table.erase (e, a), clock := cur_t },
                 nd := { q.nd with missedDeadline := false } }
      have hnd_eq : { q.nd with missedDeadline := false } = q.nd := by
        cases q with
        | mk arp addrs4 dups nd =>
          cases nd; simp only at hnm; subst hnm; rfl
      have hstep : _root_.Link.Calls.Step c q (.station (.flush cur_t e a)) q1 := by
        refine ⟨{ q.arp with table := q.arp.table.erase (e, a), clock := cur_t }, false, ?_, ?_, rfl,
          (fun _ _ _ h => by cases h), Or.inr hbare⟩
        · exact ⟨by omega, hmem, hle, rfl⟩
        · simp [_root_.Link.Calls.missedAt, hnm, hnod]
      have hlen1 : q1.arp.table.length = n := by
        simp only [q1]
        have he := List.length_erase_of_mem hmem
        omega
      have hq1_nd : q1.nd = q.nd := hnd_eq
      obtain ⟨ext, q', hown, hfrom, hrun, howed, hclk', h4, hdups, hnd', hfresh⟩ :=
        ih q1 hlen1 rfl (by rw [hq1_nd]; exact hnm) (by rw [hq1_nd]; exact hnod)
      refine ⟨.station (.flush cur_t e a) :: ext, q', ?_, ?_, ?_, howed, hclk', h4, hdups, by rw [hnd', hq1_nd], hfresh⟩
      · intro ev hev; rcases List.mem_cons.mp hev with rfl | hev'
        · exact ⟨rfl, rfl⟩
        · exact hown ev hev'
      · intro ev hev t' ht; rcases List.mem_cons.mp hev with rfl | hev'
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega
        · exact hfrom ev hev' t' ht
      · exact runs_append (runs_single_step hstep) hrun
    · push Not at hexp
      exact ⟨[], q, (fun _ h => by cases h), (fun _ h => by cases h), Machines.Rfc.Runs.nil rfl,
        rfl, hclk, rfl, rfl, rfl, hexp⟩

/-- Simulation invariant for constructive `Recoverable` (`sim_finish`). -/
structure SimInv (c : _root_.Link.Calls.Config) (dom rdom : List Ip6)
    (q : _root_.Link.Calls.State) (cur_t : Nat) : Prop where
  dom_nodup : dom.Nodup
  dom_valid : ∀ a ∈ dom, isUnspecified a = false ∧ isLoopback a = false ∧ isMulticast a = false
  arp_owed_nil : q.arp.owed = []
  clock_le : q.arp.clock ≤ cur_t
  ipv6_enabled : q.nd.ipv6Disabled = false
  missed_false : q.nd.missedDeadline = false
  not_overdue : ¬ q.nd.Overdue c cur_t
  transmits_one : c.transmits = 1
  bareIp_false : c.bareIp = false
  mtu_bounds : minLinkMtu ≤ q.nd.vars.linkMtu ∧ q.nd.vars.linkMtu ≤ maxEthernetMtu
  own_nodup : (q.nd.own.map (·.address)).Nodup
  own_valid : ∀ o ∈ q.nd.own,
    isUnspecified o.address = false ∧ isLoopback o.address = false ∧ isMulticast o.address = false ∧
    o.validUntil = none ∧ o.preferredUntil = none ∧ (∀ b, o.status = .assigned b → b = false)
  dad_inv : ∀ o ∈ q.nd.own, ∀ d, o.status = .tentative d → d.sent ≤ 1
  cache_dom : ∀ a en, q.nd.cache a = some en →
    (en.reach = .incomplete ∨ en.reach = .delay ∨ en.reach = .probe) → a ∈ dom
  cache_link : ∀ a en, q.nd.cache a = some en → en.reach ≠ .incomplete → ∃ m, en.linkAddr = some m
  sent_le : ∀ a en, q.nd.cache a = some en →
    (en.reach = .incomplete ∨ en.reach = .probe) → q.nd.sent a ≤ 3
  owedNs_nodup : q.nd.owedNs.Nodup
  owedNs_uniq : ∀ a act₁ act₂, (a, act₁) ∈ q.nd.owedNs → (a, act₂) ∈ q.nd.owedNs → act₁ = act₂
  owedNs_inv : ∀ a act, (a, act) ∈ q.nd.owedNs →
    a ∈ dom ∧ q.nd.sent a < 3 ∧
    ((act = .multicastNs ∧ ∃ en, q.nd.cache a = some en ∧ en.reach = .incomplete) ∨
     (act = .unicastNs ∧ ∃ en, q.nd.cache a = some en ∧ en.reach = .probe))
  owedNa_inv : ∀ s ∈ q.nd.owedNa,
    s.received ≤ cur_t ∧ q.nd.assigned s.target = true ∧
    isLoopback s.ip.src = false ∧ isMulticast s.ip.src = false ∧
    (isUnspecified s.ip.src = false → s.ip.src ∈ dom) ∧
    _root_.Link.byteAt s.icmp 0 = Kind.neighborSolicitation.type ∧
    commonBroken .neighborSolicitation s.ip s.icmp = [] ∧
    ip6At s.icmp 8 = s.target
  routers_dom : ∀ a d, q.nd.routers a = some d → a ∈ rdom

theorem SimInv.mem_of_test {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat} (si : SimInv c dom rdom q cur_t)
    {a : Ip6} {d : Dad} (ht : q.nd.test a = some d) :
    ∃ o ∈ q.nd.own, o.address = a ∧ o.status = .tentative d := by
  unfold _root_.Link.Calls.NdState.test at ht
  rw [List.findSome?_eq_some_iff] at ht
  obtain ⟨l₁, o, l₂, hown, ho, -⟩ := ht
  have hmem : o ∈ q.nd.own := by rw [hown]; simp
  split at ho
  · rename_i ha
    cases hst : o.status with
    | tentative d' => rw [hst] at ho; cases ho; exact ⟨o, hmem, ha, hst⟩
    | assigned _ => rw [hst] at ho; cases ho
  · cases ho

theorem SimInv.test_of_mem {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat} (si : SimInv c dom rdom q cur_t)
    {o : OwnAddress} (ho : o ∈ q.nd.own) {d : Dad} (hst : o.status = .tentative d) :
    q.nd.test o.address = some d := by
  unfold _root_.Link.Calls.NdState.test
  have haux : ∀ l : List OwnAddress, o ∈ l → (l.map (·.address)).Nodup →
      l.findSome? (fun u => if u.address = o.address then
        (match u.status with | .tentative d => some d | .assigned _ => none) else none) = some d := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro hm hnodup
      rw [List.map_cons, List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hm with rfl | hxs
      · simp [hst]
      · have hne : x.address ≠ o.address := fun he =>
          hnodup.1 (he ▸ List.mem_map.mpr ⟨o, hxs, rfl⟩)
        simp only [List.findSome?_cons, hne, ↓reduceIte]
        exact ih hxs hnodup.2
  exact haux q.nd.own ho si.own_nodup

theorem SimInv.sender_wf {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat} (si : SimInv c dom rdom q cur_t) :
    (q.nd.sender c).WellFormed := by
  refine ⟨si.mtu_bounds.1, si.mtu_bounds.2, c.station.recog.station_individual, ?_, ?_⟩
  · intro a ha
    rcases ha with hass | hprox | hdad
    · simp only [_root_.Link.Calls.NdState.sender, _root_.Link.Calls.NdState.assigned, List.any_eq_true] at hass
      obtain ⟨o, ho, hmatch⟩ := hass
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      have hv := si.own_valid o ho
      rw [← hmatch.1]; exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
    · cases hprox
    · simp only [_root_.Link.Calls.NdState.sender, _root_.Link.Calls.NdState.tentative, Option.isSome_iff_exists] at hdad
      obtain ⟨d, hd⟩ := hdad
      obtain ⟨o, ho, haeq, -⟩ := si.mem_of_test hd
      have hv := si.own_valid o ho
      rw [← haeq]; exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
  · intro a hdad hass
    simp only [_root_.Link.Calls.NdState.sender, _root_.Link.Calls.NdState.tentative, Option.isSome_iff_exists] at hdad
    obtain ⟨d, hd⟩ := hdad
    obtain ⟨o₁, ho₁, ha₁, hst₁⟩ := si.mem_of_test hd
    simp only [_root_.Link.Calls.NdState.sender, _root_.Link.Calls.NdState.assigned, List.any_eq_true] at hass
    obtain ⟨o₂, ho₂, hmatch⟩ := hass
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    have hnodup := si.own_nodup
    have ho_eq : o₁ = o₂ := by
      obtain ⟨i₁, hi₁, hg₁⟩ := List.getElem_of_mem ho₁
      obtain ⟨i₂, hi₂, hg₂⟩ := List.getElem_of_mem ho₂
      have heq_addr : (q.nd.own.map (·.address))[i₁]'(by simpa using hi₁) =
                      (q.nd.own.map (·.address))[i₂]'(by simpa using hi₂) := by
        simp [hg₁, hg₂, ha₁, hmatch.1]
      have hi_eq := (List.Nodup.getElem_inj_iff hnodup).mp heq_addr
      subst hi_eq; rw [← hg₁, ← hg₂]
    subst ho_eq
    rw [hst₁] at hmatch; cases hmatch.2

def simOwnWeight (o : OwnAddress) : Nat :=
  match o.status with
  | .tentative d => 10 * (2 - d.sent) + 10
  | .assigned _ => 0

def simCacheWeight (q : _root_.Link.Calls.State) (a : Ip6) : Nat :=
  match q.nd.cache a with
  | none => 0
  | some en =>
    match en.reach with
    | .reachable | .stale => 0
    | .delay => 200
    | .incomplete | .probe =>
      20 * (4 - q.nd.sent a) +
        (if (a, .multicastNs) ∈ q.nd.owedNs ∨ (a, .unicastNs) ∈ q.nd.owedNs then 0 else 10)

def simNaWeight (q : _root_.Link.Calls.State) (s : _root_.Link.Calls.Solicited) : Nat :=
  if isUnspecified s.ip.src = false ∧ q.nd.cache s.ip.src = none then 200 else 100

def simRank (dom : List Ip6) (q : _root_.Link.Calls.State) : Nat :=
  q.nd.owedUp.length +
  (q.nd.own.map simOwnWeight).sum +
  (dom.map (simCacheWeight q)).sum +
  (q.nd.owedNa.map (simNaWeight q)).sum

/-- Priority 1: emit an owed-up report/notification. -/
theorem sim_step_up {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t) {u : _root_.Link.Calls.Up} {rest : List _root_.Link.Calls.Up}
    (hu : q.nd.owedUp = u :: rest) :
    ∃ q', _root_.Link.Calls.Step c q (.up u) q' ∧ q'.nd.routers = q.nd.routers ∧
      (_root_.Link.Calls.rfc c).Own (.up u) ∧
      (_root_.Link.Calls.rfc c).From cur_t [.up u] ∧
      SimInv c dom rdom q' cur_t ∧ simRank dom q' < simRank dom q := by
  let q' : _root_.Link.Calls.State := { q with nd := { q.nd with owedUp := rest } }
  have hstep : _root_.Link.Calls.Step c q (.up u) q' := ⟨[], rest, hu, rfl⟩
  refine ⟨q', hstep, rfl, ⟨rfl, rfl⟩, fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht,
    ?_, ?_⟩
  · exact
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid, arp_owed_nil := si.arp_owed_nil
        clock_le := si.clock_le, ipv6_enabled := si.ipv6_enabled, missed_false := si.missed_false
        not_overdue := si.not_overdue, transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
        cache_dom := si.cache_dom, cache_link := si.cache_link, sent_le := si.sent_le
        owedNs_nodup := si.owedNs_nodup, owedNs_uniq := si.owedNs_uniq, owedNs_inv := si.owedNs_inv
        owedNa_inv := si.owedNa_inv, routers_dom := si.routers_dom }
  · unfold simRank
    have hc : simCacheWeight q' = simCacheWeight q := rfl
    have hna : simNaWeight q' = simNaWeight q := rfl
    rw [hc, hna]
    simp [q', hu]

/-- Priority 2: emit a ready solicited Neighbor Advertisement at `cur_t`. -/
theorem sim_step_na {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t) {s : _root_.Link.Calls.Solicited}
    (hs : s ∈ q.nd.owedNa)
    (hready : isUnspecified s.ip.src = true ∨ (q.nd.cache s.ip.src).any (·.reach != .incomplete) = true) :
    ∃ e q', _root_.Link.Calls.Step c q e q' ∧ q'.nd.routers = q.nd.routers ∧
      (_root_.Link.Calls.rfc c).Own e ∧
      (_root_.Link.Calls.rfc c).From cur_t [e] ∧
      SimInv c dom rdom q' cur_t ∧ simRank dom q' < simRank dom q := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hs
  obtain ⟨hrecv, hass, hloop, hmcast, hdom_s, htype, hok, htgt⟩ := si.owedNa_inv s hs
  let anyc : Bool := q.nd.own.any fun o => o.address == s.target && o.anycast
  have hdst_mac_ex : ∃ dstMac : Mac,
      (isMulticast (if isUnspecified s.ip.src then allNodes else s.ip.src) = true →
        dstMac = multicastMac (if isUnspecified s.ip.src then allNodes else s.ip.src)) ∧
      (isMulticast (if isUnspecified s.ip.src then allNodes else s.ip.src) = false →
        ∃ en m, q.nd.cache (if isUnspecified s.ip.src then allNodes else s.ip.src) = some en ∧
          en.reach ≠ .incomplete ∧ en.linkAddr = some m ∧ dstMac = m) := by
    cases hu : isUnspecified s.ip.src with
    | true =>
      refine ⟨multicastMac allNodes, fun _ => rfl, fun h => by
        simp only [allNodes_props.2.2] at h; cases h⟩
    | false =>
      have hres : (q.nd.cache s.ip.src).any (·.reach != .incomplete) = true := by
        rcases hready with h1 | h2
        · rw [hu] at h1; cases h1
        · exact h2
      cases hc : q.nd.cache s.ip.src with
      | none => rw [hc] at hres; cases hres
      | some en =>
        rw [hc] at hres
        simp only [Option.any_some, bne_iff_ne] at hres
        obtain ⟨m, hm⟩ := si.cache_link s.ip.src en hc hres
        refine ⟨m, fun h => by simp [hmcast] at h, fun _ => ⟨en, m, hc, hres, hm, rfl⟩⟩
  obtain ⟨dstMac, hdm1, hdm2⟩ := hdst_mac_ex
  have hwf := si.sender_wf
  obtain ⟨opts, ip, icmp, r, w, hip_dst, hr_dst, hopt, heie⟩ :=
    build_na_encodes hwf rfl (fun _ => id) s anyc dstMac hass hloop (fun _ => hmcast)
      htype hok htgt hdm1
  set rep := naReply false (q.nd.sender c).mac s.ip.src s.ip.dst s.target anyc false true
  have hrep_dst : rep.destination = (if isUnspecified s.ip.src then allNodes else s.ip.src) := by
    simp only [rep, naReply]
    by_cases hu : s.ip.src = unspecified
    · have hut := (isUnspecified_iff_eq _).mpr hu
      rw [ite_eq_left_of_eq_true _ _ (eq_true hu), ite_eq_left_of_eq_true _ _ (eq_true hut)]
    · have huf : isUnspecified s.ip.src = false := by
        cases h : isUnspecified s.ip.src
        · rfl
        · exact absurd ((isUnspecified_iff_eq _).mp h) hu
      rw [ite_eq_right_of_eq_false _ _ (eq_false hu), ite_eq_right_of_eq_false _ _ (by simp [huf])]
  have hany_bound : anyc = true → cur_t ≤ s.received + maxAnycastDelayTime := by
    intro hany
    by_contra hlt
    apply si.not_overdue
    exact ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hs, hany, hready, by omega⟩)))⟩
  have hans : Answers false c.station.recog.station
      (fun a => q.nd.own.any fun o => o.address == a && o.anycast)
      (fun _ => false) [(s.received, s.ip.src, s.ip.dst, s.target)] [(cur_t, rep)] := by
    refine ⟨id, fun _ _ h => h, fun i => ?_⟩
    have hi : i = ⟨0, by simp⟩ := Fin.ext (by
      have hlt : i.val < 1 := by exact i.isLt
      change i.val = 0; omega)
    subst hi
    refine ⟨hrecv, fun h => ?_, true, rfl⟩
    simp only [Bool.or_false] at h
    exact hany_bound h
  let q' : _root_.Link.Calls.State :=
    { q.at cur_t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q (.na cur_t s rep opts ip icmp r w) q' := by
    refine ⟨si.clock_le, si.bareIp_false, si.ipv6_enabled, pre, post, false, hsplit,
      by simp [_root_.Link.Calls.missedAt, si.missed_false, si.not_overdue],
      hans, heie, hip_dst, ?_, hopt, rfl⟩
    intro hnmc
    rw [hip_dst, hrep_dst] at hnmc ⊢
    obtain ⟨en, m, hc, hne, hm, hdm⟩ := hdm2 hnmc
    exact ⟨en, m, hc, hne, hm, by rw [hr_dst, hdm]⟩
  have hnod' : ¬ q'.nd.Overdue c cur_t := by
    rintro ⟨-, h1 | h2 | h3 | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inl h1⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inl h2)⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl h3))⟩
    · have hs'_mem : s' ∈ q.nd.owedNa := by
        rw [hsplit]; simp only [q', List.mem_append] at hs' ⊢
        rcases hs' with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs'_mem, hany', hready', hlt'⟩)))⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  refine ⟨.na cur_t s rep opts ip icmp r w, q', hstep, rfl, ⟨rfl, rfl⟩,
    fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    ?_, ?_⟩
  · refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
        cache_dom := si.cache_dom, cache_link := si.cache_link, sent_le := si.sent_le
        owedNs_nodup := si.owedNs_nodup, owedNs_uniq := si.owedNs_uniq, owedNs_inv := si.owedNs_inv
        owedNa_inv := fun s' hs' => by
          apply si.owedNa_inv s'
          rw [hsplit]; simp only [q', List.mem_append] at hs' ⊢
          rcases hs' with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
        routers_dom := si.routers_dom }
  · unfold simRank
    have hna_lt : (q'.nd.owedNa.map (simNaWeight q')).sum < (q.nd.owedNa.map (simNaWeight q)).sum := by
      have hfn : simNaWeight q' = simNaWeight q := rfl
      rw [hfn, hsplit]
      simp only [q', List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have hpos : 0 < simNaWeight q s := by unfold simNaWeight; split <;> omega
      omega
    have hc_eq : (dom.map (simCacheWeight q')).sum = (dom.map (simCacheWeight q)).sum := rfl
    simp only [q', hc_eq] at hna_lt ⊢
    omega

/-- The simulation invariant holds at any later time `next_t` at which no
timer is overdue. -/
theorem SimInv.advance {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t next_t : Nat}
    (si : SimInv c dom rdom q cur_t) (hle : cur_t ≤ next_t)
    (hnod_next : ¬ q.nd.Overdue c next_t) : SimInv c dom rdom q next_t :=
  { si with
    clock_le := Nat.le_trans si.clock_le hle
    not_overdue := hnod_next
    owedNa_inv := fun s hs => by
      obtain ⟨h1, h2⟩ := si.owedNa_inv s hs
      exact ⟨Nat.le_trans h1 hle, h2⟩ }

/-- The simulation invariant does not read the failure cooldowns. -/
theorem SimInv.with_failedUntil {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t) (f : Ip6 → Option Nat) :
    SimInv c dom rdom { q with nd := { q.nd with failedUntil := f } } cur_t :=
  { si with }

/-- Priority 3: start address resolution for an unresolved `s ∈ owedNa` whose `s.ip.src` has no
cache entry and no failure cooldown running (RFC 4861 section 7.2.2). -/
theorem sim_step_resolve {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t) {s : _root_.Link.Calls.Solicited}
    (hs : s ∈ q.nd.owedNa)
    (hunspec : isUnspecified s.ip.src = false)
    (hc_none : q.nd.cache s.ip.src = none)
    (hcool : ¬ q.nd.CoolingDown s.ip.src cur_t) :
    ∃ q', _root_.Link.Calls.Step c q (.resolve cur_t s.ip.src) q' ∧ q'.nd.routers = q.nd.routers ∧
      (_root_.Link.Calls.rfc c).Own (.resolve cur_t s.ip.src) ∧
      (_root_.Link.Calls.rfc c).From cur_t [.resolve cur_t s.ip.src] ∧
      SimInv c dom rdom q' cur_t ∧ simRank dom q' < simRank dom q := by
  obtain ⟨-, -, hloop, hmcast, hdom_f, -, -, -⟩ := si.owedNa_inv s hs
  have ha_dom : s.ip.src ∈ dom := hdom_f hunspec
  let a := s.ip.src
  let r := nudStep none (.send (q.nd.routers a).isSome)
  let q' : _root_.Link.Calls.State :=
    { q.at cur_t with nd := { (q.nd.setEntry cur_t a r.1 false).act a r.2 with missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q (.resolve cur_t a) q' :=
    ⟨si.clock_le, si.bareIp_false, si.ipv6_enabled, hc_none, hcool, hunspec, hloop, hmcast, false,
     by simp [_root_.Link.Calls.missedAt, si.missed_false, si.not_overdue], rfl⟩
  have hnot_in_ns : ∀ act, (a, act) ∉ q.nd.owedNs := by
    intro act hmem
    obtain ⟨-, -, hcas⟩ := si.owedNs_inv a act hmem
    rcases hcas with ⟨-, en, hc, -⟩ | ⟨-, en, hc, -⟩ <;> (rw [hc_none] at hc; cases hc)
  have hcache' : ∀ x, q'.nd.cache x = if x = a then some ⟨.incomplete, none, (q.nd.routers a).isSome⟩ else q.nd.cache x := by
    intro x; simp [q', r, nudStep, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  have hsince' : ∀ x, q'.nd.since x = if x = a then cur_t else q.nd.since x := by
    intro x
    simp [q', r, nudStep, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, a, hc_none]
  have hsent' : ∀ x, q'.nd.sent x = if x = a then 0 else q.nd.sent x := by
    intro x
    simp [q', r, nudStep, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, a, hc_none]
  have howedNs' : q'.nd.owedNs = q.nd.owedNs ++ [(a, .multicastNs)] := by
    have hfilt : (q.nd.owedNs.filter fun p =>
        if p.1 = a then (p.2 == .multicastNs && true) || (p.2 == .unicastNs && false) else true) = q.nd.owedNs := by
      apply List.filter_eq_self.mpr
      intro p hp
      have hne : p.1 ≠ a := fun h => hnot_in_ns p.2 (h ▸ hp)
      simp [hne]
    simpa [q', r, nudStep, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] using
      congrArg (· ++ [(a, Action.multicastNs)]) hfilt
  have hnod' : ¬ q'.nd.Overdue c cur_t := by
    rintro ⟨-, ⟨x, d, htest, hcase⟩ | ⟨x, en, hcx, hcase⟩ | ⟨x, act, hxmem, hlt⟩ | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inl ⟨x, d, htest, hcase⟩⟩
    · rw [hcache'] at hcx
      by_cases hxa : x = a
      · subst hxa; simp only [↓reduceIte, Option.some.injEq] at hcx; subst hcx
        rcases hcase with ⟨h1, -⟩ | ⟨-, hnm, -, -⟩
        · cases h1
        · exact hnm (by rw [howedNs']; simp)
      · simp only [hxa, ↓reduceIte] at hcx
        have hsi_x : q'.nd.since x = q.nd.since x := by rw [hsince']; simp [hxa]
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, hnm, hnu, hlt⟩
        · rw [hsi_x] at h2
          exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en, hcx, Or.inl ⟨h1, h2⟩⟩)⟩
        · rw [hsi_x] at hlt
          rw [howedNs'] at hnm hnu
          exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en, hcx, Or.inr ⟨h1,
            fun h => hnm (List.mem_append_left _ h), fun h => hnu (List.mem_append_left _ h), hlt⟩⟩)⟩
    · rw [howedNs', List.mem_append, List.mem_singleton] at hxmem
      rcases hxmem with hmem | heq
      · have hne : x ≠ a := fun h => hnot_in_ns act (h ▸ hmem)
        have hsi_x : q'.nd.since x = q.nd.since x := by rw [hsince']; simp [hne]
        rw [hsi_x] at hlt
        exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl ⟨x, act, hmem, hlt⟩))⟩
      · cases heq
        have hsi_a : q'.nd.since a = cur_t := by rw [hsince']; simp
        rw [hsi_a] at hlt; omega
    · have hready0 : isUnspecified s'.ip.src = true ∨ (q.nd.cache s'.ip.src).any (·.reach != .incomplete) = true := by
        rcases hready' with h1 | h2
        · exact Or.inl h1
        · rw [hcache'] at h2
          by_cases hxa : s'.ip.src = a
          · simp [hxa] at h2
          · simp only [hxa, ↓reduceIte] at h2; exact Or.inr h2
      exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs', hany', hready0, hlt'⟩)))⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  have hsi' : SimInv c dom rdom q' cur_t := by
    refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
        cache_dom := fun x en hcx hr => by
          rw [hcache'] at hcx
          by_cases hxa : x = a
          · subst hxa; exact ha_dom
          · simp only [hxa, ↓reduceIte] at hcx; exact si.cache_dom x en hcx hr
        cache_link := fun x en hcx hne => by
          rw [hcache'] at hcx
          by_cases hxa : x = a
          · subst hxa; simp only [↓reduceIte, Option.some.injEq] at hcx; subst hcx; exact absurd rfl hne
          · simp only [hxa, ↓reduceIte] at hcx; exact si.cache_link x en hcx hne
        sent_le := fun x en hcx hr => by
          rw [hcache'] at hcx; rw [hsent']
          by_cases hxa : x = a
          · simp [hxa]
          · simp only [hxa, ↓reduceIte] at hcx ⊢; exact si.sent_le x en hcx hr
        owedNs_nodup := by
          rw [howedNs', List.nodup_append]
          exact ⟨si.owedNs_nodup, List.nodup_singleton _, fun p hp p' hp' heq => by
            simp only [List.mem_singleton] at hp'; subst hp'; subst heq; exact hnot_in_ns .multicastNs hp⟩
        owedNs_uniq := fun x act₁ act₂ h1 h2 => by
          rw [howedNs', List.mem_append, List.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact si.owedNs_uniq x act₁ act₂ h1 h2
          · cases h2; exact absurd h1 (hnot_in_ns act₁)
          · cases h1; exact absurd h2 (hnot_in_ns act₂)
          · cases h1; cases h2; rfl
        owedNs_inv := fun x act hx => by
          rw [howedNs', List.mem_append, List.mem_singleton] at hx
          rcases hx with hm | heq
          · have hne : x ≠ a := fun h => hnot_in_ns act (h ▸ hm)
            obtain ⟨hd, hse, hcas⟩ := si.owedNs_inv x act hm
            refine ⟨hd, by rw [hsent']; simp [hne]; exact hse, ?_⟩
            rcases hcas with ⟨hact, en, hc, hr⟩ | ⟨hact, en, hc, hr⟩
            · exact Or.inl ⟨hact, en, by rw [hcache']; simp [hne]; exact hc, hr⟩
            · exact Or.inr ⟨hact, en, by rw [hcache']; simp [hne]; exact hc, hr⟩
          · cases heq
            refine ⟨ha_dom, by rw [hsent']; simp,
              Or.inl ⟨rfl, ⟨.incomplete, none, (q.nd.routers a).isSome⟩, by rw [hcache']; simp, rfl⟩⟩
        owedNa_inv := si.owedNa_inv, routers_dom := si.routers_dom }
  refine ⟨q', hstep, rfl, ⟨rfl, rfl⟩,
    fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    hsi', ?_⟩
  unfold simRank
  have hup_eq : q'.nd.owedUp.length = q.nd.owedUp.length := by
    simp [q', r, nudStep, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  have hown_eq : (q'.nd.own.map simOwnWeight).sum = (q.nd.own.map simOwnWeight).sum := rfl
  have hc_add : (dom.map (simCacheWeight q')).sum ≤ (dom.map (simCacheWeight q)).sum + 80 := by
    apply list_sum_map_add dom (simCacheWeight q) (simCacheWeight q') a 80 si.dom_nodup ha_dom
    · intro x _ hne
      unfold simCacheWeight
      rw [hcache', hsent', howedNs']
      simp only [hne, ↓reduceIte, List.mem_append, List.mem_singleton, Prod.mk.injEq, false_and, or_false]
      exact le_refl _
    · unfold simCacheWeight
      rw [hcache', hsent', howedNs']
      simp [a, hc_none]
  have hna_sub : (q'.nd.owedNa.map (simNaWeight q')).sum + 100 ≤ (q.nd.owedNa.map (simNaWeight q)).sum := by
    have howedNa_eq : q'.nd.owedNa = q.nd.owedNa := by
      simp [q', r, nudStep, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    rw [howedNa_eq]
    obtain ⟨pre, post, hsp⟩ := List.append_of_mem hs
    rw [hsp]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have hle_fn : ∀ s', simNaWeight q' s' ≤ simNaWeight q s' := by
      intro s'
      unfold simNaWeight
      rw [hcache']
      by_cases hxa : s'.ip.src = a
      · simp [hxa]; split <;> omega
      · simp [hxa]
    have hpre := list_sum_map_le pre (simNaWeight q') (simNaWeight q) (fun x _ => hle_fn x)
    have hpost := list_sum_map_le post (simNaWeight q') (simNaWeight q) (fun x _ => hle_fn x)
    have hs_drop : simNaWeight q' s + 100 ≤ simNaWeight q s := by
      unfold simNaWeight
      rw [hcache']
      simp [a, hunspec, hc_none]
    omega
  omega

/-- Priority 4: drop an unsendable owed NS when the interface has no assigned address. -/
theorem sim_step_nsUnsendable {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t) {a : Ip6} {act : Action}
    (hmem : (a, act) ∈ q.nd.owedNs)
    (hno_ass : ¬ ∃ x, q.nd.assigned x = true) :
    ∃ q', _root_.Link.Calls.Step c q (.nsUnsendable cur_t a act) q' ∧ q'.nd.routers = q.nd.routers ∧
      (_root_.Link.Calls.rfc c).Own (.nsUnsendable cur_t a act) ∧
      (_root_.Link.Calls.rfc c).From cur_t [.nsUnsendable cur_t a act] ∧
      SimInv c dom rdom q' cur_t ∧ simRank dom q' < simRank dom q := by
  obtain ⟨ha_dom, hsent_lt, hact_cas⟩ := si.owedNs_inv a act hmem
  let q' : _root_.Link.Calls.State :=
    { q.at cur_t with nd := { q.nd with
      owedNs := q.nd.owedNs.erase (a, act)
      sent := fun x => if x = a then q.nd.sent x + 1 else q.nd.sent x
      since := fun x => if x = a then cur_t else q.nd.since x
      missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q (.nsUnsendable cur_t a act) q' :=
    ⟨si.clock_le, si.ipv6_enabled, hmem, hno_ass, false,
     by simp [_root_.Link.Calls.missedAt, si.missed_false, si.not_overdue], rfl⟩
  have hnot_in' : ∀ act', (a, act') ∉ q'.nd.owedNs := by
    intro act' h
    have hmem0 := List.mem_of_mem_erase h
    have heq := si.owedNs_uniq a act' act hmem0 hmem
    subst heq
    exact (List.Nodup.not_mem_erase si.owedNs_nodup) h
  have hnod' : ¬ q'.nd.Overdue c cur_t := by
    rintro ⟨-, h1 | ⟨x, en, hcx, hcase⟩ | ⟨x, act', hxmem, hlt⟩ | h4⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inl h1⟩
    · by_cases hxa : x = a
      · subst hxa
        rcases hcase with ⟨hr, -⟩ | ⟨-, -, -, hlt⟩
        · rcases hact_cas with ⟨-, en', hc', hr'⟩ | ⟨-, en', hc', hr'⟩ <;>
            (rw [hc'] at hcx; cases hcx; rw [hr'] at hr; cases hr)
        · simp [q'] at hlt; omega
      · simp only [q', hxa, ↓reduceIte] at hcase
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, hnm, hnu, hlt⟩
        · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en, hcx, Or.inl ⟨h1, h2⟩⟩)⟩
        · have hnm0 : (x, .multicastNs) ∉ q.nd.owedNs := fun h =>
            hnm ((List.mem_erase_of_ne (fun he => hxa (congrArg Prod.fst he))).mpr h)
          have hnu0 : (x, .unicastNs) ∉ q.nd.owedNs := fun h =>
            hnu ((List.mem_erase_of_ne (fun he => hxa (congrArg Prod.fst he))).mpr h)
          exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en, hcx, Or.inr ⟨h1, hnm0, hnu0, hlt⟩⟩)⟩
    · have hne : x ≠ a := fun h => hnot_in' act' (h ▸ hxmem)
      have hm0 := List.mem_of_mem_erase hxmem
      simp only [q', hne, ↓reduceIte] at hlt
      exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl ⟨x, act', hm0, hlt⟩))⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr h4))⟩
  have hsi' : SimInv c dom rdom q' cur_t := by
    refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
        cache_dom := si.cache_dom, cache_link := si.cache_link
        sent_le := fun x en hcx hr => by
          dsimp only [q']
          by_cases hxa : x = a
          · subst hxa; simp only [↓reduceIte]; omega
          · simp only [hxa, ↓reduceIte]; exact si.sent_le x en hcx hr
        owedNs_nodup := si.owedNs_nodup.erase _
        owedNs_uniq := fun x a₁ a₂ h1 h2 =>
          si.owedNs_uniq x a₁ a₂ (List.mem_of_mem_erase h1) (List.mem_of_mem_erase h2)
        owedNs_inv := fun x act' hx => by
          have hne : x ≠ a := fun h => hnot_in' act' (h ▸ hx)
          obtain ⟨hd, hs, hcas⟩ := si.owedNs_inv x act' (List.mem_of_mem_erase hx)
          exact ⟨hd, by simp [q', hne, hs], hcas⟩
        owedNa_inv := si.owedNa_inv, routers_dom := si.routers_dom }
  refine ⟨q', hstep, rfl, ⟨rfl, rfl⟩,
    fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    hsi', ?_⟩
  unfold simRank
  have hc_sub : (dom.map (simCacheWeight q')).sum + 10 ≤ (dom.map (simCacheWeight q)).sum := by
    apply list_sum_map_sub dom (simCacheWeight q) (simCacheWeight q') a 10 si.dom_nodup ha_dom
    · intro x _ hne
      unfold simCacheWeight
      simp only [q', hne, ↓reduceIte]
      have hm_iff : (x, .multicastNs) ∈ q.nd.owedNs.erase (a, act) ↔ (x, .multicastNs) ∈ q.nd.owedNs :=
        List.mem_erase_of_ne (fun h => hne (congrArg Prod.fst h))
      have hu_iff : (x, .unicastNs) ∈ q.nd.owedNs.erase (a, act) ↔ (x, .unicastNs) ∈ q.nd.owedNs :=
        List.mem_erase_of_ne (fun h => hne (congrArg Prod.fst h))
      simp only [hm_iff, hu_iff]
      exact le_refl _
    · unfold simCacheWeight
      rcases hact_cas with ⟨rfl, en, hc, hr⟩ | ⟨rfl, en, hc, hr⟩
      · rw [hc]; dsimp only; rw [hr]
        have h1 : ¬ ((a, .multicastNs) ∈ q'.nd.owedNs ∨ (a, .unicastNs) ∈ q'.nd.owedNs) := by
          rintro (h | h) <;> exact hnot_in' _ h
        have h2 : (a, .multicastNs) ∈ q.nd.owedNs ∨ (a, .unicastNs) ∈ q.nd.owedNs := Or.inl hmem
        simp only [h1, ↓reduceIte, h2, q']
        omega
      · rw [hc]; dsimp only; rw [hr]
        have h1 : ¬ ((a, .multicastNs) ∈ q'.nd.owedNs ∨ (a, .unicastNs) ∈ q'.nd.owedNs) := by
          rintro (h | h) <;> exact hnot_in' _ h
        have h2 : (a, .multicastNs) ∈ q.nd.owedNs ∨ (a, .unicastNs) ∈ q.nd.owedNs := Or.inr hmem
        simp only [h1, ↓reduceIte, h2, q']
        omega
  have hna_eq : (q'.nd.owedNa.map (simNaWeight q')).sum = (q.nd.owedNa.map (simNaWeight q)).sum := rfl
  simp only [q', hna_eq] at hc_sub ⊢
  omega

/-- Priority 5a-0: send a DAD NS at `next_t` for a tentative address with `d.sent = 0`. -/
theorem sim_step_dadNs {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t next_t : Nat}
    (si : SimInv c dom rdom q cur_t) (hle : cur_t ≤ next_t) (hnod_next : ¬ q.nd.Overdue c next_t)
    {o : OwnAddress} (ho : o ∈ q.nd.own) {d : Dad} (hst : o.status = .tentative d) (hs0 : d.sent = 0)
    (hdue : max (match (q.nd.dadTimes o.address).getLast? with
      | none => q.nd.started o.address
      | some prev => prev + q.nd.vars.retransTimer) (q.nd.dadRetryAt o.address) ≤ next_t) :
    ∃ e q', _root_.Link.Calls.Step c q e q' ∧ q'.nd.routers = q.nd.routers ∧
      (_root_.Link.Calls.rfc c).Own e ∧
      (_root_.Link.Calls.rfc c).From next_t [e] ∧
      SimInv c dom rdom q' next_t ∧ simRank dom q' < simRank dom q := by
  have htest := si.test_of_mem ho hst
  have htent : q.nd.tentative o.address = true := by simp [_root_.Link.Calls.NdState.tentative, htest]
  obtain ⟨opts, ip, icmp, r, w, hsrc, hdst, heie⟩ := build_dadNs_encodes si.sender_wf htent
  let a := o.address
  let q' : _root_.Link.Calls.State :=
    { q.at next_t with nd := { q.nd.setTest a { d with sent := d.sent + 1 } with
      dadTimes := fun x => if x = a then q.nd.dadTimes x ++ [next_t] else q.nd.dadTimes x
      dadRefused := fun x => if x = a then none else q.nd.dadRefused x
      missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q (.dadNs next_t a opts ip icmp r w) q' :=
    ⟨Nat.le_trans si.clock_le hle, si.bareIp_false, si.ipv6_enabled, d, htest, by rw [si.transmits_one, hs0]; omega,
     hdue, hsrc, hdst, heie, false,
     by simp [_root_.Link.Calls.missedAt, si.missed_false, hnod_next], rfl⟩
  have hown_map : q'.nd.own.map (·.address) = q.nd.own.map (·.address) := by
    simp only [q', _root_.Link.Calls.NdState.setTest, List.map_map]
    congr 1; funext x; dsimp only [Function.comp_def]
    split
    · cases x.status <;> rfl
    · rfl
  have htest' : ∀ x, q'.nd.test x = if x = a then some { d with sent := d.sent + 1 } else q.nd.test x := by
    intro x
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      have hmem' : { o with status := .tentative { d with sent := d.sent + 1 } } ∈ q'.nd.own := by
        simp only [q', _root_.Link.Calls.NdState.setTest, List.mem_map]
        exact ⟨o, ho, by simp [a, hst]⟩
      have hnodup' : (q'.nd.own.map (·.address)).Nodup := by rw [hown_map]; exact si.own_nodup
      -- Direct findSome? on own'
      unfold _root_.Link.Calls.NdState.test
      have hfind : ∀ l : List OwnAddress, (l.map (·.address)).Nodup →
          ∀ y ∈ l, y.address = a → y.status = .tentative { d with sent := d.sent + 1 } →
          l.findSome? (fun u => if u.address = a then
            (match u.status with | .tentative d => some d | .assigned _ => none) else none) =
            some { d with sent := d.sent + 1 } := by
        intro l hl y hy hya hyst
        induction l with
        | nil => cases hy
        | cons z zs ih =>
          rw [List.map_cons, List.nodup_cons] at hl
          rcases List.mem_cons.mp hy with rfl | hzs
          · simp [hya, hyst]
          · have hne : z.address ≠ a := fun h => hl.1 (h ▸ hya ▸ List.mem_map.mpr ⟨y, hzs, rfl⟩)
            simp only [List.findSome?_cons, hne, ↓reduceIte]
            exact ih hl.2 hzs
      exact hfind q'.nd.own hnodup' _ hmem' rfl rfl
    · simp only [hxa, ↓reduceIte]
      unfold _root_.Link.Calls.NdState.test
      simp only [q', _root_.Link.Calls.NdState.setTest]
      have hfeq : ∀ l : List OwnAddress,
          (l.map fun u => if u.address = a then (match u.status with | .tentative _ => { u with status := .tentative { d with sent := d.sent + 1 } } | .assigned _ => u) else u).findSome?
            (fun u => if u.address = x then (match u.status with | .tentative d => some d | .assigned _ => none) else none) =
          l.findSome? (fun u => if u.address = x then (match u.status with | .tentative d => some d | .assigned _ => none) else none) := by
        intro l; induction l with
        | nil => rfl
        | cons z zs ih =>
          simp only [List.map_cons, List.findSome?_cons]
          by_cases hza : z.address = a
          · have hax : a ≠ x := fun h => hxa h.symm
            cases z.status <;> simp [hza, hax, ih]
          · simp only [hza, ↓reduceIte]
            split
            · cases z.status <;> simp [ih]
            · exact ih
      exact hfeq q.nd.own
  have hnod' : ¬ q'.nd.Overdue c next_t := by
    rintro ⟨-, ⟨x, d', htx, hcas⟩ | h2 | h3 | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
    · rw [htest'] at htx
      by_cases hxa : x = a
      · subst hxa; simp only [↓reduceIte, Option.some.injEq] at htx; subst htx
        rcases hcas with ⟨hlt1, -⟩ | ⟨-, hlt2⟩
        · dsimp only at hlt1; rw [si.transmits_one, hs0] at hlt1; omega
        · simp only [q', ↓reduceIte] at hlt2
          have hgl : (q.nd.dadTimes a ++ [next_t]).getLast? = some next_t := by simp
          rw [hgl] at hlt2
          simp only [Option.getD_some] at hlt2
          omega
      · simp only [hxa, ↓reduceIte] at htx
        exact hnod_next ⟨si.ipv6_enabled, Or.inl ⟨x, d', htx,
          by simpa [q', hxa, _root_.Link.Calls.NdState.setTest] using hcas⟩⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl h2)⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl h3))⟩
    · have hany0 : (q.nd.own.any fun u => u.address == s'.target && u.anycast) = true := by
        simp only [q', _root_.Link.Calls.NdState.setTest, List.any_map, List.any_eq_true] at hany' ⊢
        obtain ⟨u, hu, hm⟩ := hany'
        refine ⟨u, hu, ?_⟩
        dsimp only [Function.comp_def] at hm
        split at hm
        · cases hst0 : u.status <;> simp only [hst0] at hm <;> exact hm
        · exact hm
      exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs', hany0, hready', hlt'⟩)))⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  have hass' : ∀ x, q'.nd.assigned x = q.nd.assigned x := by
    intro x
    simp only [q', _root_.Link.Calls.NdState.assigned, _root_.Link.Calls.NdState.setTest, List.any_map]
    congr 1; funext u; dsimp only [Function.comp_def]
    split
    · cases hst0 : u.status <;> simp [hst0]
    · rfl
  have hsi' : SimInv c dom rdom q' next_t := by
    refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := by rw [hown_map]; exact si.own_nodup
        own_valid := fun u hu => by
          simp only [q', _root_.Link.Calls.NdState.setTest, List.mem_map] at hu
          obtain ⟨u0, hu0, rfl⟩ := hu
          have hv := si.own_valid u0 hu0
          split
          · cases hst0 : u0.status with
            | tentative _ => exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, fun b hb => by cases hb⟩
            | assigned _ => exact hv
          · exact hv
        dad_inv := fun u hu d' hst' => by
          simp only [q', _root_.Link.Calls.NdState.setTest, List.mem_map] at hu
          obtain ⟨u0, hu0, rfl⟩ := hu
          split at hst'
          · cases hst0 : u0.status with
            | tentative _ => simp only [hst0] at hst'; cases hst'; dsimp only; omega
            | assigned _ => simp only [hst0] at hst'; cases hst'
          · exact si.dad_inv u0 hu0 d' hst'
        cache_dom := si.cache_dom, cache_link := si.cache_link, sent_le := si.sent_le
        owedNs_nodup := si.owedNs_nodup, owedNs_uniq := si.owedNs_uniq, owedNs_inv := si.owedNs_inv
        owedNa_inv := fun s' hs' => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := si.owedNa_inv s' hs'
          exact ⟨Nat.le_trans h1 hle, by rw [hass']; exact h2, h3, h4, h5, h6, h7, h8⟩
        routers_dom := si.routers_dom }
  refine ⟨.dadNs next_t a opts ip icmp r w, q', hstep, rfl, ⟨rfl, rfl⟩,
    fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    hsi', ?_⟩
  unfold simRank
  have hown_lt : (q'.nd.own.map simOwnWeight).sum < (q.nd.own.map simOwnWeight).sum := by
    simp only [q', _root_.Link.Calls.NdState.setTest, List.map_map]
    have hnd : q.nd.own.Nodup := List.Nodup.of_map _ si.own_nodup
    have huniq : ∀ u ∈ q.nd.own, u ≠ o → u.address ≠ a := by
      intro u hu hne haddr
      obtain ⟨i1, hi1, hg1⟩ := List.getElem_of_mem hu
      obtain ⟨i2, hi2, hg2⟩ := List.getElem_of_mem ho
      have heq : (q.nd.own.map (·.address))[i1]'(by simpa using hi1) =
                 (q.nd.own.map (·.address))[i2]'(by simpa using hi2) := by
        simp [hg1, hg2, haddr, a]
      have hie := (List.Nodup.getElem_inj_iff si.own_nodup).mp heq
      subst hie; exact hne (by rw [← hg1, ← hg2])
    have hsub := list_sum_map_sub q.nd.own simOwnWeight
      (simOwnWeight ∘ fun u => if u.address = a then
        (match u.status with | .tentative _ => { u with status := .tentative { d with sent := d.sent + 1 } } | .assigned _ => u)
        else u) o 10 hnd ho
      (fun u hu hne => by
        simp only [Function.comp_def, huniq u hu hne, ↓reduceIte]; exact le_refl _)
      (by simp only [Function.comp_def, a, ↓reduceIte, hst, simOwnWeight, hs0]; omega)
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 10)) hsub
  have hc_eq : (dom.map (simCacheWeight q')).sum = (dom.map (simCacheWeight q)).sum := rfl
  have hna_eq : (q'.nd.owedNa.map (simNaWeight q')).sum = (q.nd.owedNa.map (simNaWeight q)).sum := rfl
  have hup_eq : q'.nd.owedUp.length = q.nd.owedUp.length := rfl
  rw [hup_eq, hc_eq, hna_eq]
  omega

/-- Priority 5a-1: finish DAD uniquely at `next_t` for a tentative address with `d.sent = 1`. -/
theorem sim_step_dadEnd {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t next_t : Nat}
    (si : SimInv c dom rdom q cur_t) (hle : cur_t ≤ next_t) (hnod_next : ¬ q.nd.Overdue c next_t)
    {o : OwnAddress} (ho : o ∈ q.nd.own) {d : Dad} (hst : o.status = .tentative d) (hs1 : d.sent = 1)
    (hdue : (q.nd.dadTimes o.address).getLast?.getD 0 + q.nd.vars.retransTimer ≤ next_t) :
    ∃ q', _root_.Link.Calls.Step c q (.dadEnd next_t o.address) q' ∧ q'.nd.routers = q.nd.routers ∧
      (_root_.Link.Calls.rfc c).Own (.dadEnd next_t o.address) ∧
      (_root_.Link.Calls.rfc c).From next_t [.dadEnd next_t o.address] ∧
      SimInv c dom rdom q' next_t ∧ simRank dom q' < simRank dom q := by
  have htest := si.test_of_mem ho hst
  let a := o.address
  let own' : List OwnAddress := q.nd.own.map fun u =>
    if u.address = a then { u with status := .assigned false } else u
  let reports : List StackBoundary.AddressReport := [.assigned a.toList]
  let n' : _root_.Link.Calls.NdState :=
    { q.nd with own := own', owedUp := _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp (reports.map _root_.Link.Calls.Up.report) }
  have hends : q.nd.Ends c a .unique n' := by
    refine ⟨own', reports, ⟨false, (fun h => by cases h), rfl, rfl⟩, ?_⟩
    simp [n', reports, si.ipv6_enabled]
  let q' : _root_.Link.Calls.State :=
    { q.at next_t with nd := { n' with dadFinished := n'.dadFinished ++ [next_t], missedDeadline := false } }
  have hdd : dadDone c.transmits q.nd.vars.retransTimer ((q.nd.dadTimes a).getLast?.getD 0) next_t d = .unique := by
    simp [dadDone, si.transmits_one, hs1, a, hdue]
  have hstep : _root_.Link.Calls.Step c q (.dadEnd next_t a) q' := by
    refine ⟨Nat.le_trans si.clock_le hle, d, htest, hdd, n', false, hends,
      by simp [_root_.Link.Calls.missedAt, si.missed_false, hnod_next], ?_⟩
    simp [q', n', si.missed_false]
  have hown_map : q'.nd.own.map (·.address) = q.nd.own.map (·.address) := by
    simp only [q', n', own', List.map_map]
    congr 1; funext u; dsimp only [Function.comp_def]; split <;> rfl
  have htest' : ∀ x, q'.nd.test x = if x = a then none else q.nd.test x := by
    intro x
    unfold _root_.Link.Calls.NdState.test
    simp only [q', n', own']
    have hfeq : ∀ l : List OwnAddress,
        (l.map fun u => if u.address = a then { u with status := .assigned false } else u).findSome?
          (fun u => if u.address = x then (match u.status with | .tentative d => some d | .assigned _ => none) else none) =
        if x = a then none else l.findSome?
          (fun u => if u.address = x then (match u.status with | .tentative d => some d | .assigned _ => none) else none) := by
      intro l; induction l with
      | nil => split <;> rfl
      | cons z zs ih =>
        simp only [List.map_cons, List.findSome?_cons]
        by_cases hxa : x = a
        · subst hxa
          simp only [↓reduceIte] at ih ⊢
          by_cases hza : z.address = a <;> simp [hza, ih]
        · simp only [hxa, ↓reduceIte] at ih ⊢
          by_cases hza : z.address = a
          · have hax : a ≠ x := fun h => hxa h.symm
            simp [hza, hax, ih]
          · simp only [hza, ↓reduceIte]
            split
            · cases z.status <;> simp [ih]
            · exact ih
    exact hfeq q.nd.own
  have hany_eq : ∀ t', (q'.nd.own.any fun u => u.address == t' && u.anycast) =
      (q.nd.own.any fun u => u.address == t' && u.anycast) := by
    intro t'
    simp only [q', n', own', List.any_map]
    congr 1; funext u; dsimp only [Function.comp_def]; split <;> rfl
  have hnod' : ¬ q'.nd.Overdue c next_t := by
    rintro ⟨-, ⟨x, d', htx, hcas⟩ | h2 | h3 | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
    · rw [htest'] at htx
      by_cases hxa : x = a
      · simp [hxa] at htx
      · simp only [hxa, ↓reduceIte] at htx
        exact hnod_next ⟨si.ipv6_enabled, Or.inl ⟨x, d', htx, hcas⟩⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl h2)⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl h3))⟩
    · rw [hany_eq] at hany'
      exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs', hany', hready', hlt'⟩)))⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  have hass_mono : ∀ x, q.nd.assigned x = true → q'.nd.assigned x = true := by
    intro x hx
    simp only [q', n', own', _root_.Link.Calls.NdState.assigned, List.any_map, List.any_eq_true] at hx ⊢
    obtain ⟨u, hu, hm⟩ := hx
    refine ⟨u, hu, ?_⟩
    dsimp only [Function.comp_def]
    simp only [Bool.and_eq_true, beq_iff_eq] at hm ⊢
    split
    · exact ⟨hm.1, rfl⟩
    · exact hm
  have hsi' : SimInv c dom rdom q' next_t := by
    refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := by rw [hown_map]; exact si.own_nodup
        own_valid := fun u hu => by
          simp only [q', n', own', List.mem_map] at hu
          obtain ⟨u0, hu0, rfl⟩ := hu
          have hv := si.own_valid u0 hu0
          split
          · exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, fun b hb => by cases hb; rfl⟩
          · exact hv
        dad_inv := fun u hu d' hst' => by
          simp only [q', n', own', List.mem_map] at hu
          obtain ⟨u0, hu0, rfl⟩ := hu
          split at hst'
          · cases hst'
          · exact si.dad_inv u0 hu0 d' hst'
        cache_dom := si.cache_dom, cache_link := si.cache_link, sent_le := si.sent_le
        owedNs_nodup := si.owedNs_nodup, owedNs_uniq := si.owedNs_uniq, owedNs_inv := si.owedNs_inv
        owedNa_inv := fun s' hs' => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := si.owedNa_inv s' hs'
          exact ⟨Nat.le_trans h1 hle, hass_mono _ h2, h3, h4, h5, h6, h7, h8⟩
        routers_dom := si.routers_dom }
  refine ⟨q', hstep, rfl, ⟨rfl, rfl⟩,
    fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    hsi', ?_⟩
  unfold simRank
  have hup_len : q'.nd.owedUp.length ≤ q.nd.owedUp.length + 1 := by
    simpa [q', n', reports] using
      _root_.Link.Calls.pushOwedUp_length_le_add c.maxOwedUp q.nd.owedUp (reports.map _root_.Link.Calls.Up.report)
  have hown_sub : (q'.nd.own.map simOwnWeight).sum + 20 ≤ (q.nd.own.map simOwnWeight).sum := by
    simp only [q', n', own', List.map_map]
    have hnd : q.nd.own.Nodup := List.Nodup.of_map _ si.own_nodup
    have huniq : ∀ u ∈ q.nd.own, u ≠ o → u.address ≠ a := by
      intro u hu hne haddr
      obtain ⟨i1, hi1, hg1⟩ := List.getElem_of_mem hu
      obtain ⟨i2, hi2, hg2⟩ := List.getElem_of_mem ho
      have heq : (q.nd.own.map (·.address))[i1]'(by simpa using hi1) =
                 (q.nd.own.map (·.address))[i2]'(by simpa using hi2) := by
        simp [hg1, hg2, haddr, a]
      have hie := (List.Nodup.getElem_inj_iff si.own_nodup).mp heq
      subst hie; exact hne (by rw [← hg1, ← hg2])
    exact list_sum_map_sub q.nd.own simOwnWeight
      (simOwnWeight ∘ fun u => if u.address = a then { u with status := .assigned false } else u)
      o 20 hnd ho
      (fun u hu hne => by simp only [Function.comp_def, huniq u hu hne, ↓reduceIte]; exact le_refl _)
      (by simp only [Function.comp_def, a, ↓reduceIte, hst, simOwnWeight, hs1]; omega)
  have hc_eq : (dom.map (simCacheWeight q')).sum = (dom.map (simCacheWeight q)).sum := rfl
  have hna_eq : (q'.nd.owedNa.map (simNaWeight q')).sum = (q.nd.owedNa.map (simNaWeight q)).sum := rfl
  rw [hc_eq, hna_eq]
  omega

/-- Priority 5b-delay: fire `.nud next_t a .delayTimeout` for a `Delay` cache entry. -/
theorem sim_step_delay {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t next_t : Nat}
    (si : SimInv c dom rdom q cur_t) (hle : cur_t ≤ next_t) (hnod_next : ¬ q.nd.Overdue c next_t)
    {a : Ip6} {en : Entry} (hc : q.nd.cache a = some en) (hr : en.reach = .delay)
    (hdue : q.nd.since a + delayFirstProbeTime ≤ next_t) :
    ∃ q', _root_.Link.Calls.Step c q (.nud next_t a .delayTimeout) q' ∧ q'.nd.routers = q.nd.routers ∧
      (_root_.Link.Calls.rfc c).Own (.nud next_t a .delayTimeout) ∧
      (_root_.Link.Calls.rfc c).From next_t [.nud next_t a .delayTimeout] ∧
      SimInv c dom rdom q' next_t ∧ simRank dom q' < simRank dom q := by
  have ha_dom : a ∈ dom := si.cache_dom a en hc (Or.inr (Or.inl hr))
  have hnot_in_ns : ∀ act, (a, act) ∉ q.nd.owedNs := by
    intro act hmem
    obtain ⟨-, -, hcas⟩ := si.owedNs_inv a act hmem
    rcases hcas with ⟨-, en', hc', hr'⟩ | ⟨-, en', hc', hr'⟩ <;>
      (rw [hc] at hc'; cases hc'; rw [hr] at hr'; cases hr')
  let r := nudStep (q.nd.cache a) .delayTimeout
  let n1 := (q.nd.setEntry next_t a r.1 false).act a r.2 c.resolutionOwedUp
  let q' : _root_.Link.Calls.State := { q.at next_t with nd := { n1 with missedDeadline := false } }
  have hr_eq : r = (some { en with reach := .probe }, [.unicastNs]) := by simp [r, hc, nudStep, hr]
  have happly : q.nd.applyNud c.resolutionOwedUp next_t a .delayTimeout = n1 := by
    have hf : (nudStep (q.nd.cache a) Event.delayTimeout).2.contains Action.addressUnreachable = false := by
      have hr' : nudStep (q.nd.cache a) Event.delayTimeout = r := rfl
      rw [hr', hr_eq]; rfl
    unfold _root_.Link.Calls.NdState.applyNud
    simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    all_goals rfl
  have hstep : _root_.Link.Calls.Step c q (.nud next_t a .delayTimeout) q' :=
    ⟨Nat.le_trans si.clock_le hle, Or.inr (Or.inl rfl), hdue, false,
     by simp [_root_.Link.Calls.missedAt, si.missed_false, hnod_next], by rw [happly]⟩
  have hcache' : ∀ x, q'.nd.cache x = if x = a then some { en with reach := .probe } else q.nd.cache x := by
    intro x; simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  have hsince' : ∀ x, q'.nd.since x = if x = a then next_t else q.nd.since x := by
    intro x; simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hc, hr]
  have hsent' : ∀ x, q'.nd.sent x = if x = a then 0 else q.nd.sent x := by
    intro x; simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hc, hr]
  have howedNs' : q'.nd.owedNs = q.nd.owedNs ++ [(a, .unicastNs)] := by
    have hfilt : (q.nd.owedNs.filter fun p =>
        if p.1 = a then (p.2 == .multicastNs && false) || (p.2 == .unicastNs && true) else true) = q.nd.owedNs := by
      apply List.filter_eq_self.mpr
      intro p hp
      have hne : p.1 ≠ a := fun h => hnot_in_ns p.2 (h ▸ hp)
      simp [hne]
    simpa [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] using
      congrArg (· ++ [(a, Action.unicastNs)]) hfilt
  have hnod' : ¬ q'.nd.Overdue c next_t := by
    rintro ⟨-, h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act, hxmem, hlt⟩ | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inl h1⟩
    · rw [hcache'] at hcx
      by_cases hxa : x = a
      · subst hxa; simp only [↓reduceIte, Option.some.injEq] at hcx; subst hcx
        rcases hcas with ⟨h1, -⟩ | ⟨-, -, hnu, -⟩
        · cases h1
        · exact hnu (by rw [howedNs']; simp)
      · simp only [hxa, ↓reduceIte] at hcx
        have hsi_x : q'.nd.since x = q.nd.since x := by rw [hsince']; simp [hxa]
        rcases hcas with ⟨h1, h2⟩ | ⟨h1, hnm, hnu, hlt⟩
        · rw [hsi_x] at h2
          exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en', hcx, Or.inl ⟨h1, h2⟩⟩)⟩
        · rw [hsi_x] at hlt; rw [howedNs'] at hnm hnu
          exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en', hcx, Or.inr ⟨h1,
            fun h => hnm (List.mem_append_left _ h), fun h => hnu (List.mem_append_left _ h), hlt⟩⟩)⟩
    · rw [howedNs', List.mem_append, List.mem_singleton] at hxmem
      rcases hxmem with hm | heq
      · have hne : x ≠ a := fun h => hnot_in_ns act (h ▸ hm)
        have hsi_x : q'.nd.since x = q.nd.since x := by rw [hsince']; simp [hne]
        rw [hsi_x] at hlt
        exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl ⟨x, act, hm, hlt⟩))⟩
      · cases heq
        have hsi_a : q'.nd.since a = next_t := by rw [hsince']; simp
        rw [hsi_a] at hlt; omega
    · have howedNa_eq : q'.nd.owedNa = q.nd.owedNa := by
        simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
      rw [howedNa_eq] at hs'
      have hready0 : isUnspecified s'.ip.src = true ∨ (q.nd.cache s'.ip.src).any (·.reach != .incomplete) = true := by
        rcases hready' with h1 | h2
        · exact Or.inl h1
        · rw [hcache'] at h2
          by_cases hxa : s'.ip.src = a
          · rw [hxa, hc]; right; simp [hr]
          · simp only [hxa, ↓reduceIte] at h2; exact Or.inr h2
      exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs', hany', hready0, hlt'⟩)))⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr (by
        simpa [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] using h5))))⟩
  have hsi' : SimInv c dom rdom q' next_t := by
    refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
        cache_dom := fun x en' hcx hr' => by
          rw [hcache'] at hcx
          by_cases hxa : x = a
          · subst hxa; exact ha_dom
          · simp only [hxa, ↓reduceIte] at hcx; exact si.cache_dom x en' hcx hr'
        cache_link := fun x en' hcx hne => by
          rw [hcache'] at hcx
          by_cases hxa : x = a
          · subst hxa; simp only [↓reduceIte, Option.some.injEq] at hcx; subst hcx
            exact si.cache_link x en hc (by rw [hr]; intro h; cases h)
          · simp only [hxa, ↓reduceIte] at hcx; exact si.cache_link x en' hcx hne
        sent_le := fun x en' hcx hr' => by
          rw [hcache'] at hcx; rw [hsent']
          by_cases hxa : x = a
          · simp [hxa]
          · simp only [hxa, ↓reduceIte] at hcx ⊢; exact si.sent_le x en' hcx hr'
        owedNs_nodup := by
          rw [howedNs', List.nodup_append]
          exact ⟨si.owedNs_nodup, List.nodup_singleton _, fun p hp p' hp' heq => by
            simp only [List.mem_singleton] at hp'; subst hp'; subst heq; exact hnot_in_ns .unicastNs hp⟩
        owedNs_uniq := fun x a₁ a₂ h1 h2 => by
          rw [howedNs', List.mem_append, List.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact si.owedNs_uniq x a₁ a₂ h1 h2
          · cases h2; exact absurd h1 (hnot_in_ns a₁)
          · cases h1; exact absurd h2 (hnot_in_ns a₂)
          · cases h1; cases h2; rfl
        owedNs_inv := fun x act hx => by
          rw [howedNs', List.mem_append, List.mem_singleton] at hx
          rcases hx with hm | heq
          · have hne : x ≠ a := fun h => hnot_in_ns act (h ▸ hm)
            obtain ⟨hd, hs, hcas⟩ := si.owedNs_inv x act hm
            refine ⟨hd, by rw [hsent']; simp [hne]; exact hs, ?_⟩
            rcases hcas with ⟨hact, en', hcx, hrx⟩ | ⟨hact, en', hcx, hrx⟩
            · exact Or.inl ⟨hact, en', by rw [hcache']; simp [hne]; exact hcx, hrx⟩
            · exact Or.inr ⟨hact, en', by rw [hcache']; simp [hne]; exact hcx, hrx⟩
          · cases heq
            exact ⟨ha_dom, by rw [hsent']; simp, Or.inr ⟨rfl, { en with reach := .probe }, by rw [hcache']; simp, rfl⟩⟩
        owedNa_inv := fun s' hs' => by
          have howedNa_eq : q'.nd.owedNa = q.nd.owedNa := by
            simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          rw [howedNa_eq] at hs'
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := si.owedNa_inv s' hs'
          exact ⟨Nat.le_trans h1 hle, h2, h3, h4, h5, h6, h7, h8⟩
        routers_dom := fun x d hx => by
          have hrt_eq : q'.nd.routers = q.nd.routers := by
            simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          rw [hrt_eq] at hx; exact si.routers_dom x d hx }
  refine ⟨q', hstep, by simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry], ⟨rfl, rfl⟩,
    fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    hsi', ?_⟩
  unfold simRank
  have hup_eq : q'.nd.owedUp.length = q.nd.owedUp.length := by
    simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  have hown_eq : (q'.nd.own.map simOwnWeight).sum = (q.nd.own.map simOwnWeight).sum := rfl
  have hc_sub : (dom.map (simCacheWeight q')).sum + 120 ≤ (dom.map (simCacheWeight q)).sum := by
    apply list_sum_map_sub dom (simCacheWeight q) (simCacheWeight q') a 120 si.dom_nodup ha_dom
    · intro x _ hne
      unfold simCacheWeight
      rw [hcache', hsent', howedNs']
      simp only [hne, ↓reduceIte, List.mem_append, List.mem_singleton, Prod.mk.injEq, false_and, or_false]
      exact le_refl _
    · unfold simCacheWeight
      rw [hcache', hsent', howedNs', hc]
      simp [hr]
  have hna_le : (q'.nd.owedNa.map (simNaWeight q')).sum ≤ (q.nd.owedNa.map (simNaWeight q)).sum := by
    have howedNa_eq : q'.nd.owedNa = q.nd.owedNa := by
      simp [q', n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    rw [howedNa_eq]
    apply list_sum_map_le
    intro s' _
    unfold simNaWeight
    rw [hcache']
    by_cases hxa : s'.ip.src = a
    · simp [hxa, hc]
    · simp [hxa]
  omega

/-- With room in `owedUp`, a retransmission timer applies its result and
restarts the entry's timer; whether it also records a failure cooldown is
left to the result. -/
theorem applyNud_retrans_room (n : _root_.Link.Calls.NdState) (cap : Option Nat) (t : Nat)
    (a : Ip6) (k : Nat) (hcap : cap.any (· ≤ n.owedUp.length) = false) :
    n.applyNud cap t a (.retransTimeout k) =
      { ((n.setEntry t a (nudStep (n.cache a) (.retransTimeout k)).1 false).act a
            (nudStep (n.cache a) (.retransTimeout k)).2 cap) with
        since := fun x => if x = a then t else
          ((n.setEntry t a (nudStep (n.cache a) (.retransTimeout k)).1 false).act a
            (nudStep (n.cache a) (.retransTimeout k)).2 cap).since x
        failedUntil := (n.applyNud cap t a (.retransTimeout k)).failedUntil } := by
  unfold _root_.Link.Calls.NdState.applyNud
  simp only [hcap, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  cases (nudStep (n.cache a) (.retransTimeout k)).2.contains .addressUnreachable <;> rfl

/-- Priority 5b-retrans: fire `.nud next_t a (.retransTimeout (q.nd.sent a))` for an `Incomplete` or `Probe` cache entry. -/
theorem sim_step_retrans {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t next_t : Nat}
    (si : SimInv c dom rdom q cur_t) (hle : cur_t ≤ next_t) (hnod_next : ¬ q.nd.Overdue c next_t)
    (hno_ready : ∀ s' ∈ q.nd.owedNa, (q.nd.cache s'.ip.src).any (·.reach != .incomplete) = false)
    {a : Ip6} {en : Entry} (hc : q.nd.cache a = some en)
    (hr : en.reach = .incomplete ∨ en.reach = .probe)
    (hnm : (a, .multicastNs) ∉ q.nd.owedNs) (hnu : (a, .unicastNs) ∉ q.nd.owedNs)
    (hdue : q.nd.since a + q.nd.vars.retransTimer ≤ next_t)
    (hcap : c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length) = false) :
    ∃ q', _root_.Link.Calls.Step c q (.nud next_t a (.retransTimeout (q.nd.sent a))) q' ∧ q'.nd.routers = q.nd.routers ∧
      (_root_.Link.Calls.rfc c).Own (.nud next_t a (.retransTimeout (q.nd.sent a))) ∧
      (_root_.Link.Calls.rfc c).From next_t [.nud next_t a (.retransTimeout (q.nd.sent a))] ∧
      SimInv c dom rdom q' next_t ∧ simRank dom q' < simRank dom q := by
  have ha_dom : a ∈ dom := si.cache_dom a en hc (by rcases hr with h | h <;> simp [h])
  have hsent_le3 : q.nd.sent a ≤ 3 := si.sent_le a en hc hr
  have hnot_in_ns : ∀ act, (a, act) ∉ q.nd.owedNs := by
    intro act hmem
    obtain ⟨-, -, hcas⟩ := si.owedNs_inv a act hmem
    rcases hcas with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hnm hmem
    · exact hnu hmem
  let ev : Event := .retransTimeout (q.nd.sent a)
  let r := nudStep (q.nd.cache a) ev
  let n1 := (q.nd.setEntry next_t a r.1 false).act a r.2 c.resolutionOwedUp
  let n2 := { n1 with since := fun x => if x = a then next_t else n1.since x }
  let q' : _root_.Link.Calls.State := { q.at next_t with nd := { n2 with missedDeadline := false } }
  -- the step's state: `q'` with the failure cooldown the timer records
  let qf : _root_.Link.Calls.State :=
    { q' with nd := { q'.nd with failedUntil := (q.nd.applyNud c.resolutionOwedUp next_t a ev).failedUntil } }
  have happly : q.nd.applyNud c.resolutionOwedUp next_t a ev =
      { n2 with failedUntil := (q.nd.applyNud c.resolutionOwedUp next_t a ev).failedUntil } :=
    applyNud_retrans_room q.nd c.resolutionOwedUp next_t a (q.nd.sent a) hcap
  have hstep : _root_.Link.Calls.Step c q (.nud next_t a ev) qf :=
    ⟨Nat.le_trans si.clock_le hle, Or.inr (Or.inr ⟨rfl, by rw [hc]; rcases hr with h | h <;> simp [h], hnm, hnu⟩), hdue, false,
     by simp [_root_.Link.Calls.missedAt, si.missed_false, hnod_next], by rw [happly]⟩
  by_cases hlt3 : q.nd.sent a < 3
  · -- Subcase 1: sent a < 3 -> keep entry, add owedNs
    let act : Action := match en.reach with | .incomplete => .multicastNs | _ => .unicastNs
    have hr_eq : r = (some en, [act]) := by
      rcases hr with h | h <;> simp [r, ev, hc, nudStep, h, act, maxMulticastSolicit, maxUnicastSolicit, hlt3]
    have hcache' : ∀ x, q'.nd.cache x = q.nd.cache x := by
      intro x
      simp only [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
      split
      · rename_i hxa; subst hxa; exact hc.symm
      · rfl
    have hsince' : ∀ x, q'.nd.since x = if x = a then next_t else q.nd.since x := by
      intro x
      by_cases hxa : x = a
      · simp [q', n2, hxa]
      · simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa]
    have hsent' : ∀ x, q'.nd.sent x = q.nd.sent x := by
      intro x
      simp only [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hc]
      simp
    have hact_is : (act == .multicastNs || act == .unicastNs) = true := by
      rcases hr with h | h <;> simp [act, h]
    have hact_ne_u : Action.addressUnreachable ≠ act := by
      rcases hr with h | h <;> simp [act, h]
    have hact_ne_r : Action.removeRouter ≠ act := by
      rcases hr with h | h <;> simp [act, h]
    have howedNa_eq1 : q'.nd.owedNa = q.nd.owedNa := by
      simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hact_ne_u]
    have hrouters_eq1 : q'.nd.routers = q.nd.routers := by
      simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hact_ne_r]
    have howedUp_eq1 : q'.nd.owedUp = q.nd.owedUp := by
      simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hact_ne_u]
    have howedNs' : q'.nd.owedNs = q.nd.owedNs ++ [(a, act)] := by
      have hfilt : (q.nd.owedNs.filter fun p =>
          if p.1 = a then (p.2 == .multicastNs && (some en).any (·.reach == .incomplete)) ||
            (p.2 == .unicastNs && (some en).any (·.reach == .probe)) else true) = q.nd.owedNs := by
        apply List.filter_eq_self.mpr
        intro p hp
        have hne : p.1 ≠ a := fun h => hnot_in_ns p.2 (h ▸ hp)
        simp [hne]
      simp only [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        hfilt, List.filter_cons, hact_is, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil]
    have hnod' : ¬ q'.nd.Overdue c next_t := by
      rintro ⟨-, h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hxmem, hlt⟩ | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
      · exact hnod_next ⟨si.ipv6_enabled, Or.inl h1⟩
      · rw [hcache'] at hcx
        by_cases hxa : x = a
        · subst hxa
          rcases hcas with ⟨h1, -⟩ | ⟨-, -, -, hlt⟩
          · rw [hc] at hcx; cases hcx; rcases hr with h | h <;> (rw [h] at h1; cases h1)
          · rw [hsince'] at hlt; simp at hlt; omega
        · have hsi_x : q'.nd.since x = q.nd.since x := by rw [hsince']; simp [hxa]
          rcases hcas with ⟨h1, h2⟩ | ⟨h1, hnm', hnu', hlt⟩
          · rw [hsi_x] at h2
            exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en', hcx, Or.inl ⟨h1, h2⟩⟩)⟩
          · rw [hsi_x] at hlt; rw [howedNs'] at hnm' hnu'
            exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en', hcx, Or.inr ⟨h1,
              fun h => hnm' (List.mem_append_left _ h), fun h => hnu' (List.mem_append_left _ h), hlt⟩⟩)⟩
      · rw [howedNs', List.mem_append, List.mem_singleton] at hxmem
        rcases hxmem with hm | heq
        · have hne : x ≠ a := fun h => hnot_in_ns act' (h ▸ hm)
          have hsi_x : q'.nd.since x = q.nd.since x := by rw [hsince']; simp [hne]
          rw [hsi_x] at hlt
          exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl ⟨x, act', hm, hlt⟩))⟩
        · cases heq
          have hsi_a : q'.nd.since a = next_t := by rw [hsince']; simp
          rw [hsi_a] at hlt; omega
      · rw [howedNa_eq1] at hs'
        have hready0 : isUnspecified s'.ip.src = true ∨ (q.nd.cache s'.ip.src).any (·.reach != .incomplete) = true := by
          simpa [hcache'] using hready'
        exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs', hany', hready0, hlt'⟩)))⟩
      · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr (by rw [hrouters_eq1] at h5; exact h5))))⟩
    have hsi' : SimInv c dom rdom q' next_t := by
      refine
        { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
          arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
          ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
          transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
          own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
          cache_dom := fun x en' hcx => si.cache_dom x en' (by rwa [hcache'] at hcx)
          cache_link := fun x en' hcx => si.cache_link x en' (by rwa [hcache'] at hcx)
          sent_le := fun x en' hcx => by rw [hsent']; exact si.sent_le x en' (by rwa [hcache'] at hcx)
          owedNs_nodup := by
            rw [howedNs', List.nodup_append]
            exact ⟨si.owedNs_nodup, List.nodup_singleton _, fun p hp p' hp' heq => by
              simp only [List.mem_singleton] at hp'; subst hp'; subst heq; exact hnot_in_ns act hp⟩
          owedNs_uniq := fun x a₁ a₂ h1 h2 => by
            rw [howedNs', List.mem_append, List.mem_singleton] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact si.owedNs_uniq x a₁ a₂ h1 h2
            · cases h2; exact absurd h1 (hnot_in_ns a₁)
            · cases h1; exact absurd h2 (hnot_in_ns a₂)
            · cases h1; cases h2; rfl
          owedNs_inv := fun x act' hx => by
            rw [howedNs', List.mem_append, List.mem_singleton] at hx
            rcases hx with hm | heq
            · obtain ⟨hd, hs, hcas⟩ := si.owedNs_inv x act' hm
              refine ⟨hd, by rw [hsent']; exact hs, ?_⟩
              rcases hcas with ⟨hact, en', hcx, hrx⟩ | ⟨hact, en', hcx, hrx⟩
              · exact Or.inl ⟨hact, en', by rw [hcache']; exact hcx, hrx⟩
              · exact Or.inr ⟨hact, en', by rw [hcache']; exact hcx, hrx⟩
            · cases heq
              refine ⟨ha_dom, by rw [hsent']; exact hlt3, ?_⟩
              rcases hr with h | h
              · exact Or.inl ⟨by simp [act, h], en, by rw [hcache']; exact hc, h⟩
              · exact Or.inr ⟨by simp [act, h], en, by rw [hcache']; exact hc, h⟩
          owedNa_inv := fun s' hs' => by
            rw [howedNa_eq1] at hs'
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := si.owedNa_inv s' hs'
            exact ⟨Nat.le_trans h1 hle, h2, h3, h4, h5, h6, h7, h8⟩
          routers_dom := fun x d hx => by
            rw [hrouters_eq1] at hx; exact si.routers_dom x d hx }
    refine ⟨qf, hstep, hrouters_eq1, ⟨rfl, rfl⟩,
      fun e he t' ht => by
        simp only [List.mem_singleton] at he; subst he
        simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
      hsi'.with_failedUntil _, ?_⟩
    show simRank dom q' < simRank dom q
    unfold simRank
    have hup_eq : q'.nd.owedUp.length = q.nd.owedUp.length := by rw [howedUp_eq1]
    have hown_eq : (q'.nd.own.map simOwnWeight).sum = (q.nd.own.map simOwnWeight).sum := rfl
    have hc_sub : (dom.map (simCacheWeight q')).sum + 10 ≤ (dom.map (simCacheWeight q)).sum := by
      apply list_sum_map_sub dom (simCacheWeight q) (simCacheWeight q') a 10 si.dom_nodup ha_dom
      · intro x _ hne
        unfold simCacheWeight
        rw [hcache', hsent', howedNs']
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, hne, false_and, or_false]
        exact le_refl _
      · unfold simCacheWeight
        rw [hcache', hsent', howedNs', hc]
        have hnot0 : ¬ ((a, .multicastNs) ∈ q.nd.owedNs ∨ (a, .unicastNs) ∈ q.nd.owedNs) := by
          rintro (h | h)
          · exact hnm h
          · exact hnu h
        rcases hr with h | h <;> simp [h, act, hnot0]
    have hna_eq : (q'.nd.owedNa.map (simNaWeight q')).sum = (q.nd.owedNa.map (simNaWeight q)).sum := by
      have h2 : simNaWeight q' = simNaWeight q := by funext s'; simp [simNaWeight, hcache']
      rw [howedNa_eq1, h2]
    omega
  · -- Subcase 2: sent a = 3 -> delete entry (and for incomplete, emit unreachable & drop owedNa waiting on a)
    have hsent3 : q.nd.sent a = 3 := by omega
    let acts : List Action := match en.reach with | .incomplete => [.addressUnreachable] | _ => []
    have hr_eq : r = (none, acts) := by
      rcases hr with h | h <;> simp [r, ev, hc, nudStep, h, acts, maxMulticastSolicit, maxUnicastSolicit, hsent3]
    have hcache' : ∀ x, q'.nd.cache x = if x = a then none else q.nd.cache x := by
      intro x; simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    have hsince' : ∀ x, q'.nd.since x = if x = a then next_t else q.nd.since x := by
      intro x
      by_cases hxa : x = a
      · simp [q', n2, hxa]
      · simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa]
    have hsent' : ∀ x, q'.nd.sent x = if x = a then 0 else q.nd.sent x := by
      intro x
      simp only [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hc]
      by_cases hxa : x = a <;> simp [hxa]
    have howedNs' : q'.nd.owedNs = q.nd.owedNs := by
      have hfilt : (q.nd.owedNs.filter fun p =>
          if p.1 = a then (p.2 == .multicastNs && false) || (p.2 == .unicastNs && false) else true) = q.nd.owedNs := by
        apply List.filter_eq_self.mpr
        intro p hp
        have hne : p.1 ≠ a := fun h => hnot_in_ns p.2 (h ▸ hp)
        simp [hne]
      have hacts_filt : (acts.filter fun x => x == .multicastNs || x == .unicastNs) = [] := by
        rcases hr with h | h <;> simp [acts, h]
      simpa [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hacts_filt] using hfilt
    have hacts_not_rem : Action.removeRouter ∉ acts := by
      rcases hr with h | h <;> simp [acts, h]
    have hna_sub_mem : ∀ s' ∈ q'.nd.owedNa, s' ∈ q.nd.owedNa := by
      intro s' hs'
      simp only [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act] at hs'
      split at hs'
      · exact (List.mem_filter.mp hs').1
      · exact hs'
    have hnod' : ¬ q'.nd.Overdue c next_t := by
      rintro ⟨-, h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hxmem, hlt⟩ | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
      · exact hnod_next ⟨si.ipv6_enabled, Or.inl h1⟩
      · rw [hcache'] at hcx
        by_cases hxa : x = a
        · simp [hxa] at hcx
        · simp only [hxa, ↓reduceIte] at hcx
          have hsi_x : q'.nd.since x = q.nd.since x := by rw [hsince']; simp [hxa]
          rw [howedNs'] at hcas
          rcases hcas with ⟨h1, h2⟩ | ⟨h1, hnm', hnu', hlt⟩
          · rw [hsi_x] at h2
            exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en', hcx, Or.inl ⟨h1, h2⟩⟩)⟩
          · rw [hsi_x] at hlt
            exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en', hcx, Or.inr ⟨h1, hnm', hnu', hlt⟩⟩)⟩
      · rw [howedNs'] at hxmem
        have hne : x ≠ a := fun h => hnot_in_ns act' (h ▸ hxmem)
        have hsi_x : q'.nd.since x = q.nd.since x := by rw [hsince']; simp [hne]
        rw [hsi_x] at hlt
        exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl ⟨x, act', hxmem, hlt⟩))⟩
      · have hs0 := hna_sub_mem s' hs'
        have hready0 : isUnspecified s'.ip.src = true ∨ (q.nd.cache s'.ip.src).any (·.reach != .incomplete) = true := by
          rcases hready' with h1 | h2
          · exact Or.inl h1
          · rw [hcache'] at h2
            by_cases hxa : s'.ip.src = a
            · simp [hxa] at h2
            · simp only [hxa, ↓reduceIte] at h2; exact Or.inr h2
        exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs0, hany', hready0, hlt'⟩)))⟩
      · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr (by
        simpa [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hacts_not_rem] using h5))))⟩
    have hsi' : SimInv c dom rdom q' next_t := by
      refine
        { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
          arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
          ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
          transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
          own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
          cache_dom := fun x en' hcx hr' => by
            rw [hcache'] at hcx
            by_cases hxa : x = a
            · simp [hxa] at hcx
            · simp only [hxa, ↓reduceIte] at hcx; exact si.cache_dom x en' hcx hr'
          cache_link := fun x en' hcx hne => by
            rw [hcache'] at hcx
            by_cases hxa : x = a
            · simp [hxa] at hcx
            · simp only [hxa, ↓reduceIte] at hcx; exact si.cache_link x en' hcx hne
          sent_le := fun x en' hcx hr' => by
            rw [hcache'] at hcx
            by_cases hxa : x = a
            · simp [hxa] at hcx
            · simp only [hxa, ↓reduceIte] at hcx
              rw [hsent']; simp only [hxa, ↓reduceIte]; exact si.sent_le x en' hcx hr'
          owedNs_nodup := by rw [howedNs']; exact si.owedNs_nodup
          owedNs_uniq := by rw [howedNs']; exact si.owedNs_uniq
          owedNs_inv := fun x act' hx => by
            rw [howedNs'] at hx
            have hne : x ≠ a := fun h => hnot_in_ns act' (h ▸ hx)
            obtain ⟨hd, hs, hcas⟩ := si.owedNs_inv x act' hx
            refine ⟨hd, by rw [hsent']; simp [hne]; exact hs, ?_⟩
            rcases hcas with ⟨hact, en', hcx, hrx⟩ | ⟨hact, en', hcx, hrx⟩
            · exact Or.inl ⟨hact, en', by rw [hcache']; simp [hne]; exact hcx, hrx⟩
            · exact Or.inr ⟨hact, en', by rw [hcache']; simp [hne]; exact hcx, hrx⟩
          owedNa_inv := fun s' hs' => by
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := si.owedNa_inv s' (hna_sub_mem s' hs')
            exact ⟨Nat.le_trans h1 hle, h2, h3, h4, h5, h6, h7, h8⟩
          routers_dom := fun x d hx => by
            have hr_eq' : q'.nd.routers = q.nd.routers := by
              simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hacts_not_rem]
            rw [hr_eq'] at hx; exact si.routers_dom x d hx }
    refine ⟨qf, hstep, (show q'.nd.routers = q.nd.routers by
        simp [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hacts_not_rem]), ⟨rfl, rfl⟩,
      fun e he t' ht => by
        simp only [List.mem_singleton] at he; subst he
        simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
      hsi'.with_failedUntil _, ?_⟩
    show simRank dom q' < simRank dom q
    unfold simRank
    have hup_le : q'.nd.owedUp.length ≤ q.nd.owedUp.length + 1 := by
      simp only [q', n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
      exact Nat.le_trans (_root_.Link.Calls.pushOwedUp_length_le_add _ _ _) (by split <;> simp)
    have hown_eq : (q'.nd.own.map simOwnWeight).sum = (q.nd.own.map simOwnWeight).sum := rfl
    have hc_sub : (dom.map (simCacheWeight q')).sum + 30 ≤ (dom.map (simCacheWeight q)).sum := by
      apply list_sum_map_sub dom (simCacheWeight q) (simCacheWeight q') a 30 si.dom_nodup ha_dom
      · intro x _ hne
        unfold simCacheWeight
        rw [hcache', hsent', howedNs']
        simp only [hne, ↓reduceIte]
        exact le_refl _
      · unfold simCacheWeight
        rw [hcache', hc]
        have hnot0 : ¬ ((a, .multicastNs) ∈ q.nd.owedNs ∨ (a, .unicastNs) ∈ q.nd.owedNs) := by
          rintro (h | h)
          · exact hnm h
          · exact hnu h
        rcases hr with h | h <;> simp [h, hnot0, hsent3]
    have hna_le : (q'.nd.owedNa.map (simNaWeight q')).sum ≤ (q.nd.owedNa.map (simNaWeight q)).sum := by
      rcases hr with h | h
      · -- Incomplete: acts = [.addressUnreachable], so every s' with s'.ip.src = a and !isUnspecified is filtered out!
        have hna_eq : q'.nd.owedNa = q.nd.owedNa.filter (fun s => !(s.ip.src == a && !isUnspecified s.ip.src)) := by
          simp [q', n2, n1, hr_eq, acts, h, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
        rw [hna_eq]
        have hfilt_le : ∀ l : List _root_.Link.Calls.Solicited,
            ((l.filter (fun s => !(s.ip.src == a && !isUnspecified s.ip.src))).map (simNaWeight q')).sum ≤
            (l.map (simNaWeight q)).sum := by
          intro l; induction l with
          | nil => simp
          | cons s' rest ih =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            split
            · rename_i hkeep
              simp only [List.map_cons, List.sum_cons]
              have hle1 : simNaWeight q' s' ≤ simNaWeight q s' := by
                unfold simNaWeight
                rw [hcache']
                by_cases hxa : s'.ip.src = a
                · by_cases hu : isUnspecified s'.ip.src = false
                  · simp only [hxa, beq_self_eq_true, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false'] at hkeep
                    rw [hxa] at hu; rw [hu] at hkeep; cases hkeep
                  · simp [hu]
                · simp [hxa]
              omega
            · omega
        exact hfilt_le q.nd.owedNa
      · -- Probe: acts = [], and by hno_ready no s' ∈ owedNa has s'.ip.src = a!
        have hna_eq : q'.nd.owedNa = q.nd.owedNa := by
          simp [q', n2, n1, hr_eq, acts, h, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
        rw [hna_eq]
        apply list_sum_map_le
        intro s' hs'
        have hne : s'.ip.src ≠ a := by
          intro heq
          have hnr := hno_ready s' hs'
          rw [heq, hc] at hnr
          simp [h] at hnr
        unfold simNaWeight
        rw [hcache']
        simp [hne]
    omega

/-- Priority 5c: send an owed Neighbor Solicitation at `next_t`. -/
theorem sim_step_ns {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t next_t : Nat}
    (si : SimInv c dom rdom q cur_t) (hle : cur_t ≤ next_t) (hnod_next : ¬ q.nd.Overdue c next_t)
    {a : Ip6} {act : Action} (hmem : (a, act) ∈ q.nd.owedNs)
    {src : Ip6} (hsrc : q.nd.assigned src = true)
    (hdue : max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + q.nd.vars.retransTimer ≤ next_t) :
    ∃ e q', _root_.Link.Calls.Step c q e q' ∧ q'.nd.routers = q.nd.routers ∧
      (_root_.Link.Calls.rfc c).Own e ∧
      (_root_.Link.Calls.rfc c).From next_t [e] ∧
      SimInv c dom rdom q' next_t ∧ simRank dom q' < simRank dom q := by
  obtain ⟨ha_dom, hsent_lt, hact_cas⟩ := si.owedNs_inv a act hmem
  obtain ⟨ha_unspec, ha_loop, ha_mcast⟩ := si.dom_valid a ha_dom
  have hwf := si.sender_wf
  have henc_ex : ∃ opts ip icmp r w,
      _root_.Link.Calls.NsAddressed q.nd a act ip r ∧
      EncodesInEthernet (q.nd.sender c) .none (.ns a) opts ip icmp r w := by
    rcases hact_cas with ⟨rfl, en, hc, hr⟩ | ⟨rfl, en, hc, hr⟩
    · obtain ⟨opts, ip, icmp, r, w, h1, h2, heie⟩ :=
        build_ns_multicast_encodes hwf hsrc ha_unspec ha_loop ha_mcast
      refine ⟨opts, ip, icmp, r, w, ⟨⟨src, by rw [h1]; exact hsrc, fun _ => h1⟩, h2⟩, heie⟩
    · obtain ⟨m, hm⟩ := si.cache_link a en hc (by rw [hr]; intro h; cases h)
      obtain ⟨opts, ip, icmp, r, w, h1, h2, h3, heie⟩ :=
        build_ns_unicast_encodes hwf (dstMac := m) hsrc ha_unspec ha_loop ha_mcast
      refine ⟨opts, ip, icmp, r, w, ⟨⟨src, by rw [h1]; exact hsrc, fun _ => h1⟩, h2, en, m, hc, hm, h3⟩, heie⟩
  obtain ⟨opts, ip, icmp, r, w, haddr, heie⟩ := henc_ex
  have hspacing : NsSpacing q.nd.vars.retransTimer ((q.nd.nsTimes a).getLast?.toList ++ [next_t]) := by
    cases hgl : (q.nd.nsTimes a).getLast? with
    | none => simp [NsSpacing]
    | some prev =>
      have hple : prev = (q.nd.nsTimes a).getLast?.getD 0 := by rw [hgl]; rfl
      have h1 : prev + q.nd.vars.retransTimer ≤ max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + q.nd.vars.retransTimer :=
        Nat.add_le_add_right (hple ▸ le_max_left _ _) _
      simp only [Option.toList_some, List.cons_append, List.nil_append, NsSpacing, List.pairwise_cons,
        List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
      exact ⟨Nat.le_trans h1 hdue, fun _ h => by cases h⟩
  let q' : _root_.Link.Calls.State :=
    { q.at next_t with nd := { q.nd with
      owedNs := q.nd.owedNs.erase (a, act)
      nsTimes := fun x => if x = a then q.nd.nsTimes x ++ [next_t] else q.nd.nsTimes x
      sent := fun x => if x = a then q.nd.sent x + 1 else q.nd.sent x
      since := fun x => if x = a then next_t else q.nd.since x
      missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q (.ns next_t a act opts ip icmp r w) q' :=
    ⟨Nat.le_trans si.clock_le hle, si.bareIp_false, si.ipv6_enabled, hmem, haddr, hspacing, heie, false,
     by simp [_root_.Link.Calls.missedAt, si.missed_false, hnod_next], rfl⟩
  have hnot_in' : ∀ act', (a, act') ∉ q'.nd.owedNs := by
    intro act' h
    have hmem0 := List.mem_of_mem_erase h
    have heq := si.owedNs_uniq a act' act hmem0 hmem
    subst heq
    exact (List.Nodup.not_mem_erase si.owedNs_nodup) h
  have hnod' : ¬ q'.nd.Overdue c next_t := by
    rintro ⟨-, h1 | ⟨x, en, hcx, hcase⟩ | ⟨x, act', hxmem, hlt⟩ | h4⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inl h1⟩
    · by_cases hxa : x = a
      · subst hxa
        rcases hcase with ⟨hr, -⟩ | ⟨-, -, -, hlt⟩
        · rcases hact_cas with ⟨-, en', hc', hr'⟩ | ⟨-, en', hc', hr'⟩ <;>
            (rw [hc'] at hcx; cases hcx; rw [hr'] at hr; cases hr)
        · simp [q'] at hlt; omega
      · simp only [q', hxa, ↓reduceIte] at hcase
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, hnm, hnu, hlt⟩
        · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en, hcx, Or.inl ⟨h1, h2⟩⟩)⟩
        · have hnm0 : (x, .multicastNs) ∉ q.nd.owedNs := fun h =>
            hnm ((List.mem_erase_of_ne (fun he => hxa (congrArg Prod.fst he))).mpr h)
          have hnu0 : (x, .unicastNs) ∉ q.nd.owedNs := fun h =>
            hnu ((List.mem_erase_of_ne (fun he => hxa (congrArg Prod.fst he))).mpr h)
          exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en, hcx, Or.inr ⟨h1, hnm0, hnu0, hlt⟩⟩)⟩
    · have hne : x ≠ a := fun h => hnot_in' act' (h ▸ hxmem)
      simp only [q', hne, ↓reduceIte] at hlt
      exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl ⟨x, act', List.mem_of_mem_erase hxmem, hlt⟩))⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr h4))⟩
  have hsi' : SimInv c dom rdom q' next_t := by
    refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
        cache_dom := si.cache_dom, cache_link := si.cache_link
        sent_le := fun x en hcx hr => by
          dsimp only [q']
          by_cases hxa : x = a
          · subst hxa; simp only [↓reduceIte]; omega
          · simp only [hxa, ↓reduceIte]; exact si.sent_le x en hcx hr
        owedNs_nodup := si.owedNs_nodup.erase _
        owedNs_uniq := fun x a₁ a₂ h1 h2 =>
          si.owedNs_uniq x a₁ a₂ (List.mem_of_mem_erase h1) (List.mem_of_mem_erase h2)
        owedNs_inv := fun x act' hx => by
          have hne : x ≠ a := fun h => hnot_in' act' (h ▸ hx)
          obtain ⟨hd, hs, hcas⟩ := si.owedNs_inv x act' (List.mem_of_mem_erase hx)
          exact ⟨hd, by simp [q', hne, hs], hcas⟩
        owedNa_inv := fun s' hs' => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := si.owedNa_inv s' hs'
          exact ⟨Nat.le_trans h1 hle, h2, h3, h4, h5, h6, h7, h8⟩
        routers_dom := si.routers_dom }
  refine ⟨.ns next_t a act opts ip icmp r w, q', hstep, rfl, ⟨rfl, rfl⟩,
    fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    hsi', ?_⟩
  unfold simRank
  have hc_sub : (dom.map (simCacheWeight q')).sum + 10 ≤ (dom.map (simCacheWeight q)).sum := by
    apply list_sum_map_sub dom (simCacheWeight q) (simCacheWeight q') a 10 si.dom_nodup ha_dom
    · intro x _ hne
      unfold simCacheWeight
      simp only [q', hne, ↓reduceIte]
      have hm_iff : (x, .multicastNs) ∈ q.nd.owedNs.erase (a, act) ↔ (x, .multicastNs) ∈ q.nd.owedNs :=
        List.mem_erase_of_ne (fun h => hne (congrArg Prod.fst h))
      have hu_iff : (x, .unicastNs) ∈ q.nd.owedNs.erase (a, act) ↔ (x, .unicastNs) ∈ q.nd.owedNs :=
        List.mem_erase_of_ne (fun h => hne (congrArg Prod.fst h))
      simp only [hm_iff, hu_iff]
      exact le_refl _
    · unfold simCacheWeight
      rcases hact_cas with ⟨rfl, en, hc, hr⟩ | ⟨rfl, en, hc, hr⟩
      · rw [hc]; dsimp only; rw [hr]
        have h1 : ¬ ((a, .multicastNs) ∈ q'.nd.owedNs ∨ (a, .unicastNs) ∈ q'.nd.owedNs) := by
          rintro (h | h) <;> exact hnot_in' _ h
        have h2 : (a, .multicastNs) ∈ q.nd.owedNs ∨ (a, .unicastNs) ∈ q.nd.owedNs := Or.inl hmem
        simp only [h1, ↓reduceIte, h2, q']
        omega
      · rw [hc]; dsimp only; rw [hr]
        have h1 : ¬ ((a, .multicastNs) ∈ q'.nd.owedNs ∨ (a, .unicastNs) ∈ q'.nd.owedNs) := by
          rintro (h | h) <;> exact hnot_in' _ h
        have h2 : (a, .multicastNs) ∈ q.nd.owedNs ∨ (a, .unicastNs) ∈ q.nd.owedNs := Or.inr hmem
        simp only [h1, ↓reduceIte, h2, q']
        omega
  have hna_eq : (q'.nd.owedNa.map (simNaWeight q')).sum = (q.nd.owedNa.map (simNaWeight q)).sum := rfl
  simp only [q', hna_eq] at hc_sub ⊢
  omega

/-- Finish from a quiescent ND state with no default router left: tick to
`cur_t`, flush stale ARP entries. -/
theorem sim_finish_quiescent {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t)
    (hup : q.nd.owedUp = []) (hna : q.nd.owedNa = []) (hns : q.nd.owedNs = [])
    (hown : ∀ o ∈ q.nd.own, ∀ d, o.status ≠ .tentative d)
    (hcache : ∀ a en, q.nd.cache a = some en → en.reach = .reachable ∨ en.reach = .stale)
    (hrout : ∀ a, q.nd.routers a = none) :
    ∃ ext q_fin, (∀ e ∈ ext, (_root_.Link.Calls.rfc c).Own e) ∧
      (_root_.Link.Calls.rfc c).From cur_t ext ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ext q_fin ∧
      _root_.Link.Calls.Done c q_fin := by
  let q1 : _root_.Link.Calls.State := { q.at cur_t with nd := { q.nd with missedDeadline := false } }
  have hstep1 : _root_.Link.Calls.Step c q (.tick cur_t) q1 :=
    ⟨si.clock_le, false, by simp [_root_.Link.Calls.missedAt, si.missed_false, si.not_overdue], rfl⟩
  have hnd1 : q1.nd = q.nd := by
    cases q with
    | mk arp addrs4 dups nd =>
      cases nd; simp only [q1]; have hm := si.missed_false; simp only at hm; subst hm; rfl
  have hnod1 : ¬ q1.nd.Overdue c cur_t := by rw [hnd1]; exact si.not_overdue
  have hclk1 : q1.arp.clock = cur_t := rfl
  obtain ⟨ext3, q3, hown3, hfrom3, hrun3, howed3, hclk3, -, -, hnd3, hfresh3⟩ :=
    flush_arp_table si.bareIp_false cur_t q1.arp.table.length q1 rfl hclk1
      (by rw [hnd1]; exact si.missed_false) hnod1
  refine ⟨[.tick cur_t] ++ ext3, q3, ?_, ?_, ?_, ?_⟩
  · apply own_append
    · intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl⟩
    · exact hown3
  · apply from_append
    · intro e he t' ht; simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega
    · exact hfrom3
  · exact runs_append (runs_single_step hstep1) hrun3
  · refine ⟨⟨by rw [howed3]; exact si.arp_owed_nil, by rw [hclk3]; exact hfresh3⟩,
      by rw [hnd3, hnd1, hup], by rw [hnd3, hnd1]; exact si.missed_false, fun _ =>
      ⟨by rw [hnd3, hnd1, hna], by rw [hnd3, hnd1, hns],
       fun o ho d => hown o (by rwa [hnd3, hnd1] at ho) d,
       fun a en hc => hcache a en (by rwa [hnd3, hnd1] at hc),
       fun a => by rw [hnd3, hnd1]; exact hrout a,
       by
         rw [hnd3, hnd1]
         exact ages_of_valid_none q3.arp.clock q.nd.own (fun o ho => by
           have hv := si.own_valid o ho
           exact ⟨hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩)⟩⟩

/-- The default routers listed, counted over `rdom`: what `routerExpires`
steps still have to discard. -/
def simRouters (rdom : List Ip6) (q : _root_.Link.Calls.State) : Nat :=
  (rdom.filter fun a => (q.nd.routers a).isSome).length

theorem routers_none_of_simRouters {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat} (si : SimInv c dom rdom q cur_t)
    (h0 : simRouters rdom q = 0) (a : Ip6) : q.nd.routers a = none := by
  cases h : q.nd.routers a with
  | none => rfl
  | some d =>
    exfalso
    have ha := si.routers_dom a d h
    have : 0 < simRouters rdom q := by
      unfold simRouters
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨ha, by simp [h]⟩)
    omega

theorem simRouters_eq_of {rdom : List Ip6} {q q' : _root_.Link.Calls.State}
    (h : q'.nd.routers = q.nd.routers) : simRouters rdom q' = simRouters rdom q := by
  unfold simRouters; rw [h]

/-- Taking one member `r` out of a predicate shortens what it keeps of a list
holding `r`. -/
theorem filter_remove_lt (rdom : List Ip6) (p p' : Ip6 → Bool) (r : Ip6) (hmem : r ∈ rdom)
    (hr : p r = true) (h' : ∀ x, p' x = (decide (x ≠ r) && p x)) :
    (rdom.filter p').length < (rdom.filter p).length := by
  induction rdom with
  | nil => cases hmem
  | cons x xs ih =>
    have hsub : (xs.filter p').length ≤ (xs.filter p).length := by
      apply List.Sublist.length_le
      apply List.monotone_filter_right
      intro a ha
      rw [h'] at ha
      simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ha.2
    by_cases hx : x = r
    · subst hx
      have h1 : p' x = false := by rw [h']; simp
      simp only [List.filter_cons, h1, hr, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have hxs : r ∈ xs := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm hx
        · exact h
      have := ih hxs
      have h1 : p' x = p x := by rw [h']; simp [hx]
      simp only [List.filter_cons, h1]
      split <;> (try simp only [List.length_cons]) <;> omega

/-- Priority 5, a default router: its lifetime ended by `next_t`, so it is
discarded at `next_t` (RFC 4861 section 6.3.5). -/
theorem sim_step_routerExpires {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t next_t : Nat}
    (si : SimInv c dom rdom q cur_t) (hle : cur_t ≤ next_t) (hnod_next : ¬ q.nd.Overdue c next_t)
    {r : Ip6} {d : Nat} (hr : q.nd.routers r = some d) (hdue : d ≤ next_t) :
    ∃ q', _root_.Link.Calls.Step c q (.routerExpires next_t r) q' ∧
      (_root_.Link.Calls.rfc c).Own (.routerExpires next_t r) ∧
      (_root_.Link.Calls.rfc c).From next_t [.routerExpires next_t r] ∧
      SimInv c dom rdom q' next_t ∧ simRank dom q' = simRank dom q ∧
      simRouters rdom q' < simRouters rdom q := by
  let q' : _root_.Link.Calls.State :=
    { q.at next_t with nd := { q.nd with
      routers := fun x => if x = r then none else q.nd.routers x
      dest := q.nd.dest.dropRouter r
      missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q (.routerExpires next_t r) q' :=
    ⟨Nat.le_trans si.clock_le hle, d, hr, hdue, false,
     by simp [_root_.Link.Calls.missedAt, si.missed_false, hnod_next], rfl⟩
  have hsub : ∀ a dd, q'.nd.routers a = some dd → q.nd.routers a = some dd := by
    intro a dd h; simp only [q'] at h; split at h
    · cases h
    · exact h
  refine ⟨q', hstep, ⟨rfl, rfl⟩, fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    ?_, rfl, ?_⟩
  · exact
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid, arp_owed_nil := si.arp_owed_nil
        clock_le := le_refl _, ipv6_enabled := si.ipv6_enabled, missed_false := rfl
        not_overdue := fun hod => hnod_next
          (_root_.Link.Calls.overdue_of_routers_sub c q.nd next_t
            (fun x => if x = r then none else q.nd.routers x) (q.nd.dest.dropRouter r)
            (fun a dd h => hsub a dd h) hod)
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
        cache_dom := si.cache_dom, cache_link := si.cache_link, sent_le := si.sent_le
        owedNs_nodup := si.owedNs_nodup, owedNs_uniq := si.owedNs_uniq, owedNs_inv := si.owedNs_inv
        owedNa_inv := fun s hs => by
          obtain ⟨h1, h2⟩ := si.owedNa_inv s hs
          exact ⟨Nat.le_trans h1 hle, h2⟩
        routers_dom := fun a dd h => si.routers_dom a dd (hsub a dd h) }
  · unfold simRouters
    exact filter_remove_lt rdom _ _ r (si.routers_dom r d hr) (by simp [hr]) (fun x => by
      by_cases hx : x = r <;> simp [q', hx])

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

/-- An empty `owedUp` has room for a terminal resolution notice when the configured capacity is
positive. -/
theorem owedUp_room_of_nil {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    (hroom : ∀ k, c.resolutionOwedUp = some k → 0 < k) (hup : q.nd.owedUp = []) :
    c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length) = false := by
  rw [hup, List.length_nil]
  cases hk : c.resolutionOwedUp with
  | none => rfl
  | some k =>
    have h0 := hroom k hk
    exact decide_eq_false (by omega)

/-- Main constructive simulation loop: from any `SimInv` state, produce an `Own` completion `ext` from `cur_t`. -/
theorem sim_finish {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    (hroom : ∀ k, c.resolutionOwedUp = some k → 0 < k) :
    ∀ (fuel : Nat) (q : _root_.Link.Calls.State) (cur_t : Nat),
      simRank dom q + simRouters rdom q ≤ fuel →
      SimInv c dom rdom q cur_t →
      ∃ ext q_fin, (∀ e ∈ ext, (_root_.Link.Calls.rfc c).Own e) ∧
        (_root_.Link.Calls.rfc c).From cur_t ext ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ext q_fin ∧
        _root_.Link.Calls.Done c q_fin := by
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
    exact sim_finish_quiescent si hup hna hns hown hcache (routers_none_of_simRouters si (by omega))
  | succ fuel ih =>
    intro q cur_t hrank si
    -- Priority 1: owedUp
    cases hup : q.nd.owedUp with
    | cons u rest =>
      obtain ⟨q', hstep, hrq, hown, hfrom, si', hlt⟩ := sim_step_up si hup
      obtain ⟨ext, q_fin, hown2, hfrom2, hrun2, hdone⟩ := ih q' cur_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
      exact ⟨[.up u] ++ ext, q_fin,
        own_append (fun e he => by simp at he; subst he; exact hown) hown2,
        from_append hfrom hfrom2, runs_append (runs_single_step hstep) hrun2, hdone⟩
    | nil =>
      -- Priority 2: ready owedNa
      by_cases hready_ex : ∃ s ∈ q.nd.owedNa,
          isUnspecified s.ip.src = true ∨ (q.nd.cache s.ip.src).any (·.reach != .incomplete) = true
      · obtain ⟨s, hs, hready⟩ := hready_ex
        obtain ⟨e, q', hstep, hrq, hown, hfrom, si', hlt⟩ := sim_step_na si hs hready
        obtain ⟨ext, q_fin, hown2, hfrom2, hrun2, hdone⟩ := ih q' cur_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
        exact ⟨[e] ++ ext, q_fin,
          own_append (fun e' he' => by simp at he'; subst he'; exact hown) hown2,
          from_append hfrom hfrom2, runs_append (runs_single_step hstep) hrun2, hdone⟩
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
          obtain ⟨q', hstep, hrq, hown, hfrom, si', hlt⟩ :=
            sim_step_resolve si hs (hno_ready_all s hs).1 hc_none hcool
          obtain ⟨ext, q_fin, hown2, hfrom2, hrun2, hdone⟩ := ih q' cur_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
          exact ⟨[.resolve cur_t s.ip.src] ++ ext, q_fin,
            own_append (fun e he => by simp at he; subst he; exact hown) hown2,
            from_append hfrom hfrom2, runs_append (runs_single_step hstep) hrun2, hdone⟩
        · -- Priority 4: unsendable owedNs (no assigned address)
          by_cases huns : q.nd.owedNs ≠ [] ∧ ¬ ∃ x, q.nd.assigned x = true
          · cases hns_eq : q.nd.owedNs with
            | nil => exact absurd hns_eq huns.1
            | cons p rest =>
              have hpmem : (p.1, p.2) ∈ q.nd.owedNs := by rw [hns_eq]; exact List.mem_cons_self
              obtain ⟨q', hstep, hrq, hown, hfrom, si', hlt⟩ := sim_step_nsUnsendable si hpmem huns.2
              obtain ⟨ext, q_fin, hown2, hfrom2, hrun2, hdone⟩ := ih q' cur_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
              exact ⟨[.nsUnsendable cur_t p.1 p.2] ++ ext, q_fin,
                own_append (fun e he => by simp at he; subst he; exact hown) hown2,
                from_append hfrom hfrom2, runs_append (runs_single_step hstep) hrun2, hdone⟩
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
              exact sim_finish_quiescent si hup hna_nil hns_nil hown_done hcache_done (fun a => by
                cases h : q.nd.routers a with
                | none => rfl
                | some d =>
                  have hmem : d ∈ rls := List.mem_filterMap.mpr ⟨a, si.routers_dom a d h, h⟩
                  rw [hrls_nil] at hmem; cases hmem)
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
                obtain ⟨q', hstep, hown, hfrom, si', hrank_eq, hlt⟩ :=
                  sim_step_routerExpires si hle hnod_next hr hm_le
                obtain ⟨ext, q_fin, hown2, hfrom2, hrun2, hdone⟩ := ih q' next_t (by omega) si'
                exact ⟨[.routerExpires next_t r] ++ ext, q_fin,
                  own_append (fun e' he' => by simp at he'; subst he'; exact hown) hown2,
                  from_mono hle (from_append hfrom hfrom2),
                  runs_append (runs_single_step hstep) hrun2, hdone⟩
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
                  obtain ⟨q', hstep, hrq, hown, hfrom, si', hlt⟩ :=
                    sim_step_resolve (si.advance hle hnod_next) hs (hno_ready_all s hs).1 hc_s hcool
                  obtain ⟨ext, q_fin, hown2, hfrom2, hrun2, hdone⟩ := ih q' next_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
                  exact ⟨[.resolve next_t s.ip.src] ++ ext, q_fin,
                    own_append (fun e he => by simp at he; subst he; exact hown) hown2,
                    from_mono hle (from_append hfrom hfrom2),
                    runs_append (runs_single_step hstep) hrun2, hdone⟩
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
                    obtain ⟨e, q', hstep, hrq, hown, hfrom, si', hlt⟩ :=
                      sim_step_dadNs si hle hnod_next ho hst hs0 hdue
                    obtain ⟨ext, q_fin, hown2, hfrom2, hrun2, hdone⟩ := ih q' next_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
                    exact ⟨[e] ++ ext, q_fin,
                      own_append (fun e' he' => by simp at he'; subst he'; exact hown) hown2,
                      from_mono hle (from_append hfrom hfrom2),
                      runs_append (runs_single_step hstep) hrun2, hdone⟩
                  · simp only [hs0, ↓reduceIte, Option.some.injEq] at hsome
                    have hs1 : d.sent = 1 := by omega
                    have hdue : (q.nd.dadTimes o.address).getLast?.getD 0 + q.nd.vars.retransTimer ≤ next_t := by omega
                    obtain ⟨q', hstep, hrq, hown, hfrom, si', hlt⟩ :=
                      sim_step_dadEnd si hle hnod_next ho hst hs1 hdue
                    obtain ⟨ext, q_fin, hown2, hfrom2, hrun2, hdone⟩ := ih q' next_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
                    exact ⟨[.dadEnd next_t o.address] ++ ext, q_fin,
                      own_append (fun e' he' => by simp at he'; subst he'; exact hown) hown2,
                      from_mono hle (from_append hfrom hfrom2),
                      runs_append (runs_single_step hstep) hrun2, hdone⟩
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
                    obtain ⟨q', hstep, hrq, hown, hfrom, si', hlt⟩ :=
                      sim_step_delay si hle hnod_next hc hr hdue
                    obtain ⟨ext, q_fin, hown2, hfrom2, hrun2, hdone⟩ := ih q' next_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
                    exact ⟨[.nud next_t a .delayTimeout] ++ ext, q_fin,
                      own_append (fun e' he' => by simp at he'; subst he'; exact hown) hown2,
                      from_mono hle (from_append hfrom hfrom2),
                      runs_append (runs_single_step hstep) hrun2, hdone⟩
                  | incomplete =>
                    simp only [hr] at hsome
                    split at hsome
                    · rename_i hnotin
                      simp only [Option.some.injEq] at hsome
                      have hdue : q.nd.since a + q.nd.vars.retransTimer ≤ next_t := by omega
                      obtain ⟨q', hstep, hrq, hown, hfrom, si', hlt⟩ :=
                        sim_step_retrans si hle hnod_next (fun s' hs' => (hno_ready_all s' hs').2)
                          hc (Or.inl hr) hnotin.1 hnotin.2 hdue (owedUp_room_of_nil hroom hup)
                      obtain ⟨ext, q_fin, hown2, hfrom2, hrun2, hdone⟩ := ih q' next_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
                      exact ⟨[.nud next_t a (.retransTimeout (q.nd.sent a))] ++ ext, q_fin,
                        own_append (fun e' he' => by simp at he'; subst he'; exact hown) hown2,
                        from_mono hle (from_append hfrom hfrom2),
                        runs_append (runs_single_step hstep) hrun2, hdone⟩
                    · cases hsome
                  | probe =>
                    simp only [hr] at hsome
                    split at hsome
                    · rename_i hnotin
                      simp only [Option.some.injEq] at hsome
                      have hdue : q.nd.since a + q.nd.vars.retransTimer ≤ next_t := by omega
                      obtain ⟨q', hstep, hrq, hown, hfrom, si', hlt⟩ :=
                        sim_step_retrans si hle hnod_next (fun s' hs' => (hno_ready_all s' hs').2)
                          hc (Or.inr hr) hnotin.1 hnotin.2 hdue (owedUp_room_of_nil hroom hup)
                      obtain ⟨ext, q_fin, hown2, hfrom2, hrun2, hdone⟩ := ih q' next_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
                      exact ⟨[.nud next_t a (.retransTimeout (q.nd.sent a))] ++ ext, q_fin,
                        own_append (fun e' he' => by simp at he'; subst he'; exact hown) hown2,
                        from_mono hle (from_append hfrom hfrom2),
                        runs_append (runs_single_step hstep) hrun2, hdone⟩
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
                obtain ⟨e, q', hstep, hrq, hown, hfrom, si', hlt⟩ :=
                  sim_step_ns si hle hnod_next hmem hsrc hdue
                obtain ⟨ext, q_fin, hown2, hfrom2, hrun2, hdone⟩ := ih q' next_t (by have := simRouters_eq_of (rdom := rdom) hrq; omega) si'
                exact ⟨[e] ++ ext, q_fin,
                  own_append (fun e' he' => by simp at he'; subst he'; exact hown) hown2,
                  from_mono hle (from_append hfrom hfrom2),
                  runs_append (runs_single_step hstep) hrun2, hdone⟩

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
            exact ⟨hunspec, hrel.2.2.2.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.2.2.2.1⟩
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
  obtain ⟨ext2, q_fin, hown2, hfrom2, hrun2, hdone⟩ :=
    sim_finish (fun k hk => by rw [inv.maxResolutionOwedUp_eq] at hk; cases hk; decide) (simRank dom { q with arp := { q.arp with owed := [] } } +
      simRouters rdom { q with arp := { q.arp with owed := [] } })
      { q with arp := { q.arp with owed := [] } } t (le_refl _) si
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

/-- General `OnTime` helper for `LinkLayer/Top/Deps.lean`: discharges `OnTime` by assuming pre-step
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
  obtain ⟨_, w, -, hw, -, -, -⟩ := wake_eval s inv.owed_start_lt inv.owed_len_le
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

/-- Pure `Nat` value of the exact ARP due time (matching `request_header` for `s.now < U64.max / 2`). -/
def pureExactArpDue (s : ArrayLink) : Nat :=
  if s.addresses_len.val = 0 then
    match s.unheld_since with
    | .Never => U64.max
    | .At u =>
      if s.now.val < u.val + s.keep_ms.val then
        activeAt (min U64.max (u.val + s.keep_ms.val))
      else U64.max
  else
    s.neighbours.val.foldl (fun acc n =>
      match n.kept, n.want with
      | .Unresolved, .Yes =>
          min acc (activeAt (arpRetryAt s n))
      | _, _ => acc) U64.max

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

abbrev resolveWithoutLive (cache : List nd.Neighbour6) : Owed → Bool
  | .Arp _ => false
  | .Nd out =>
      match out.target_link with
      | .Resolve => !(cache.any (liveCacheMatches out.destination))
      | .Known => false

/-- Number of `Resolve` ND frames in `s.owed` whose destination has no live entry in `s.nd.cache`. -/
def unresolvedNoCacheCount (s : ArrayLink) : Nat :=
  (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).countP (resolveWithoutLive s.nd.cache.val)

theorem cacheAny_set_eq {cache : List nd.Neighbour6} {slot : Nat} {before after : nd.Neighbour6}
    {p : nd.Neighbour6 → Bool} (hrow : cache[slot]? = some before) (hsame : p after = p before) :
    (cache.set slot after).any p = cache.any p := by
  induction cache generalizing slot with
  | nil => simp at hrow
  | cons row tail ih =>
    cases slot with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hrow
      subst row
      simp [hsame]
    | succ slot =>
      simp only [List.getElem?_cons_succ] at hrow
      simp only [List.set_cons_succ, List.any_cons, ih hrow]

theorem unresolvedNoCacheCount_expire {s s' : ArrayLink} {slot : Nat} {row : nd.Neighbour6}
    (hrow : s.nd.cache.val[slot]? = some row) (hfailed : row.failed = true)
    (hcache : s'.nd.cache.val = s.nd.cache.val.set slot nd.NO_NEIGHBOUR6)
    (hqueue : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
      ringElems s.owed.val s.owed_start.val s.owed_len.val 8) :
    unresolvedNoCacheCount s' = unresolvedNoCacheCount s := by
  unfold unresolvedNoCacheCount
  rw [hcache, hqueue]
  apply List.countP_congr
  intro item _
  cases item with
  | Arp _ => rfl
  | Nd out =>
    cases htarget : out.target_link with
    | Known => simp [resolveWithoutLive, htarget]
    | Resolve =>
      have hsame : liveCacheMatches out.destination nd.NO_NEIGHBOUR6 =
          liveCacheMatches out.destination row := by simp [liveCacheMatches, nd.NO_NEIGHBOUR6, hfailed]
      simp only [resolveWithoutLive, htarget, cacheAny_set_eq hrow hsame]

theorem unresolvedNoCacheCount_fail_le {s s' : ArrayLink} {slot : Nat} {row : nd.Neighbour6}
    {deadline : U64} (hrow : s.nd.cache.val[slot]? = some row) (hunicast : row.address ≠ nd.ALL_NODES)
    (hcache : s'.nd.cache.val = s.nd.cache.val.set slot { row with failed := true, deadline := deadline })
    (hqueue : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
      (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).filter fun
        | .Arp _ => true
        | .Nd out => !((out.destination == row.address) && (out.destination != nd.ALL_NODES))) :
    unresolvedNoCacheCount s' ≤ unresolvedNoCacheCount s := by
  unfold unresolvedNoCacheCount
  rw [hcache, hqueue]
  have hsub := List.filter_sublist
    (p := fun (item : Owed) => match item with
      | .Arp _ => true
      | .Nd out => !((out.destination == row.address) && (out.destination != nd.ALL_NODES)))
    (l := ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
  refine Nat.le_trans (le_of_eq ?_) (hsub.countP_le (p := resolveWithoutLive s.nd.cache.val))
  apply List.countP_congr
  intro item hitem
  cases item with
  | Arp _ => rfl
  | Nd out =>
    cases htarget : out.target_link with
    | Known => simp [resolveWithoutLive, htarget]
    | Resolve =>
      have hkeep := (List.mem_filter.mp hitem).2
      have hdest : row.address ≠ out.destination := by
        intro heq
        change (!((out.destination == row.address) && (out.destination != nd.ALL_NODES))) = true at hkeep
        have hsame : (out.destination == row.address) = true := beq_iff_eq.mpr heq.symm
        have hnotAll : (out.destination != nd.ALL_NODES) = true := bne_iff_ne.mpr (heq ▸ hunicast)
        simp only [hsame, hnotAll, Bool.and_true, Bool.not_true, Bool.false_eq_true] at hkeep
      have hsame : liveCacheMatches out.destination { row with failed := true, deadline := deadline } =
          liveCacheMatches out.destination row := by simp [liveCacheMatches, beq_false_of_ne hdest]
      simp only [resolveWithoutLive, htarget, cacheAny_set_eq hrow hsame]

/-- Whether `unheld_since` is still live at `s.now` while no IPv4 addresses are configured. -/
def unheldZeroLive (s : ArrayLink) : Bool :=
  (s.addresses_len == 0#usize) &&
    match s.unheld_since with
    | .Never => false
    | .At u => decide (s.now.val < u.val + s.keep_ms.val)

/-- Combined progress rank for `MeetsRfc.progress` on `ArrayLink`. -/
def linkRank (s : ArrayLink) : Nat :=
  (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
  10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
  10 * ((s.nd.own.val.take s.nd.own_len.val).countP fun o =>
    match o.state with | .Tentative => true | _ => false) +
  (s.nd.cache.val.map cacheSlotWeight).sum +
  40 * unresolvedNoCacheCount s +
  (if unheldZeroLive s then 4 else 0) +
  (if s.due.val < pureNextDue s then 1 else 0) +
  (if s.arp_due.val < pureExactArpDue s ∧ s.now.val < U64.max / 2 then 1 else 0)

theorem linkRank_advance_le (s : ArrayLink) (now' : U64) (hle : s.now.val ≤ now'.val) :
    linkRank { s with now := now' } ≤ linkRank s := by
  unfold linkRank
  have hnd : pureNextDue { s with now := now' } = pureNextDue s := rfl
  have hunc : unresolvedNoCacheCount { s with now := now' } = unresolvedNoCacheCount s := rfl
  rw [hnd, hunc]
  have hmono_ind : ∀ a b : Nat, a = b →
      (if s.arp_due.val < a ∧ now'.val < U64.max / 2 then 1 else 0) ≤
      (if s.arp_due.val < b ∧ s.now.val < U64.max / 2 then 1 else 0) := by
    intro a b hab; subst hab
    split <;> split <;> omega
  -- Only `unheldZeroLive`, `pureExactArpDue`, and `now < U64.max / 2` depend on `s.now`
  by_cases h0 : s.addresses_len.val = 0
  · have h0b : (s.addresses_len == 0#usize) = true := beq_iff_eq.mpr (UScalar.eq_of_val_eq h0)
    cases hu : s.unheld_since with
    | Never =>
      simp only [unheldZeroLive, pureExactArpDue, h0, h0b, ↓reduceIte, hu, Bool.and_false,
        Bool.false_eq_true]
      have := hmono_ind U64.max U64.max rfl
      omega
    | At u =>
      by_cases h1 : s.now.val < u.val + s.keep_ms.val
      · by_cases h2 : now'.val < u.val + s.keep_ms.val
        · simp only [unheldZeroLive, pureExactArpDue, h0, h0b, ↓reduceIte, hu, h1, h2, decide_true,
            Bool.true_and]
          have := hmono_ind (activeAt (min U64.max (u.val + s.keep_ms.val))) _ rfl
          omega
        · simp only [unheldZeroLive, pureExactArpDue, h0, h0b, ↓reduceIte, hu, h1, h2, decide_true,
            decide_false, Bool.true_and, Bool.and_false, Bool.false_eq_true]
          have hle1 : (if s.arp_due.val < U64.max ∧ now'.val < U64.max / 2 then 1 else 0) ≤ 1 := by
            split <;> omega
          omega
      · have h2 : ¬ now'.val < u.val + s.keep_ms.val := by omega
        simp only [unheldZeroLive, pureExactArpDue, h0, h0b, ↓reduceIte, hu, h1, h2, decide_false,
          Bool.and_false, Bool.false_eq_true]
        have := hmono_ind U64.max U64.max rfl
        omega
  · have h0b : (s.addresses_len == 0#usize) = false :=
      beq_false_of_ne (fun h => h0 (by rw [h]; rfl))
    have hpa : pureExactArpDue { s with now := now' } = pureExactArpDue s := by
      simp [pureExactArpDue, h0, arpRetryAt]
    have huz : unheldZeroLive { s with now := now' } = false ∧ unheldZeroLive s = false := by
      simp [unheldZeroLive, h0b]
    rw [hpa, huz.1, huz.2]
    exact Nat.add_le_add_left (hmono_ind (pureExactArpDue s) (pureExactArpDue s) rfl) _

theorem cacheSlotWeight_reachable_to_stale (n : nd.Neighbour6)
    (hnz : n.address ≠ 0#u128) (hlive : n.failed = false) (hr : n.entry.reach = .Reachable) :
    cacheSlotWeight { n with entry := { n.entry with reach := .Stale } } + 60 = cacheSlotWeight n := by
  have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
  simp [cacheSlotWeight, hbz, hlive, hr]

theorem cacheSlotWeight_delay_to_probe (n : nd.Neighbour6) (sent' : U8) (wn' : nd.Solicit)
    (hnz : n.address ≠ 0#u128) (hlive : n.failed = false) (hr : n.entry.reach = .Delay) :
    cacheSlotWeight { n with entry := { n.entry with reach := .Probe }, sent := sent', want_ns := wn' } <
      cacheSlotWeight n := by
  have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
  simp only [cacheSlotWeight, hbz, hlive, Bool.false_eq_true, ↓reduceIte, hr]
  cases wn' <;> dsimp only <;> omega

theorem cacheSlotWeight_retrans_want_ns (n : nd.Neighbour6) (wn' : nd.Solicit)
    (hnz : n.address ≠ 0#u128) (hlive : n.failed = false) (hr : n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)
    (hwn : n.want_ns = .Nothing) (hwn' : wn' ≠ .Nothing) :
    cacheSlotWeight { n with want_ns := wn' } + 2 = cacheSlotWeight n := by
  have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
  cases wn' with
  | Nothing => exact absurd rfl hwn'
  | Multicast =>
    rcases hr with hr | hr <;> simp [cacheSlotWeight, hbz, hlive, hr, hwn]
  | Unicast =>
    rcases hr with hr | hr <;> simp [cacheSlotWeight, hbz, hlive, hr, hwn]

theorem cacheSlotWeight_sent_inc (n : nd.Neighbour6) (sent' : U8)
    (hnz : n.address ≠ 0#u128) (hlive : n.failed = false) (hr : n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)
    (hsent : n.sent.val < 4) (hsent' : sent'.val = n.sent.val + 1) :
    cacheSlotWeight { n with sent := sent', want_ns := .Nothing } + 2 ≤ cacheSlotWeight n := by
  have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
  rcases hr with hr | hr <;>
  · simp only [cacheSlotWeight, hbz, hlive, Bool.false_eq_true, ↓reduceIte, hr, hsent']
    cases n.want_ns <;> dsimp only <;> omega

theorem cacheSlotWeight_delete (n : nd.Neighbour6)
    (hnz : n.address ≠ 0#u128) (hlive : n.failed = false) (hr : n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)
    (hsent : n.sent.val ≤ 3) :
    cacheSlotWeight nd.NO_NEIGHBOUR6 + 4 ≤ cacheSlotWeight n := by
  have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
  have h0 : cacheSlotWeight nd.NO_NEIGHBOUR6 = 0 := by simp [cacheSlotWeight, nd.NO_NEIGHBOUR6]
  rw [h0]
  rcases hr with hr | hr <;>
  · simp only [cacheSlotWeight, hbz, hlive, Bool.false_eq_true, ↓reduceIte, hr]
    cases n.want_ns <;> dsimp only <;> omega

theorem cacheSlotWeight_le_60 (n : nd.Neighbour6) : cacheSlotWeight n ≤ 60 := by
  unfold cacheSlotWeight
  split_ifs
  · omega
  · omega
  · cases n.entry.reach <;> dsimp only <;> first | omega | (cases n.want_ns <;> dsimp only <;> omega)

theorem cacheSlotWeight_incomplete_le_18 (n : nd.Neighbour6)
    (hr : n.entry.reach = .Incomplete) : cacheSlotWeight n ≤ 18 := by
  unfold cacheSlotWeight
  split_ifs
  · omega
  · omega
  · rw [hr]; dsimp only; cases n.want_ns <;> dsimp only <;> omega

theorem cacheSlotWeight_failed (n : nd.Neighbour6)
    (hnz : n.address ≠ 0#u128) (hfailed : n.failed = true) :
    cacheSlotWeight n = 1 := by
  simp [cacheSlotWeight, beq_false_of_ne hnz, hfailed]

theorem cacheSlotWeight_fail (n : nd.Neighbour6) (deadline : U64)
    (hnz : n.address ≠ 0#u128) (hlive : n.failed = false)
    (hr : n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) (hsent : n.sent.val ≤ 3) :
    cacheSlotWeight { n with failed := true, deadline := deadline } < cacheSlotWeight n := by
  rw [cacheSlotWeight_failed { n with failed := true, deadline := deadline } hnz rfl]
  have hdelete := cacheSlotWeight_delete n hnz hlive hr hsent
  omega

theorem cacheSlotWeight_expire (n : nd.Neighbour6)
    (hnz : n.address ≠ 0#u128) (hfailed : n.failed = true) :
    cacheSlotWeight nd.NO_NEIGHBOUR6 < cacheSlotWeight n := by
  rw [cacheSlotWeight_failed _ hnz hfailed]
  simp [cacheSlotWeight, nd.NO_NEIGHBOUR6]

theorem linkRank_set_arp_due_exact (s : ArrayLink) (due' : U64)
    (heq : due'.val = pureExactArpDue s) :
    linkRank { s with arp_due := due' } ≤ linkRank s ∧
    (s.arp_due.val < pureExactArpDue s → s.now.val < U64.max / 2 →
      linkRank { s with arp_due := due' } < linkRank s) := by
  have hnd : pureNextDue { s with arp_due := due' } = pureNextDue s := rfl
  have hpa : pureExactArpDue { s with arp_due := due' } = pureExactArpDue s := rfl
  have huz : unheldZeroLive { s with arp_due := due' } = unheldZeroLive s := rfl
  have hunc : unresolvedNoCacheCount { s with arp_due := due' } = unresolvedNoCacheCount s := rfl
  unfold linkRank
  rw [hnd, hpa, huz, hunc]
  simp only [heq, lt_irrefl, false_and, ↓reduceIte]
  constructor
  · split <;> omega
  · intro hlt hhalf
    have hc : s.arp_due.val < pureExactArpDue s ∧ s.now.val < U64.max / 2 := ⟨hlt, hhalf⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    omega

theorem linkRank_set_due_exact (s : ArrayLink) (due' : U64)
    (heq : due'.val = pureNextDue s) :
    linkRank { s with due := due' } ≤ linkRank s ∧
    (s.due.val < pureNextDue s → linkRank { s with due := due' } < linkRank s) := by
  have hnd : pureNextDue { s with due := due' } = pureNextDue s := rfl
  have hpa : pureExactArpDue { s with due := due' } = pureExactArpDue s := rfl
  have huz : unheldZeroLive { s with due := due' } = unheldZeroLive s := rfl
  have hunc : unresolvedNoCacheCount { s with due := due' } = unresolvedNoCacheCount s := rfl
  unfold linkRank
  rw [hnd, hpa, huz, hunc]
  simp only [heq, lt_irrefl, ↓reduceIte]
  constructor
  · split <;> omega
  · intro hlt
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    omega

private theorem foldl_min_le_init {α : Type} (l : List α) (f : α → Option Nat) (acc : Nat) :
    l.foldl (fun a x => match f x with | some v => min a v | none => a) acc ≤ acc := by
  induction l generalizing acc with
  | nil => exact le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases f x with
    | none => exact ih acc
    | some v => exact Nat.le_trans (ih (min acc v)) (Nat.min_le_left _ _)

private theorem foldl_min_le_mem {α : Type} (l : List α) (f : α → Option Nat) (acc : Nat) :
    ∀ x ∈ l, ∀ v, f x = some v →
      l.foldl (fun a y => match f y with | some u => min a u | none => a) acc ≤ v := by
  induction l generalizing acc with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx v hv
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [hv]
      exact Nat.le_trans (foldl_min_le_init ys f (min acc v)) (Nat.min_le_right _ _)
    · cases hfy : f y with
      | none => exact ih acc x hmem v hv
      | some u => exact ih (min acc u) x hmem v hv

private theorem le_foldl_min {α : Type} (l : List α) (f : α → Option Nat) (acc d : Nat)
    (hd_acc : d ≤ acc) (hd_all : ∀ x ∈ l, ∀ v, f x = some v → d ≤ v) :
    d ≤ l.foldl (fun a x => match f x with | some v => min a v | none => a) acc := by
  induction l generalizing acc with
  | nil => exact hd_acc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases hfx : f x with
    | none => exact ih acc hd_acc (fun y hy => hd_all y (List.mem_cons_of_mem _ hy))
    | some v =>
      exact ih (min acc v) (le_min hd_acc (hd_all x List.mem_cons_self v hfx))
        (fun y hy => hd_all y (List.mem_cons_of_mem _ hy))

private theorem arp_scan_fields {now : U64} {i : Nat}
    {s final : ArrayLink} {failed : List U32} (scan : ArpFailureScan now i s final failed) :
    final = { s with
      neighbours := final.neighbours
      owed_up := final.owed_up
      owed_up_len := final.owed_up_len } := by
  induction scan with
  | done _ => rfl
  | skip _ _ _ ih => exact ih
  | expire step _ ih =>
    exact ih.trans (by rw [step.fields])

private theorem arp_scan_queue_length {now : U64} {i : Nat}
    {s final : ArrayLink} {failed : List U32} (scan : ArpFailureScan now i s final failed) :
    final.owed_up_len.val = s.owed_up_len.val + failed.length := by
  induction scan with
  | done _ => simp
  | skip _ _ _ ih => exact ih
  | expire step _ ih => rw [ih, step.length]; simp only [List.length_cons]; omega

private theorem arp_scan_unchanged {now : U64} {i : Nat} {s final : ArrayLink}
    (scan : ArpFailureScan now i s final []) : final = s := by
  generalize empty : ([] : List U32) = failed at scan
  induction scan with
  | done _ => rfl
  | skip _ _ _ ih => exact ih empty
  | expire _ _ _ => cases empty

private theorem arp_scan_no_due {now : U64} {i : Nat}
    {s final : ArrayLink} {failed : List U32} (scan : ArpFailureScan now i s final failed) :
    final.owed_up_len.val = 0 →
      ∀ j, i ≤ j → j < 8 → ∀ row, s.neighbours.val[j]? = some row → ¬ ArpFailureDue row now := by
  induction scan with
  | done s =>
    intro zero j lo hi
    omega
  | @skip i s final row failed entry blocked rest ih =>
    intro zero j lo hi target current
    by_cases equal : j = i
    · subst j
      have same : target = row := Option.some.inj (current.symm.trans entry)
      subst target
      have length := arp_scan_queue_length rest
      exact blocked.resolve_left (by omega)
    · exact ih zero j (by omega) hi target current
  | expire step rest ih =>
    intro zero
    have length := arp_scan_queue_length rest
    have appended := step.length
    omega

structure ArpHeaderNone (s s' : ArrayLink) : Prop where
  fields : s' = { s with
    neighbours := s'.neighbours
    owed_up := s'.owed_up
    owed_up_len := s'.owed_up_len
    arp_due := s'.arp_due }
  early : s.now.val < s.arp_due.val → s' = s
  due : s.arp_due.val ≤ s.now.val → s.now.val < U64.max / 2 →
    s'.arp_due.val = pureExactArpDue s'
  quiet : s'.owed_up_len.val = 0 → s' = { s with arp_due := s'.arp_due }
  noFailure : s.arp_due.val ≤ s.now.val → s'.owed_up_len.val = 0 →
    ∀ row ∈ s.neighbours.val, ¬ ArpFailureDue row s.now

/-- An unsuccessful ARP header read schedules the scanned state. An empty
upper queue certifies that the scan did not expire a neighbour. -/
theorem request_header_none_exact {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hreq : fictionet_layer_link.Link.request_header Mem s = ok (none, s')) :
    ArpHeaderNone s s' := by
  have heval : ∃ o s_out, fictionet_layer_link.Link.request_header Mem s = ok (o, s_out) ∧
      (o = none → ArpHeaderNone s s_out) := by
    unfold fictionet_layer_link.Link.request_header
    by_cases hlt : s.now < s.arp_due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      have more : s.now.val < s.arp_due.val := by simpa only [UScalar.lt_equiv] using hlt
      refine ⟨none, s, rfl, fun _ => ⟨rfl, fun _ => rfl, fun hge _ => ?_,
        fun _ => rfl, fun hge _ _ _ => ?_⟩⟩
      all_goals omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      obtain ⟨scanned, failed, run, trace⟩ := fail_due_arp_read s s.now inv.owed_up_start_lt inv.owed_up_len_le
      have fields := arp_scan_fields trace
      have clock : scanned.now = s.now := congrArg (·.now) fields
      rw [run, Std.bind_ok]
      have finish (timer : U64) (exactDue : scanned.now.val < U64.max / 2 →
          timer.val = pureExactArpDue scanned) : ArpHeaderNone s { scanned with arp_due := timer } := by
        refine ⟨?_, fun early => (hlt (by simpa only [UScalar.lt_equiv] using early)).elim,
          fun _ half => ?_, fun zero => ?_, fun _ zero row member => ?_⟩
        · rw [fields]
        · exact exactDue (by rwa [clock])
        · have length := arp_scan_queue_length trace
          change scanned.owed_up_len.val = 0 at zero
          have empty : failed = [] := List.length_eq_zero_iff.mp (by omega)
          rw [empty] at trace
          rw [arp_scan_unchanged trace]
        · change scanned.owed_up_len.val = 0 at zero
          obtain ⟨j, bound, rfl⟩ := List.getElem_of_mem member
          have inBounds : j < 8 := by rw [s.neighbours.property] at bound; exact bound
          exact arp_scan_no_due trace zero j (Nat.zero_le j) inBounds _ (List.getElem?_eq_getElem bound)
      rw [← clock]
      obtain ⟨idx, hidx, -, -, -⟩ := wanted_spec scanned scanned.now
      obtain ⟨nlen, hnlen, hnlen_eq⟩ : ∃ nlen : Usize,
          fictionet_layer_link.Link.neighbours_len Mem scanned = ok nlen ∧ nlen = 8#usize :=
        ⟨8#usize, neighbours_len_eq scanned, rfl⟩
      rw [hidx, Std.bind_ok, hnlen, Std.bind_ok]
      by_cases h8 : idx = nlen
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h8)]
        obtain ⟨due, hdue, hdue0, hduepos⟩ := next_arp_spec scanned
        obtain ⟨b_live, hbl_ok, hbl_eq⟩ : ∃ b_live : Bool,
            fictionet_layer_link.Link.unheld_live Mem scanned scanned.now = ok b_live ∧
            b_live = (match scanned.unheld_since with | .Never => false | .At u => decide (scanned.now.val < u.val + scanned.keep_ms.val)) :=
          ⟨_, unheld_live_spec scanned scanned.now, rfl⟩
        rw [hdue, Std.bind_ok, hbl_ok, Std.bind_ok]
        have hdue1_spec : ∃ due1 : U64,
            (if (scanned.addresses_len = 0#usize) && b_live
             then do
               let unheld ← when_ready_at scanned.unheld_since scanned.keep_ms
               let unheld1 ← if unheld = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok unheld
               if unheld1 < due then ok unheld1 else ok due
             else ok due) = ok due1 ∧
            due1.val = pureExactArpDue scanned := by
          by_cases h0u : (scanned.addresses_len = 0#usize) && b_live
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h0u)]
            have ⟨h0, u, hu, hlive⟩ : scanned.addresses_len = 0#usize ∧
                ∃ u : U64, scanned.unheld_since = .At u ∧ scanned.now.val < u.val + scanned.keep_ms.val := by
              rw [hbl_eq] at h0u
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h0u
              refine ⟨h0u.1, ?_⟩
              cases hu' : scanned.unheld_since with
              | Never => simp [hu'] at h0u
              | At u => rw [hu'] at h0u; exact ⟨u, rfl, of_decide_eq_true h0u.2⟩
            obtain ⟨unh, hunh, hunhv⟩ := when_ready_at_spec scanned.unheld_since scanned.keep_ms
            rw [hunh, Std.bind_ok]
            have hmax := u64_max_val; have hnat := u64_max_nat
            obtain ⟨unh1, hunh1, hunh1v⟩ : ∃ unh1 : U64,
                (if unh = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok unh) = ok unh1 ∧
                unh1.val = activeAt unh.val := by
              by_cases hm : unh = core.num.U64.MAX
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
                obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
                  (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by rw [hmax]; have : (1#u64).val = 1 := rfl; omega))
                refine ⟨r, hr, ?_⟩
                unfold activeAt
                rw [hm, hmax]
                have hv := hrv.1
                rw [hmax] at hv
                change r.val = U64.max - 1 at hv
                omega
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
                have hne : unh.val ≠ U64.max := fun e => hm (UScalar.eq_of_val_eq (by rw [e, hmax]))
                have hlt' : unh.val < U64.max := by have := unh.hBounds; simp [UScalarTy.numBits] at *; omega
                exact ⟨unh, rfl, by unfold activeAt; omega⟩
            rw [hunh1, Std.bind_ok]
            have hdue_max : due.val = U64.max := hdue0 (by rw [h0]; rfl)
            have hunh1_lt : unh1 < due := by
              rw [UScalar.lt_equiv, hdue_max]
              unfold activeAt at hunh1v
              have := u64_max_nat
              omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true hunh1_lt)]
            refine ⟨unh1, rfl, ?_⟩
            have h0v : scanned.addresses_len.val = 0 := by rw [h0]; rfl
            simp only [pureExactArpDue, h0v, ↓reduceIte, hu, hlive]
            rw [hu] at hunhv
            exact hunh1v.trans (congrArg activeAt hunhv)
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h0u)]
            refine ⟨due, rfl, ?_⟩
            by_cases h0 : scanned.addresses_len.val = 0
            · have h0' : scanned.addresses_len = 0#usize := UScalar.eq_of_val_eq h0
              rw [hdue0 h0]
              simp only [pureExactArpDue, h0, ↓reduceIte]
              rw [hbl_eq] at h0u
              cases hu : scanned.unheld_since with
              | Never => rfl
              | At u =>
                simp only [h0', hu, decide_true, Bool.true_and, decide_eq_true_eq] at h0u
                simp only [h0u, ↓reduceIte]
            · simp only [pureExactArpDue, h0, ↓reduceIte]
              let f : Neighbour → Option Nat := fun n =>
                match n.kept, n.want with
                | .Unresolved, .Yes =>
                    some (activeAt (arpRetryAt scanned n))
                | _, _ => none
              have hfold_eq :
                  scanned.neighbours.val.foldl (fun acc n =>
                    match n.kept, n.want with
                    | .Unresolved, .Yes =>
                        min acc (activeAt (arpRetryAt scanned n))
                    | _, _ => acc) U64.max =
                  scanned.neighbours.val.foldl (fun a x => match f x with | some v => min a v | none => a) U64.max := by
                congr 1; funext acc n; cases hk : n.kept <;> cases hw : n.want <;> simp [f, hk, hw]
              rw [hfold_eq]
              have hle1 : due.val ≤ scanned.neighbours.val.foldl
                  (fun a x => match f x with | some v => min a v | none => a) U64.max := by
                apply le_foldl_min
                · have := due.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *; omega
                · intro n hn v hv
                  cases hk : n.kept <;> cases hw : n.want <;> simp only [f, hk, hw] at hv <;> cases hv
                  exact (hduepos (by omega)).1 n hn hk hw
              have hle2 : scanned.neighbours.val.foldl
                  (fun a x => match f x with | some v => min a v | none => a) U64.max ≤ due.val := by
                rcases (hduepos (by omega)).2 with hmax | ⟨n, hn, hk, hw, heq⟩
                · rw [hmax]; exact foldl_min_le_init _ _ _
                · exact foldl_min_le_mem _ f U64.max n hn due.val (by simp [f, hk, hw, heq])
              omega
        obtain ⟨due1, hdue1_eq, hdue1_val⟩ := hdue1_spec
        rw [hdue1_eq, Std.bind_ok]
        obtain ⟨m1, hm1, hm1v⟩ := LinkStationSend.ok_of_spec
          (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by
            rw [u64_max_val]
            change 1 ≤ U64.max
            rw [u64_max_nat]
            decide))
        rw [hm1, Std.bind_ok]
        obtain ⟨fp, hfp, -, -, -⟩ := free_place_spec scanned scanned.now
        rw [hfp, Std.bind_ok, Std.bind_ok]
        by_cases hcond : ((due1 = core.num.U64.MAX) && (scanned.now >= m1)) && (fp = nlen)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          refine ⟨none, { scanned with arp_due := m1 }, rfl, fun _ => finish m1 (fun hhalf => ?_)⟩
          exfalso
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hm1_nat : m1.val = U64.max - 1 := by
            have value := hm1v.1
            rw [u64_max_val] at value
            exact value
          have hge : scanned.now.val ≥ m1.val := by
            simpa only [UScalar.le_equiv] using hcond.1.2
          have := u64_max_nat
          omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
          exact ⟨none, { scanned with arp_due := due1 }, rfl, fun _ => finish due1 (fun _ => hdue1_val)⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h8)]
        exact ⟨some ⟨MIN_FRAME, (), 0#usize⟩, scanned, rfl, fun h => by cases h⟩
  obtain ⟨o, s_out, heq, hprop⟩ := heval
  rw [heq, ok.injEq, Prod.mk.injEq] at hreq
  obtain ⟨rfl, rfl⟩ := hreq
  exact hprop rfl

/-- `Link.request_header` returning `none` never increases `linkRank`.
The ARP scan only changes the rows and upward FIFO, and a nonterminal
header attempt installs the recomputed deadline. -/
theorem linkRank_request_header_none_le {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hreq : fictionet_layer_link.Link.request_header Mem s = ok (none, s')) :
    linkRank s' ≤ linkRank s := by
  have read := request_header_none_exact inv hreq
  by_cases early : s.now.val < s.arp_due.val
  · rw [read.early early]
  have hnd : pureNextDue s' = pureNextDue s := by rw [read.fields]; rfl
  have hunc : unresolvedNoCacheCount s' = unresolvedNoCacheCount s := by rw [read.fields]; rfl
  have huz : unheldZeroLive s' = unheldZeroLive s := by rw [read.fields]; rfl
  have nd : s'.nd = s.nd := by rw [read.fields]
  have clock : s'.now = s.now := by rw [read.fields]
  have due : s'.due = s.due := by rw [read.fields]
  unfold linkRank
  rw [hnd, hunc, huz, nd, clock, due]
  by_cases nonterminal : s.now.val < U64.max / 2
  · rw [read.due (by omega) nonterminal]
    simp
  · simp [nonterminal]

/-- Strict decrease after an exact ARP deadline recomputation with no queued
notice. With a queued notice, the next pull already has work. -/
theorem linkRank_request_header_none_strict {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hreq : fictionet_layer_link.Link.request_header Mem s = ok (none, s'))
    (hhalf : s.now.val < U64.max / 2)
    (hge : s.arp_due.val ≤ s.now.val)
    (hqueue : s'.owed_up_len.val = 0) :
    s'.arp_due.val = pureExactArpDue s ∧
    (s.now.val < pureExactArpDue s → linkRank s' < linkRank s) := by
  have read := request_header_none_exact inv hreq
  have frame := read.quiet hqueue
  have pureDue : pureExactArpDue s' = pureExactArpDue s := by rw [frame]; rfl
  have hval := (read.due hge hhalf).trans pureDue
  refine ⟨hval, fun hlt => ?_⟩
  rw [frame]
  exact (linkRank_set_arp_due_exact s s'.arp_due hval).2 (by omega) hhalf

/-- When every ND timer deadline, NS spacing window, and owed NA is quiet at `s.now`
(the exact postcondition of `prepare` returning `none` with `pull = .Nothing`),
`q.nd` is not overdue at `s.now.val + 1`. -/
theorem not_overdue_next_of_quiet {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm live)
    (hlive : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live)
    (hown : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Tentative →
      s.now.val < o.deadline.val)
    (hcache : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 →
      (n.entry.reach = .Delay ∨ n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) →
      n.want_ns = .Nothing → s.now.val < n.deadline.val)
    (hns : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
      s.now.val < whenReady n.ns_spaced_from s.nd.retrans_ms.val)
    (hrouters : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.until.val)
    (howed : ∀ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 →
      out.target_link = .Resolve) :
    ¬ q.nd.Overdue c (s.now.val + 1) := by
  have hvars := inv.vars_eq
  have hret_eq : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [hvars]
  have htr1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
  rintro ⟨-, ⟨a, d, htest, hcase⟩ | ⟨a, en, hc, hcase⟩ | ⟨a, act, hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ |
    ⟨a, d, hrt, hlt⟩⟩
  · -- Case 1: tentative address DAD timer
    unfold _root_.Link.Calls.NdState.test at htest
    rw [List.findSome?_eq_some_iff] at htest
    obtain ⟨l₁, ox, l₂, hown_eq, hox, -⟩ := htest
    have hox_mem : ox ∈ q.nd.own := by rw [hown_eq]; simp
    rw [inv.own_eq, List.mem_filterMap] at hox_mem
    obtain ⟨o, ho_take, ho_eq⟩ := hox_mem
    obtain ⟨i, hi_len, ho_get⟩ : ∃ i < s.nd.own_len.val, s.nd.own.val[i]? = some o := by
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho_take
      have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
      have hown_le := inv.own_len_le
      have hi1 : i < s.nd.own_len.val := by simp only [List.length_take] at hi; omega
      have hi2 : i < s.nd.own.val.length := by omega
      refine ⟨i, hi1, ?_⟩
      rw [List.getElem?_eq_getElem hi2]
      rw [List.getElem_take] at hget
      exact congrArg some hget
    cases hst : o.state with
    | Tentative =>
      simp only [hst, Option.some.injEq] at ho_eq
      subst ho_eq
      simp only at hox
      split at hox
      · rename_i haeq
        simp only [Option.some.injEq] at hox
        subst hox
        have hdl_gt := hown o ho_take hst
        obtain ⟨hsent_le, -, -, hsent0, hsent1⟩ := inv.own_dad_inv i hi_len o ho_get hst
        rcases hcase with ⟨hlt1, hlt2⟩ | ⟨heq1, hlt2⟩
        · have hs0 : o.dad.sent.val = 0 := by dsimp only at hlt1; omega
          obtain ⟨hdt, hdl⟩ := hsent0 hs0
          rw [← haeq, hdt] at hlt2
          simp only [List.getLast?_nil] at hlt2
          have hact : o.deadline.val ≤
              max (q.nd.started (ip6Of o.address)) (ownRetryAt o s.nd.retrans_ms) :=
            hdl ▸ Nat.min_le_left _ _
          rw [inv.dadRetryAt_eq hi_len ho_get hst] at hlt2
          omega
        · have hs1 : o.dad.sent.val = 1 := by dsimp only at heq1; omega
          obtain ⟨hdt, -, hdl⟩ := hsent1 hs1
          rw [← haeq, hdt] at hlt2
          simp only [List.getLast?_singleton, Option.getD_some] at hlt2
          have hact : o.deadline.val ≤ o.last.val + s.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _
          rw [hret_eq] at hlt2
          omega
      · cases hox
    | Assigned =>
      simp only [hst, Option.some.injEq] at ho_eq
      subst ho_eq
      simp only at hox
      split at hox <;> cases hox
    | Duplicate =>
      simp [hst] at ho_eq
  · -- Case 2: Neighbor Cache entry timer
    rw [inv.cache_eq] at hc
    cases hfind : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a)) with
    | none => rw [hfind] at hc; cases hc
    | some n =>
      rw [hfind] at hc
      have hlive : n.failed = false := by
        cases hfl : n.failed
        · rfl
        · simp [hfl] at hc
      simp only [Option.bind_some, hlive, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
      subst hc
      have hn_mem := List.mem_of_find?_eq_some hfind
      have hn_pred := List.find?_some hfind
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hn_pred
      obtain ⟨hnz, haeq⟩ := hn_pred
      obtain ⟨hsince, -, -, -, -, -, hwn_reach, -, hdl, -⟩ := inv.cache_fields n hn_mem hnz
      replace hsince := hsince hlive
      replace hdl := hdl hlive
      rcases hcase with ⟨hr, hlt⟩ | ⟨hr, hnotM, hnotU, hlt⟩
      · cases hnr : n.entry.reach <;> simp [readEntry, readReach, hnr] at hr
        have hwn : n.want_ns = .Nothing := by
          by_contra hne
          rcases (hwn_reach hne).2 with h1 | h1 <;> rw [hnr] at h1 <;> cases h1
        have hdl_gt := hcache n hn_mem hnz (Or.inl hnr) hwn
        simp only [cacheDeadline, hnr] at hdl
        have hact : n.deadline.val ≤ n.since.val + 5000 := hdl ▸ Nat.min_le_left _ _
        have hdp : delayFirstProbeTime = 5000 := rfl
        rw [← haeq, ← hsince, hdp] at hlt
        omega
      · have hwn : n.want_ns = .Nothing := by
          have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
          cases hwn' : n.want_ns with
          | Nothing => rfl
          | Multicast =>
            have hmem_f : (a, Action.multicastNs) ∈
                s.nd.cache.val.filterMap (fun n =>
                  if n.address == 0#u128 then none
                  else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
              rw [List.mem_filterMap]
              exact ⟨n, hn_mem, by simp [hbz, hwn', readSolicit, haeq]⟩
            exact absurd (inv.owedNs_perm.mem_iff.mpr hmem_f) hnotM
          | Unicast =>
            have hmem_f : (a, Action.unicastNs) ∈
                s.nd.cache.val.filterMap (fun n =>
                  if n.address == 0#u128 then none
                  else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
              rw [List.mem_filterMap]
              exact ⟨n, hn_mem, by simp [hbz, hwn', readSolicit, haeq]⟩
            exact absurd (inv.owedNs_perm.mem_iff.mpr hmem_f) hnotU
        cases hnr : n.entry.reach <;> simp [readEntry, readReach, hnr] at hr
        · have hdl_gt := hcache n hn_mem hnz (Or.inr (Or.inl hnr)) hwn
          simp only [cacheDeadline, hnr, hwn] at hdl
          have hact : n.deadline.val ≤ n.since.val + s.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _
          rw [← haeq, ← hsince, hret_eq] at hlt
          omega
        · have hdl_gt := hcache n hn_mem hnz (Or.inr (Or.inr hnr)) hwn
          simp only [cacheDeadline, hnr, hwn] at hdl
          have hact : n.deadline.val ≤ n.since.val + s.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _
          rw [← haeq, ← hsince, hret_eq] at hlt
          omega
  · -- Case 3: owedNs
    have hmem_f := inv.owedNs_perm.mem_iff.mp hmem
    rw [List.mem_filterMap] at hmem_f
    obtain ⟨n, hn_mem, hn_eq⟩ := hmem_f
    by_cases hnz : n.address = 0#u128
    · simp [hnz] at hn_eq
    · have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
      simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hn_eq
      have hwn : n.want_ns ≠ .Nothing := by
        intro h; rw [h] at hn_eq; cases hn_eq
      have hns_gt := hns n hn_mem hnz hwn
      have haeq : ip6Of n.address = a := by
        cases h : n.want_ns <;> rw [h] at hn_eq <;> simp [readSolicit] at hn_eq
        · exact hn_eq.1
        · exact hn_eq.1
      have hsn : n.since.val = q.nd.since a :=
        haeq ▸ (inv.cache_fields n hn_mem hnz).1 (LinkLayerNdCore.live_of_want inv hn_mem hnz hwn)
      have hwr_le : whenReady n.ns_spaced_from s.nd.retrans_ms.val ≤
          q.nd.since a + s.nd.retrans_ms.val := by
        cases hl : n.ns_spaced_from with
        | Never => simp [whenReady]
        | At l =>
          have hll := inv.cache_spaced_le_since n hn_mem hnz l hl
          simp only [whenReady]; omega
      rw [hret_eq] at hlt
      have hmax1 : q.nd.since a ≤ max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) :=
        le_max_right _ _
      have hmax2 : max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + s.nd.retrans_ms.val ≤
          max (max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + s.nd.retrans_ms.val)
            q.nd.retransChangedAt :=
        le_max_left _ _
      omega
  · -- Case 4: ready anycast owedNa
    obtain ⟨out, hout_mem, hrel⟩ := forall₂_mem_right hlive (hperm.mem_iff.mp hsol)
    have htl_res := howed out (list_mem_owedNds_iff.mp hout_mem)
    obtain ⟨-, -, -, -, htl_rel, -⟩ := hrel
    simp only [htl_res] at htl_rel
    obtain ⟨hnot_mcast, hall_inc⟩ := htl_rel
    have hnot_unspec : isUnspecified sol.ip.src = false := by
      cases hu : isUnspecified sol.ip.src
      · rfl
      · have heq := (isUnspecified_iff_eq _).mp hu
        simp only [naReply, heq, ↓reduceIte, allNodes_props.2.2] at hnot_mcast
        cases hnot_mcast
    have hdst_eq : (naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
        (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).destination = sol.ip.src := by
      simp only [naReply]
      have hne : sol.ip.src ≠ unspecified := fun h => by
        rw [(isUnspecified_iff_eq _).mpr h] at hnot_unspec; cases hnot_unspec
      simp [hne]
    rw [hdst_eq] at hall_inc
    rcases hready with hu | hres
    · rw [hnot_unspec] at hu; cases hu
    · cases hc : q.nd.cache sol.ip.src with
      | none => rw [hc] at hres; cases hres
      | some en =>
        rw [hc] at hres hall_inc
        simp only [Option.any_some, Option.all_some, bne_iff_ne, beq_iff_eq] at hres hall_inc
        exact hres hall_inc
  · -- Case 5: a default router, alive at `s.now`
    rw [inv.routers_eq] at hrt
    cases hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a)) with
    | none => rw [hf] at hrt; cases hrt
    | some r =>
      rw [hf] at hrt; simp only [Option.map_some, Option.some.injEq] at hrt
      have hr_mem := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      have hal := hrouters r hr_mem hp.1
      have hdl := (inv.routers_fields r hr_mem hp.1).2
      rw [hdl] at hal; unfold activeAt at hal
      omega

/-- Corollary of `not_overdue_next_of_quiet` when `s.now < s.due` and no owed NA is `.Known`. -/
theorem not_overdue_next_of_lt_due {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm live)
    (hlive : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live)
    (hlt_due : s.now.val < s.due.val)
    (howed : ∀ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 →
      out.target_link = .Resolve) :
    ¬ q.nd.Overdue c (s.now.val + 1) := by
  refine not_overdue_next_of_quiet inv hperm hlive ?_ ?_ ?_ (fun r hr hnz => by
    have := inv.due_bound.2.2.2 r hr hnz; omega) howed
  · intro o ho_take htent
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho_take
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hown_le := inv.own_len_le
    have hi1 : i < s.nd.own_len.val := by simp only [List.length_take] at hi; omega
    have hi2 : i < s.nd.own.val.length := by omega
    have hget' : s.nd.own.val[i]? = some o := by
      rw [List.getElem?_eq_getElem hi2]; rw [List.getElem_take] at hget; exact congrArg some hget
    have hdb := inv.due_bound.2.1 i hi1 o hget' htent
    omega
  · intro n hn hnz _ _
    have hdb := (inv.due_bound.2.2.1 n hn hnz).1
    omega
  · intro n hn hnz hwn
    have hdb := (inv.due_bound.2.2.1 n hn hnz).2 hwn
    have hact : activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val) ≤
        whenReady n.ns_spaced_from s.nd.retrans_ms.val := Nat.min_le_left _ _
    omega

private theorem foldl_arp_due_ge (s : ArrayLink) (l : List Neighbour) (k : Nat)
    (hk_max : k ≤ U64.max)
    (hall : ∀ n ∈ l, n.kept = .Unresolved → n.want = .Yes →
      k ≤ activeAt (arpRetryAt s n)) :
    k ≤ l.foldl (fun acc n =>
      match n.kept, n.want with
      | .Unresolved, .Yes => min acc (activeAt (arpRetryAt s n))
      | _, _ => acc) U64.max := by
  have hgen : ∀ (xs : List Neighbour) (acc : Nat), k ≤ acc →
      (∀ n ∈ xs, n.kept = .Unresolved → n.want = .Yes →
        k ≤ activeAt (arpRetryAt s n)) →
      k ≤ xs.foldl (fun acc n =>
        match n.kept, n.want with
        | .Unresolved, .Yes => min acc (activeAt (arpRetryAt s n))
        | _, _ => acc) acc := by
    intro xs; induction xs with
    | nil => intro acc hacc _; exact hacc
    | cons x xs ih =>
      intro acc hacc hxall
      simp only [List.foldl_cons]
      have hrest : ∀ n ∈ xs, n.kept = .Unresolved → n.want = .Yes →
          k ≤ activeAt (arpRetryAt s n) :=
        fun n hn => hxall n (List.mem_cons_of_mem _ hn)
      cases hk : x.kept <;> cases hw : x.want
      · exact ih _ hacc hrest
      · exact ih _ hacc hrest
      · exact ih _ hacc hrest
      · have hx := hxall x (List.mem_cons_self ..) hk hw
        exact ih _ (Nat.le_min.mpr ⟨hacc, hx⟩) hrest
      · exact ih _ hacc hrest
      · exact ih _ hacc hrest
  exact hgen l U64.max hk_max hall

/-- A header read that leaves no upper notice and has no reply ready
sets an exact ARP wake strictly in the future. -/
theorem lt_pureExactArpDue_of_request_header_none {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hreq : fictionet_layer_link.Link.request_header Mem s = ok (none, s'))
    (hge : s.arp_due.val ≤ s.now.val)
    (hhalf : s.now.val < U64.max / 2)
    (empty : s'.owed_up_len.val = 0) :
    s.now.val < pureExactArpDue s := by
  have hmax_nat := u64_max_nat
  have hlt_m1 : s.now.val < U64.max - 1 := by omega
  have noFailure := (request_header_none_exact inv hreq).noFailure hge empty
  have scan := fail_due_arp_stalled s s.now (Or.inr noFailure)
  unfold fictionet_layer_link.Link.request_header at hreq
  have hnot_lt : ¬ (s.now < s.arp_due) := fun h => by
    have : s.now.val < s.arp_due.val := h
    omega
  rw [ite_eq_right hnot_lt, scan, Std.bind_ok] at hreq
  obtain ⟨idx, hidx, hidx_le, -, hidx8⟩ := wanted_spec s s.now
  rw [hidx, Std.bind_ok, neighbours_len_eq, Std.bind_ok] at hreq
  by_cases h8 : idx = 8#usize
  · have h8v : idx.val = 8 := by rw [h8]; rfl
    by_cases noAddress : s.addresses_len.val = 0
    · simp only [pureExactArpDue, noAddress, ↓reduceIte]
      cases s.unheld_since with
      | Never => dsimp only; omega
      | At u =>
        dsimp only
        split_ifs
        · unfold activeAt; omega
        · omega
    · simp only [pureExactArpDue, noAddress, ↓reduceIte]
      apply Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      apply foldl_arp_due_ge s s.neighbours.val (s.now.val + 1) (by omega)
      intro n hn unresolved wanted
      have spacing : s.now.val < arpRetryAt s n := by
        unfold arpRetryAt
        by_cases spent : n.sent = ARP_ATTEMPTS
        · rw [ite_eq_left spent]
          by_contra ready
          have failure : spaced n.asked s.now = ok true := by
            rw [spaced_spec]
            cases asked : n.asked with
            | Never => rfl
            | At t =>
              rw [asked] at ready
              simp only [whenReady] at ready
              have elapsed : t.val + 1000 ≤ s.now.val := by omega
              simp [elapsed]
          exact noFailure n hn ⟨unresolved, spent, failure⟩
        · rw [ite_eq_right spent]
          have count : ARP_ATTEMPTS.val = 3 := by unfold ARP_ATTEMPTS; rfl
          have sentDiff : n.sent.val ≠ 3 := fun same => spent (UScalar.eq_of_val_eq (same.trans count.symm))
          have attempts := (inv.nb_arp_attempts n hn unresolved).1
          rcases hidx8 h8v with no | ⟨u, hu, live⟩ | noReady
          · exact (noAddress no).elim
          · rw [hu]
            simp only [whenReady]
            omega
          · obtain ⟨t, ht, spacedFuture⟩ := noReady n hn unresolved wanted (by omega)
            rw [ht]
            simp only [whenReady]
            omega
      unfold activeAt
      omega
  · rw [ite_eq_right h8, ok.injEq, Prod.mk.injEq] at hreq
    cases hreq.1

#print axioms lt_pureExactArpDue_of_request_header_none

end LinkLayerProgress
