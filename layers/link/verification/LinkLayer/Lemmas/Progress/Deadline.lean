import RfcFormLinkCalls.Routers
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own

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
    replace hstep := LinkStep.station_iff.mp hstep
    obtain ⟨arp', m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    cases se with
    | arp _ _ t _ _ | request t _ _ _ _ | flush t _ _ =>
      exact hmiss.mpr (Or.inl hm)
    | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ | reply _ _ | send _ _ | taken | forget _ _ =>
      simpa [hmiss] using hm
  | ipv6DisabledDrop _ _ =>
    replace hstep := LinkStep.ipv6DisabledDrop_iff.mp hstep
    obtain rfl := hstep.next
    exact hm
  | deferred t =>
    obtain ⟨-, m, hmiss, src, -, rfl⟩ := hstep
    exact hmiss.mpr (Or.inl hm)
  | tick t =>
    obtain ⟨-, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inl hm)
  | arpResolutionFailed _ =>
    replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep
    obtain rfl := hstep.next
    exact hm
  | nd _ _ t _ _ out _ _ =>
    replace hstep := LinkStep.nd_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    have hrest := hstep.outcome
    have hm' : m = true := hmiss.mpr (Or.inl hm)
    cases out with
    | discard =>
      obtain rfl := hstep.discard_next
      exact hm'
    | accept body os =>
      obtain ⟨n', -, -, rfl⟩ := hrest
      simp [hm']
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.na_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inl hm)
  | dropUnresolvedNa t _ =>
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inl hm)
  | expireUnresolvedAnycastNa t _ =>
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inl hm)
  | ns t _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.ns_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inl hm)
  | nsUnsendable t _ _ =>
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inl hm)
  | nsEnds t _ =>
    replace hstep := LinkStep.nsEnds_iff.mp hstep
    obtain ⟨m, _, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inl hm)
  | dadNs t _ _ _ _ _ _ =>
    replace hstep := LinkStep.dadNs_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inl hm)
  | dadEnd t _ =>
    replace hstep := LinkStep.dadEnd_iff.mp hstep
    obtain ⟨d, n', m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    have hm' : m = true := hmiss.mpr (Or.inl hm)
    simp [hm']
  | rs t _ _ _ _ _ =>
    replace hstep := LinkStep.rs_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inl hm)
  | nud t _ ev _ =>
    replace hstep := LinkStep.nud_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain ⟨_, _, _, rfl⟩ := hstep.next_applyNud
    exact hmiss.mpr (Or.inl hm)
  | resolve t _ =>
    replace hstep := LinkStep.resolve_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inl hm)
  | send6 t f hop r w =>
    replace hstep := LinkStep.send6_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    have hrest := hstep.next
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
    replace hstep := LinkStep.collect_iff.mp hstep
    obtain ⟨en, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inl hm)
  | evict t cl _ =>
    replace hstep := LinkStep.evict_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    have hb := hstep.body
    cases cl with
    | peer => rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (exact hmiss.mpr (Or.inl hm))
    | send => rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hmiss.mpr (Or.inl hm)
    | router => rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hmiss.mpr (Or.inl hm)
  | retargetNa _ _ =>
    replace hstep := LinkStep.retargetNa_iff.mp hstep
    obtain ⟨_, _, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact hm
  | collectDest _ =>
    subst hstep
    exact hm
  | collectRouter t _ =>
    replace hstep := LinkStep.collectRouter_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    exact hmiss.mpr (Or.inl hm)
  | routerExpires t _ =>
    replace hstep := LinkStep.routerExpires_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    exact hmiss.mpr (Or.inl hm)
  | age t _ _ =>
    replace hstep := LinkStep.age_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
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
    rcases hdisj with ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, -, rfl⟩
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
      replace hstep := LinkStepOwn.dadNs_iff.mp hstep
      obtain ⟨d, m, hstep⟩ := hstep
      have hmiss := hstep.missed
      obtain rfl := hstep.next
      exact hmiss.mpr (Or.inl hm)
    | keep => subst hstep; exact hm
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _
    | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at hstep
      exact step_missedDeadline_mono hstep hm
  | up _ _ =>
    obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hstep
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

/-- A frame not moved at `t₁` is not moved at a later `t₂` when the state
records no deferral at `t₁` or later. -/
theorem not_moved_mono {n : _root_.Link.Calls.NdState} {t₁ t₂ d : Nat} {src : Bool → Prop}
    (hnd : ∀ x, t₁ ≤ x → n.deferrals x = none) (hle : t₁ ≤ t₂)
    (h₁ : ¬ n.Moved t₁ d src) : ¬ n.Moved t₂ d src := by
  rintro ⟨s, hs, hd, hsrc⟩
  by_cases heq : t₂ = t₁
  · subst heq; exact h₁ ⟨s, hs, hd, hsrc⟩
  · rw [hnd (t₂ - 1) (by omega)] at hs; cases hs

/-- Overdue at `t₁` stays overdue later while the state records no deferral
at `t₁` or later (a deferral at `t₂ - 1` moves a frame due by then to `t₂`). -/
theorem overdue_mono {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t₁ t₂ : Nat} (hod : n.Overdue c t₁) (hle : t₁ ≤ t₂)
    (hnd : ∀ x, t₁ ≤ x → n.deferrals x = none) :
    n.Overdue c t₂ := by
  refine ⟨hod.1, ?_⟩
  rcases hod.2 with ⟨a, d, htest, hcase⟩ | ⟨a, en, hcache, hcase⟩ | ⟨a, act, hmem, sends, hlt, hmv⟩ |
    ⟨s, hs, hany, hready, hlt, hmv⟩ | ⟨a, d, hr, hlt⟩
  · left
    refine ⟨a, d, htest, ?_⟩
    rcases hcase with ⟨hlt1, hlt2, hmv⟩ | ⟨heq, hlt2⟩
    · exact Or.inl ⟨hlt1, Nat.lt_of_lt_of_le hlt2 hle, not_moved_mono hnd hle hmv⟩
    · exact Or.inr ⟨heq, Nat.lt_of_lt_of_le hlt2 hle⟩
  · right; left
    refine ⟨a, en, hcache, ?_⟩
    rcases hcase with ⟨hr, hlt⟩ | ⟨hr, h1, h2, hlt⟩
    · exact Or.inl ⟨hr, Nat.lt_of_lt_of_le hlt hle⟩
    · exact Or.inr ⟨hr, h1, h2, Nat.lt_of_lt_of_le hlt hle⟩
  · right; right; left
    exact ⟨a, act, hmem, sends, Nat.lt_of_lt_of_le hlt hle, not_moved_mono hnd hle hmv⟩
  · right; right; right; left
    exact ⟨s, hs, hany, hready, Nat.lt_of_lt_of_le hlt hle, not_moved_mono hnd hle hmv⟩
  · right; right; right; right
    exact ⟨a, d, hr, Nat.lt_of_lt_of_le hlt hle⟩

/-- Retargeting an owed advertisement keeps every deadline overdue: the
advertisement keeps its receipt time, source and target. -/
theorem overdue_retarget_forward {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {pre post : List _root_.Link.Calls.Solicited} {s0 : _root_.Link.Calls.Solicited}
    {mac : _root_.Link.Eth.Mac}
    (hsplit : n.owedNa = pre ++ s0 :: post) (h : n.Overdue c t) :
    ({ n with owedNa := pre ++ { s0 with replyMac := some mac } :: post } :
      _root_.Link.Calls.NdState).Overdue c t := by
  rcases h with ⟨hen, h1 | h2 | h3 | ⟨x, hx, hanyc, hres, hexp⟩ | h5⟩
  · exact ⟨hen, Or.inl h1⟩
  · exact ⟨hen, Or.inr (Or.inl h2)⟩
  · exact ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
  · refine ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    rw [hsplit] at hx
    rcases List.mem_append.mp hx with hpre | hcons
    · exact ⟨x, List.mem_append_left _ hpre, hanyc, hres, hexp⟩
    · rcases List.mem_cons.mp hcons with rfl | hpost
      · exact ⟨{ x with replyMac := some mac }, List.mem_append_right _ List.mem_cons_self, hanyc, hres, hexp⟩
      · exact ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hpost), hanyc, hres, hexp⟩
  · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩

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
    | reply _ _ | forget _ _ =>
      replace hstep := LinkStep.station_iff.mp hstep
      obtain ⟨arp', m, hstep⟩ := hstep
      obtain rfl := hstep.missed
      obtain rfl := hstep.next
      exact hod
    | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ =>
      have := hown.1; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at this
    | send _ _ | taken =>
      have := hown.2; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at this
    | arp _ _ _ _ _ | request _ _ _ _ _ | flush _ _ _ =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at huntimed
  | arpResolutionFailed _ =>
    replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep
    obtain rfl := hstep.next
    exact hod
  | collectDest d =>
    subst hstep
    exact hod
  | up u _ =>
    obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hstep
    exact hod
  | ipv6DisabledDrop _ _ | deviceRefusedOwn _ _ | bareIpIn _ _ =>
    have := hown.1; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at this
  | deferred _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at huntimed
  | address4 _ | queryReport _ _ | queryParameters _ | sendRefused _ _ _ | deviceRefusedSend _ _ _ | bareIpOut _ =>
    have := hown.2; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at this
  | retargetNa s0 mac =>
    obtain ⟨pre, post, hst⟩ := LinkStep.retargetNa_iff.mp hstep
    obtain rfl := hst.next
    exact overdue_retarget_forward hst.owed_split hod
  | tick _ | nd _ _ _ _ _ _ _ _ | na _ _ _ _ _ _ _ _ | dropUnresolvedNa _ _
  | expireUnresolvedAnycastNa _ _ | ns _ _ _ _ _ _ _ _ | nsUnsendable _ _ _ | nsEnds _ _
  | dadNs _ _ _ _ _ _ _ | dadEnd _ _ | rs _ _ _ _ _ _ | nud _ _ _ _ | resolve _ _
  | send6 _ _ _ _ _ | collect _ _ | evict _ _ _ | collectRouter _ _ | routerExpires _ _
  | age _ _ _ | request _ _ _ _ | confirm _ _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at huntimed

/-- An untimed own step records no deferral. -/
theorem untimed_own_keeps_deferrals {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q')
    (hown : (_root_.Link.Calls.rfc c).Own e)
    (huntimed : (_root_.Link.Calls.rfc c).time e = none) :
    q'.nd.deferrals = q.nd.deferrals := by
  cases e with
  | station se =>
    cases se with
    | reply _ _ | forget _ _ =>
      replace hstep := LinkStep.station_iff.mp hstep
      obtain ⟨arp', m, hstep⟩ := hstep
      obtain rfl := hstep.missed
      obtain rfl := hstep.next
      rfl
    | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ =>
      have := hown.1; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at this
    | send _ _ | taken =>
      have := hown.2; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at this
    | arp _ _ _ _ _ | request _ _ _ _ _ | flush _ _ _ =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at huntimed
  | arpResolutionFailed _ =>
    replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep
    obtain rfl := hstep.next
    rfl
  | collectDest d =>
    subst hstep
    rfl
  | up u _ =>
    obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hstep
    rfl
  | ipv6DisabledDrop _ _ | deviceRefusedOwn _ _ | bareIpIn _ _ =>
    have := hown.1; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at this
  | deferred _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at huntimed
  | address4 _ | queryReport _ _ | queryParameters _ | sendRefused _ _ _ | deviceRefusedSend _ _ _ | bareIpOut _ =>
    have := hown.2; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at this
  | retargetNa _ _ =>
    obtain ⟨_, _, hst⟩ := LinkStep.retargetNa_iff.mp hstep
    obtain rfl := hst.next
    rfl
  | tick _ | nd _ _ _ _ _ _ _ _ | na _ _ _ _ _ _ _ _ | dropUnresolvedNa _ _
  | expireUnresolvedAnycastNa _ _ | ns _ _ _ _ _ _ _ _ | nsUnsendable _ _ _ | nsEnds _ _
  | dadNs _ _ _ _ _ _ _ | dadEnd _ _ | rs _ _ _ _ _ _ | nud _ _ _ _ | resolve _ _
  | send6 _ _ _ _ _ | collect _ _ | evict _ _ _ | collectRouter _ _ | routerExpires _ _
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
  | deferred t =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, m, hmiss, src, -, rfl⟩ := hstep
    exact hmiss.mpr (Or.inr hod)
  | station se =>
    replace hstep := LinkStep.station_iff.mp hstep
    obtain ⟨arp', m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    cases se with
    | arp _ _ t _ _ | request t _ _ _ _ | flush t _ _ =>
      have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
      subst ht
      exact hmiss.mpr (Or.inr hod)
    | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ | reply _ _ | send _ _ | taken | forget _ _ =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at htime
  | tick t =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, m, hmiss, rfl⟩ := hstep
    exact hmiss.mpr (Or.inr hod)
  | arpResolutionFailed _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at htime
  | nd _ _ t _ _ out _ _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.nd_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    have hrest := hstep.outcome
    have hm' : m = true := hmiss.mpr (Or.inr hod)
    cases out with
    | discard =>
      obtain rfl := hstep.discard_next
      exact hm'
    | accept body os =>
      obtain ⟨n', -, -, rfl⟩ := hrest
      simp [hm']
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.na_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inr hod)
  | dropUnresolvedNa t _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inr hod)
  | expireUnresolvedAnycastNa t _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inr hod)
  | ns t _ _ _ _ _ _ _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.ns_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inr hod)
  | nsUnsendable t _ _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inr hod)
  | nsEnds t _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.nsEnds_iff.mp hstep
    obtain ⟨m, _, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inr hod)
  | dadNs t _ _ _ _ _ _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.dadNs_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inr hod)
  | dadEnd t _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.dadEnd_iff.mp hstep
    obtain ⟨d, n', m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    have hm' : m = true := hmiss.mpr (Or.inr hod)
    simp [hm']
  | rs t _ _ _ _ _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.rs_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inr hod)
  | nud t _ ev _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.nud_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain ⟨_, _, _, rfl⟩ := hstep.next_applyNud
    exact hmiss.mpr (Or.inr hod)
  | resolve t _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.resolve_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inr hod)
  | send6 t f hop r w =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.send6_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    have hrest := hstep.next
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
    replace hstep := LinkStep.collect_iff.mp hstep
    obtain ⟨en, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inr hod)
  | evict t cl _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.evict_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    have hb := hstep.body
    cases cl with
    | peer => rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (exact hmiss.mpr (Or.inr hod))
    | send => rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hmiss.mpr (Or.inr hod)
    | router => rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hmiss.mpr (Or.inr hod)
  | retargetNa _ _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at htime
  | collectRouter t _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.collectRouter_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    exact hmiss.mpr (Or.inr hod)
  | routerExpires t _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.routerExpires_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    exact hmiss.mpr (Or.inr hod)
  | age t _ _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    replace hstep := LinkStep.age_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact hmiss.mpr (Or.inr hod)
  | request t _ _ _ =>
    have ht : t = t' := by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using htime
    subst ht
    obtain ⟨-, m, hmiss, hdisj⟩ := hstep
    rcases hdisj with ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, -, rfl⟩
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
      replace hstep := LinkStepOwn.dadNs_iff.mp hstep
      obtain ⟨d, m, hstep⟩ := hstep
      have hmiss := hstep.missed
      obtain rfl := hstep.next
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
    {q : _root_.Link.Calls.State} {t : Nat} (hod : q.nd.Overdue c t)
    (hnd : ∀ x, t ≤ x → q.nd.deferrals x = none) :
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
      have hnd₁ : ∀ x, t ≤ x → q₁.nd.deferrals x = none := by
        rw [untimed_own_keeps_deferrals hstep hown_e htime]; exact hnd
      exact ih hod₁ hnd₁ q' hruns₁ (fun x hx => hown x (by simp [hx]))
        (fun x hx t' ht' => hfrom x (by simp [hx]) t' ht') hdone
    | some t' =>
      have hle : t ≤ t' := hfrom e (by simp) t' htime
      have hod' := overdue_mono hod hle hnd
      have hm₁ := timed_step_sets_missed hstep htime hod'
      exact missedDeadline_not_finishable hm₁ rest q' hruns₁ hdone

theorem dropped_not_finishable {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {dropped live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm (dropped ++ live))
    (hdrop : ∀ x ∈ dropped, (q.nd.assigned x.target = true ∧
        (q.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
      (q.nd.missedDeadline = true ∨
        (isUnspecified x.ip.src = true ∨
          (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
        x.received + 1000 < s.now.val ∧
          ∀ t, s.now.val ≤ t + 1 → q.nd.deferrals t = none))
    {x : _root_.Link.Calls.Solicited} (hx : x ∈ dropped)
    {t : Nat} (ht : s.now.val ≤ t) :
    ∀ ext q', Machines.Rfc.Runs (fun y => y = q) (_root_.Link.Calls.Step c) ext q' →
      (∀ e ∈ ext, (_root_.Link.Calls.rfc c).Own e) →
      (_root_.Link.Calls.rfc c).From t ext →
      ¬ _root_.Link.Calls.Done c q' := by
  rcases hdrop x hx with ⟨⟨-, hany⟩, hm | ⟨hready, hlt, hnod⟩⟩
  · intro ext q' hruns _ _
    exact missedDeadline_not_finishable hm ext q' hruns
  · have hod : q.nd.Overdue c t := by
      refine ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, hany, hready, ?_, ?_⟩)))⟩
      · exact hperm.mem_iff.mpr (List.mem_append_left live hx)
      · have hmax : maxAnycastDelayTime = 1000 := rfl
        omega
      · rintro ⟨s', hs', -⟩
        rw [hnod (t - 1) (by omega)] at hs'
        cases hs'
    exact overdue_not_finishable hod (fun y hy => hnod y (by omega))

end LinkLayerProgress
