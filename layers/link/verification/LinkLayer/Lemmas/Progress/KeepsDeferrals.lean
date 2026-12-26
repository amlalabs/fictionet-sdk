import RfcFormLinkCalls.Routers
import LinkLayer.Lemmas.Progress.Deadline

/-! # Steps other than a deferral keep the RFC state's deferrals

Every step but `deferred t` leaves `NdState.deferrals` as it was: the steps
update the RFC state with `{ q.nd with ... }`, `setEntry`, `act` and the like,
none of which writes `deferrals`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-- Closes `q'.nd.deferrals = q.nd.deferrals` once the step's next state is known. -/
macro "keep_deferrals" : tactic => `(tactic| first
  | rfl
  | (simp only [setEntry_deferrals, setObservedEntry_deferrals, observe_deferrals, act_deferrals,
      setTest_deferrals]; done)
  | (split <;> first | rfl | (simp [setEntry_deferrals, act_deferrals]; done))
  | (simp [setEntry_deferrals, setObservedEntry_deferrals, observe_deferrals, act_deferrals,
      setTest_deferrals]; done))

theorem ends_deferrals {c : _root_.Link.Calls.Config} {n n' : _root_.Link.Calls.NdState}
    {a v} (h : n.Ends c a v n') : n'.deferrals = n.deferrals := by
  obtain ⟨own', reports, -, rfl⟩ := h
  rfl

theorem accepts_deferrals {c : _root_.Link.Calls.Config} {n n' : _root_.Link.Calls.NdState}
    {t ip icmp body os declined}
    {selected : Option Ip6}
    (h : _root_.Link.Calls.Accepts c n t ip icmp body os n' declined selected) :
    n'.deferrals = n.deferrals := by
  have obs : ∀ (t : Nat) (a : Ip6) (en : Option Entry) (d : Bool),
      (n.observe t a en d).deferrals = n.deferrals := fun t a en d => observe_deferrals n t a en d
  cases body with
  | ns target =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    split at h
    · split at h
      · exact h.elim
      · split at h
        · split at h
          · rw [h]
          · exact ends_deferrals h
        · split at h
          · rw [h]; rfl
          · exact (ends_deferrals h).trans (setTest_deferrals _ _ _)
    · split at h
      · obtain ⟨-, h⟩ := h
        split at h
        · split at h
          · rw [h]; exact obs _ _ _ _
          · split at h
            · rw [h]; exact obs _ _ _ _
            · rw [h]; exact obs _ _ _ _
        · rw [h]; exact obs _ _ _ _
      · split at h
        · exact h.elim
        · rw [h]
  | na router solicited override target =>
    simp only [_root_.Link.Calls.Accepts] at h
    split at h
    · exact h.elim
    · split at h
      · exact ends_deferrals h
      · split at h
        · rw [h]
        · obtain ⟨_, _, h⟩ := _root_.Link.Calls.NdState.eq_of_ifRoutersChanged h; rw [h]; rfl
  | ra hop a b lifetime reachable retrans =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    obtain ⟨sample, vars', -, -, -, h⟩ := h
    rcases h with ⟨-, -, -, -, h⟩ | ⟨-, -, h⟩ <;>
      (obtain ⟨_, _, h⟩ := _root_.Link.Calls.NdState.eq_of_tellIf h; rw [h]; exact obs _ _ _ _)
  | redirect target destination =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    obtain ⟨-, h⟩ := h
    rw [h]; exact obs _ _ _ _
  | rs =>
    simp only [_root_.Link.Calls.Accepts] at h
    split at h
    · exact h.elim
    · rw [h]

theorem applyNud_deferrals (n : _root_.Link.Calls.NdState) (cap : Option Nat) (hold t : Nat)
    (a : Ip6) (ev : Event) : (n.applyNud cap hold t a ev).deferrals = n.deferrals := by
  unfold _root_.Link.Calls.NdState.applyNud
  dsimp only
  split
  · rfl
  · split <;> split <;> rfl

theorem step_keeps_deferrals {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (hne : ∀ t, e ≠ .deferred t) :
    q'.nd.deferrals = q.nd.deferrals := by
  cases e with
  | station se =>
    replace hstep := LinkStep.station_iff.mp hstep
    obtain ⟨arp', m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    cases se with
    | arp _ _ t _ _ | request t _ _ _ _ | flush t _ _ =>
      keep_deferrals
    | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ | reply _ _ | send _ _ | taken | forget _ _ =>
      keep_deferrals
  | ipv6DisabledDrop _ _ =>
    replace hstep := LinkStep.ipv6DisabledDrop_iff.mp hstep
    obtain rfl := hstep.next
    keep_deferrals
  | deferred t =>
    exact absurd rfl (hne t)
  | tick t =>
    obtain ⟨-, m, hmiss, rfl⟩ := hstep
    keep_deferrals
  | arpResolutionFailed _ =>
    replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep
    obtain rfl := hstep.next
    keep_deferrals
  | nd _ _ t _ _ out _ _ =>
    replace hstep := LinkStep.nd_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    have hrest := hstep.outcome
    cases out with
    | discard =>
      obtain rfl := hstep.discard_next
      keep_deferrals
    | accept body os =>
      obtain ⟨n', hacc, -, rfl⟩ := hrest
      have hd := accepts_deferrals hacc
      exact hd
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.na_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    keep_deferrals
  | dropUnresolvedNa t _ =>
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    keep_deferrals
  | expireUnresolvedAnycastNa t _ =>
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    keep_deferrals
  | ns t _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.ns_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    keep_deferrals
  | nsUnsendable t _ _ =>
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    keep_deferrals
  | nsEnds t _ =>
    replace hstep := LinkStep.nsEnds_iff.mp hstep
    obtain ⟨m, _, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    keep_deferrals
  | dadNs t _ _ _ _ _ _ =>
    replace hstep := LinkStep.dadNs_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    keep_deferrals
  | dadEnd t _ =>
    replace hstep := LinkStep.dadEnd_iff.mp hstep
    obtain ⟨d, n', m, hstep⟩ := hstep
    have hends := hstep.ends
    obtain rfl := hstep.next
    have hd := ends_deferrals hends
    exact hd
  | rs t _ _ _ _ _ =>
    replace hstep := LinkStep.rs_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    keep_deferrals
  | nud t _ ev _ =>
    replace hstep := LinkStep.nud_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain ⟨_, _, _, rfl⟩ := hstep.next_applyNud
    exact applyNud_deferrals _ _ _ _ _ _
  | resolve t _ =>
    replace hstep := LinkStep.resolve_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    keep_deferrals
  | send6 t f hop r w =>
    replace hstep := LinkStep.send6_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    have hrest := hstep.next
    by_cases hmc : isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest
      subst hrest
      split <;> rfl
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨en, m', -, -, -, -, rfl⟩ := hrest
      split <;> rfl
  | collect t _ =>
    replace hstep := LinkStep.collect_iff.mp hstep
    obtain ⟨en, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    keep_deferrals
  | evict t cl _ =>
    replace hstep := LinkStep.evict_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    have hb := hstep.body
    cases cl with
    | peer => rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (keep_deferrals)
    | send => rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> keep_deferrals
    | router => rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> keep_deferrals
  | retargetNa _ _ =>
    replace hstep := LinkStep.retargetNa_iff.mp hstep
    obtain ⟨_, _, hstep⟩ := hstep
    obtain rfl := hstep.next
    keep_deferrals
  | collectDest _ =>
    subst hstep
    keep_deferrals
  | collectRouter t _ =>
    replace hstep := LinkStep.collectRouter_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    keep_deferrals
  | routerExpires t _ =>
    replace hstep := LinkStep.routerExpires_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    keep_deferrals
  | age t _ _ =>
    replace hstep := LinkStep.age_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    keep_deferrals
  | address4 rq =>
    cases rq with
    | install _ =>
      subst hstep
      keep_deferrals
    | withdraw _ =>
      subst hstep
      keep_deferrals
  | request t _ _ _ =>
    obtain ⟨-, m, hmiss, hdisj⟩ := hstep
    rcases hdisj with ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, -, rfl⟩
    · keep_deferrals
    · keep_deferrals
  | confirm t _ =>
    obtain ⟨-, m, hmiss, hrest⟩ := hstep
    rcases hrest with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · keep_deferrals
    · keep_deferrals
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ =>
    obtain ⟨-, rfl⟩ := hstep
    keep_deferrals
  | deviceRefusedSend _ _ _ =>
    subst hstep
    keep_deferrals
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q dropped q' at hstep
    cases dropped with
    | dadNs t a =>
      replace hstep := LinkStepOwn.dadNs_iff.mp hstep
      obtain ⟨d, m, hstep⟩ := hstep
      have hmiss := hstep.missed
      obtain rfl := hstep.next
      keep_deferrals
    | keep => subst hstep; keep_deferrals
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _
    | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at hstep
      exact step_keeps_deferrals hstep (fun t h => by cases h)
  | up _ _ =>
    obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hstep
    keep_deferrals
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨-, rfl, -⟩ := hstep
    keep_deferrals
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

theorem runs_keeps_deferrals {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hruns : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hne : ∀ e ∈ es, ∀ t, e ≠ .deferred t) :
    q'.nd.deferrals = q.nd.deferrals := by
  induction hruns with
  | nil h => subst h; rfl
  | snoc _ hstep ih =>
    rw [step_keeps_deferrals hstep (hne _ (List.mem_append_right _ (List.mem_singleton_self _))),
      ih (fun e he => hne e (List.mem_append_left _ he))]

/-- Events that take no "later" from below record no deferral. -/
theorem no_deferred_of_flatMap_below {c : _root_.Link.Calls.Config} {es : List _root_.Link.Calls.Ev}
    {bs : List _root_.Link.Calls.Below} (hb : es.flatMap (_root_.Link.Calls.rfc c).below = bs)
    (hbs : _root_.Link.Calls.Below.later ∉ bs) : ∀ e ∈ es, ∀ t, e ≠ .deferred t := by
  rintro e he t rfl
  apply hbs
  rw [← hb]
  exact List.mem_flatMap.mpr ⟨_, he, by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]⟩

/-- Silent events record no deferral. -/
theorem no_deferred_of_below_nil {c : _root_.Link.Calls.Config} {es : List _root_.Link.Calls.Ev}
    (hb : ∀ e ∈ es, (_root_.Link.Calls.rfc c).below e = []) : ∀ e ∈ es, ∀ t, e ≠ .deferred t := by
  rintro e he t rfl
  have := hb _ he
  simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at this

end LinkLayerProgress
