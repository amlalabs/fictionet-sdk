import RfcFormLinkCalls.Routers
import LinkLayer.Lemmas.Progress.Deadline

/-! # Where a missed deadline comes from

`step_missed_from`: an event leaves a deadline missed only if one was missed before it, or if one
had passed at the event's own time. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

theorem ends_missed {c : _root_.Link.Calls.Config} {n n' : _root_.Link.Calls.NdState}
    {a v} (h : n.Ends c a v n') : n'.missedDeadline = n.missedDeadline := by
  obtain ⟨own', reports, -, rfl⟩ := h
  rfl

theorem accepts_missed {c : _root_.Link.Calls.Config} {n n' : _root_.Link.Calls.NdState}
    {t ip icmp body os declined}
    {selected : Option Ip6}
    (h : _root_.Link.Calls.Accepts c n t ip icmp body os n' declined selected) :
    n'.missedDeadline = n.missedDeadline := by
  have obs : ∀ (t : Nat) (a : Ip6) (en : Option Entry) (d : Bool),
      (n.observe t a en d).missedDeadline = n.missedDeadline := fun t a en d => _root_.Link.Calls.NdState.observe_missedDeadline n t a en d
  cases body with
  | ns target =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    split at h
    · split at h
      · exact h.elim
      · split at h
        · split at h
          · rw [h]
          · exact ends_missed h
        · split at h
          · rw [h]; rfl
          · exact (ends_missed h).trans rfl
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
      · exact ends_missed h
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

theorem step_missed_from {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (hm : q'.nd.missedDeadline = true) :
    q.nd.missedDeadline = true ∨ ∃ t, (_root_.Link.Calls.rfc c).time e = some t ∧ q.nd.Overdue c t := by
  cases e with
  | station se =>
    replace hstep := LinkStep.station_iff.mp hstep
    obtain ⟨arp', m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    cases se with
    | arp _ _ t _ _ | request t _ _ _ _ | flush t _ _ =>
      exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
    | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ | reply _ _ | send _ _ | taken | forget _ _ =>
      exact .inl (by simpa [hmiss] using hm)
  | ipv6DisabledDrop _ _ =>
    replace hstep := LinkStep.ipv6DisabledDrop_iff.mp hstep
    obtain rfl := hstep.next
    exact .inl hm
  | deferred t =>
    obtain ⟨-, m, hmiss, src, -, rfl⟩ := hstep
    exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | tick t =>
    obtain ⟨-, m, hmiss, rfl⟩ := hstep
    exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | arpResolutionFailed _ =>
    replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep
    obtain rfl := hstep.next
    exact .inl hm
  | nd _ _ t _ _ out _ _ =>
    replace hstep := LinkStep.nd_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    have hrest := hstep.outcome
    cases out with
    | discard =>
      obtain rfl := hstep.discard_next
      exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
    | accept body os =>
      obtain ⟨n', accepted, -, rfl⟩ := hrest
      have either : n'.missedDeadline = true ∨ m = true := by simpa using hm
      rw [accepts_missed accepted] at either
      exact either.elim .inl fun hm => (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.na_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | dropUnresolvedNa t _ =>
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | expireUnresolvedAnycastNa t _ =>
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | ns t _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.ns_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | nsUnsendable t _ _ =>
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | nsEnds t _ =>
    replace hstep := LinkStep.nsEnds_iff.mp hstep
    obtain ⟨m, _, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | dadNs t _ _ _ _ _ _ =>
    replace hstep := LinkStep.dadNs_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | dadEnd t _ =>
    replace hstep := LinkStep.dadEnd_iff.mp hstep
    obtain ⟨d, n', m, hstep⟩ := hstep
    have hmiss := hstep.missed
    have ends := hstep.ends
    obtain rfl := hstep.next
    have either : n'.missedDeadline = true ∨ m = true := by simpa using hm
    rw [ends_missed ends] at either
    exact either.elim .inl fun hm => (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | rs t _ _ _ _ _ =>
    replace hstep := LinkStep.rs_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | nud t _ ev _ =>
    replace hstep := LinkStep.nud_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain ⟨_, _, _, rfl⟩ := hstep.next_applyNud
    exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | resolve t _ =>
    replace hstep := LinkStep.resolve_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | send6 t f hop r w =>
    replace hstep := LinkStep.send6_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    have hrest := hstep.next
    by_cases hmc : isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest
      subst hrest
      exact (hmiss.mp (by split at hm <;> simpa using hm)).imp_right fun od => ⟨_, rfl, od⟩
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨en, m', -, -, -, -, rfl⟩ := hrest
      rw [act_missedDeadline, setEntry_missedDeadline] at hm
      exact (hmiss.mp (by split at hm <;> simpa using hm)).imp_right fun od => ⟨_, rfl, od⟩
  | collect t _ =>
    replace hstep := LinkStep.collect_iff.mp hstep
    obtain ⟨en, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | evict t cl _ =>
    replace hstep := LinkStep.evict_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    have hb := hstep.body
    cases cl with
    | peer => rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
    | send => rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
    | router => rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | retargetNa _ _ =>
    replace hstep := LinkStep.retargetNa_iff.mp hstep
    obtain ⟨_, _, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact .inl hm
  | collectDest _ =>
    subst hstep
    exact .inl hm
  | collectRouter t _ =>
    replace hstep := LinkStep.collectRouter_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | routerExpires t _ =>
    replace hstep := LinkStep.routerExpires_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | age t _ _ =>
    replace hstep := LinkStep.age_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | address4 rq =>
    cases rq with
    | install _ =>
      subst hstep
      split at hm <;> exact .inl hm
    | withdraw _ =>
      subst hstep
      exact .inl hm
  | request t _ _ _ =>
    obtain ⟨-, m, hmiss, hdisj⟩ := hstep
    rcases hdisj with ⟨-, -, -, rfl⟩ | ⟨-, -, _, -, -, rfl⟩
    · exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
    · exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | confirm t _ =>
    obtain ⟨-, m, hmiss, hrest⟩ := hstep
    rcases hrest with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
    · exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ =>
    obtain ⟨-, rfl⟩ := hstep
    exact .inl hm
  | deviceRefusedSend _ _ _ =>
    subst hstep
    exact .inl hm
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q dropped q' at hstep
    cases dropped with
    | dadNs t a =>
      replace hstep := LinkStepOwn.dadNs_iff.mp hstep
      obtain ⟨d, m, hstep⟩ := hstep
      have hmiss := hstep.missed
      obtain rfl := hstep.next
      exact (hmiss.mp hm).imp_right fun od => ⟨_, rfl, od⟩
    | keep => subst hstep; exact .inl hm
    | reply r w =>
      exact step_missed_from (e := .station (.reply r w))
        ((_root_.Link.Calls.stepOwn_iff_step _ _ _ _ fun _ _ h => by cases h).mp hstep) hm
    | request t target req r w =>
      exact step_missed_from (e := .station (.request t target req r w))
        ((_root_.Link.Calls.stepOwn_iff_step _ _ _ _ fun _ _ h => by cases h).mp hstep) hm
    | na t s rep opts ip icmp r w =>
      exact step_missed_from (e := .na t s rep opts ip icmp r w)
        ((_root_.Link.Calls.stepOwn_iff_step _ _ _ _ fun _ _ h => by cases h).mp hstep) hm
    | ns t target act opts ip icmp r w =>
      exact step_missed_from (e := .ns t target act opts ip icmp r w)
        ((_root_.Link.Calls.stepOwn_iff_step _ _ _ _ fun _ _ h => by cases h).mp hstep) hm
    | rs t opts ip icmp r w =>
      exact step_missed_from (e := .rs t opts ip icmp r w)
        ((_root_.Link.Calls.stepOwn_iff_step _ _ _ _ fun _ _ h => by cases h).mp hstep) hm
  | up _ _ =>
    obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hstep
    exact .inl hm
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨-, rfl, -⟩ := hstep
    exact .inl hm
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

end LinkLayerProgress
