import RfcFormLinkCalls.Routers
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Progress.Agree
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own

/-! # Steps that keep the clock

This file: `runs_clock_const`, a run whose events are all timed at `t` (or untimed) keeps `q.arp.clock = t`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore
open LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

/-- Any single `Link.Calls.Step` whose RFC timestamp is `none` or `some t` preserves `q.arp.clock = t`. -/
private theorem step_clock_const {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev} {t : Nat}
    (hstep : _root_.Link.Calls.Step c q e q')
    (ht : (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t)
    (hclk : q.arp.clock = t) : q'.arp.clock = t := by
  have hte : ∀ t', (_root_.Link.Calls.rfc c).time e = some t' → t' = t := fun t' h => by
    rcases ht with h0 | h0 <;> rw [h0] at h
    · cases h
    · exact Option.some.inj h.symm
  cases e with
  | deferred t' => have ht' := hte t' rfl; obtain ⟨-, _, _, _, _, rfl⟩ := hstep; exact ht'
  | station se =>
    replace hstep := LinkStep.station_iff.mp hstep
    obtain ⟨arp', _, hstep⟩ := hstep
    have hse := hstep.station
    obtain rfl := hstep.next
    cases se with
    | arp _ _ t' _ _ =>
      have ht' : t' = t := hte t' rfl
      replace hse := LinkStationStep.arp_iff.mp hse; obtain rfl := hse.next; exact ht'
    | request t' _ _ _ _ =>
      have ht' : t' = t := hte t' rfl
      replace hse := LinkStationStep.request_iff.mp hse; obtain rfl := hse.next; exact ht'
    | flush t' _ _ =>
      have ht' : t' = t := hte t' rfl
      obtain ⟨-, -, -, rfl⟩ := hse; exact ht'
    | bad _ _ => obtain ⟨-, rfl⟩ := hse; exact hclk
    | ip _ _ _ => obtain ⟨-, -, -, rfl⟩ := hse; exact hclk
    | arpBad _ _ _ => obtain ⟨-, -, -, rfl⟩ := hse; exact hclk
    | arpIgnored _ _ => obtain ⟨-, -, -, rfl⟩ := hse; exact hclk
    | reply _ _ => replace hse := LinkStationStep.reply_iff.mp hse; obtain ⟨_, _, hse⟩ := hse; obtain rfl := hse.next; exact hclk
    | send _ _ => obtain ⟨-, rfl⟩ := hse; exact hclk
    | taken => subst hse; exact hclk
    | forget _ _ => obtain ⟨-, -, rfl⟩ := hse; exact hclk
  | ipv6DisabledDrop _ _ => replace hstep := LinkStep.ipv6DisabledDrop_iff.mp hstep; obtain rfl := hstep.next; exact hclk
  | tick t' => have ht' := hte t' rfl; obtain ⟨-, _, _, rfl⟩ := hstep; exact ht'
  | arpResolutionFailed _ => replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep; obtain rfl := hstep.next; exact hclk
  | nd _ _ t' _ _ out _ _ =>
    have ht' := hte t' rfl
    cases out with
    | discard => replace hstep := LinkStep.nd_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.discard_next; exact ht'
    | accept _ _ => replace hstep := LinkStep.nd_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain ⟨_, -, -, rfl⟩ := hstep.outcome; exact ht'
    | routerRedirect => replace hstep := LinkStep.nd_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; have hfalse := hstep.outcome; exact hfalse.elim
  | na t' _ _ _ _ _ _ _ => have ht' := hte t' rfl; replace hstep := LinkStep.na_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact ht'
  | dropUnresolvedNa t' _ => have ht' := hte t' rfl; replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact ht'
  | expireUnresolvedAnycastNa t' _ => have ht' := hte t' rfl; replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact ht'
  | ns t' _ _ _ _ _ _ _ => have ht' := hte t' rfl; replace hstep := LinkStep.ns_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact ht'
  | nsUnsendable t' _ _ => have ht' := hte t' rfl; replace hstep := LinkStep.nsUnsendable_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact ht'
  | nsEnds t' _ => have ht' := hte t' rfl; replace hstep := LinkStep.nsEnds_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact ht'
  | dadNs t' _ _ _ _ _ _ => have ht' := hte t' rfl; replace hstep := LinkStep.dadNs_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact ht'
  | dadEnd t' _ => have ht' := hte t' rfl; replace hstep := LinkStep.dadEnd_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact ht'
  | rs t' _ _ _ _ _ => have ht' := hte t' rfl; replace hstep := LinkStep.rs_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact ht'
  | nud t' _ _ _ => have ht' := hte t' rfl; replace hstep := LinkStep.nud_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain ⟨_, _, _, rfl⟩ := hstep.next_applyNud; exact ht'
  | resolve t' _ => have ht' := hte t' rfl; replace hstep := LinkStep.resolve_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact ht'
  | send6 t' _ _ _ _ =>
    have ht' := hte t' rfl
    replace hstep := LinkStep.send6_iff.mp hstep
    obtain ⟨_, hstep⟩ := hstep
    have hbr := hstep.next
    split_ifs at hbr
    · subst hbr; split_ifs <;> exact ht'
    · obtain ⟨_, _, -, -, -, -, rfl⟩ := hbr; split_ifs <;> exact ht'
  | collect t' _ => have ht' := hte t' rfl; replace hstep := LinkStep.collect_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact ht'
  | evict t' cl _ =>
    have ht' := hte t' rfl
    replace hstep := LinkStep.evict_iff.mp hstep
    obtain ⟨_, hstep⟩ := hstep
    have hb := hstep.body
    cases cl with
    | peer => rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (exact ht')
    | send => rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ht'
    | router => rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ht'
  | retargetNa _ _ => replace hstep := LinkStep.retargetNa_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact hclk
  | collectDest _ => subst hstep; exact hclk
  | collectRouter t' _ => have ht' := hte t' rfl; replace hstep := LinkStep.collectRouter_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain ⟨_, _, rfl⟩ := hstep.next_eq; exact ht'
  | routerExpires t' _ => have ht' := hte t' rfl; replace hstep := LinkStep.routerExpires_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain ⟨_, _, rfl⟩ := hstep.next_eq; exact ht'
  | age t' _ _ => have ht' := hte t' rfl; replace hstep := LinkStep.age_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact ht'
  | address4 rq =>
    cases rq with
    | install _ => subst hstep; split_ifs <;> exact hclk
    | withdraw _ => subst hstep; exact hclk
  | request t' _ _ _ =>
    have ht' := hte t' rfl
    obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, -, rfl⟩⟩ := hstep <;> exact ht'
  | confirm t' _ =>
    have ht' := hte t' rfl
    obtain ⟨-, _, -, ⟨_, -, rfl⟩ | ⟨-, rfl⟩⟩ := hstep <;> exact ht'
  | queryReport _ _ => obtain ⟨-, rfl⟩ := hstep; exact hclk
  | queryParameters _ => obtain ⟨-, rfl⟩ := hstep; exact hclk
  | sendRefused _ _ _ => obtain ⟨-, rfl⟩ := hstep; exact hclk
  | deviceRefusedSend _ _ _ => subst hstep; exact hclk
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q dropped q' at hstep
    by_cases hdn : ∃ t' a, dropped = .dadNs t' a
    · obtain ⟨t', a, rfl⟩ := hdn
      replace hstep := LinkStepOwn.dadNs_iff.mp hstep
      obtain ⟨d, m, hstep⟩ := hstep
      obtain rfl := hstep.next
      exact hte t' rfl
    have hnd : ∀ t' a, dropped ≠ .dadNs t' a := fun t' a h => hdn ⟨t', a, h⟩
    rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ hnd] at hstep
    cases hto : dropped.toEv with
    | none => rw [hto] at hstep; subst hstep; exact hclk
    | some ev =>
      rw [hto] at hstep
      have hce := LinkLayerProgress.step_clock_eq hstep
      have htm : (_root_.Link.Calls.rfc c).time ev = dropped.time := by
        rw [_root_.Link.Calls.ownRefused_time_eq c _ hnd, hto]
      rw [hce, htm]
      cases hdt : dropped.time with
      | none => exact hclk
      | some t' => exact hte t' (by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using hdt)
  | up _ _ => obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hstep; exact hclk
  | bareIpIn _ _ | bareIpOut _ => obtain ⟨-, rfl, -⟩ := hstep; exact hclk

/-- Any run whose events all have timestamp `none` or `some t` preserves `q.arp.clock = t`. -/
theorem runs_clock_const {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev} {t : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (ht : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t)
    (hclk : q.arp.clock = t) : q'.arp.clock = t := by
  induction hrun with
  | nil h => subst h; exact hclk
  | snoc _ hstep ih =>
    have hprev := ih (fun e he => ht e (List.mem_append_left _ he))
    exact step_clock_const hstep (ht _ (List.mem_append_right _ (List.mem_singleton_self _))) hprev

end LinkLayerNdBridge
