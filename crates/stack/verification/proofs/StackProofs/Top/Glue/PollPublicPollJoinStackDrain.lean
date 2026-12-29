import LinkLayer.Top.Deps.Wrap
import StackProofs.Top.Glue.PollPublicPollJoinSteps
import StackProofs.Top.Glue.LowerDrain
import StackProofs.Top.Glue.LowerStepNothing
import StackProofs.Top.Glue.PollNativeLowerQuietCache
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Top.Glue.PollLowerStepReplay

/-! # What a lower drain that goes on leaves

Its last step found nothing to send. That step brought Link to the time of the call and
read IP's route cache at that time. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section LinkClock

variable {im : IpMemory}

/-- Link is at least at the time of the stack's calls. -/
def LinkAtCall (s : stackOn! lm im) : Prop := (Machines.callNow s.last_now).val ≤ s.link.now.val

private theorem prepare_link_at_call {s mid : stackOn! lm im} {o : Option tx.LinkPlan}
    (run : tx.Stack.prepare_link lm.mem im.mem s = ok (o, mid)) : LinkAtCall mid ∧ mid.last_now = s.last_now := by
  obtain ⟨clock, _, _, prepared, _⟩ := prepare_link_spec run
  refine ⟨?_, clock⟩
  unfold LinkAtCall
  rw [clock, Machines.callNow_val]
  exact LinkLayerTop.prepare_now_ge prepared

private theorem prepare_lower_ip_at_call {s next : stackOn! lm im} (caught : LinkAtCall s)
    (run : tx.Stack.prepare_lower_ip lm.mem im.mem s = ok (none, next)) : LinkAtCall next := by
  unfold tx.Stack.prepare_lower_ip at run
  obtain ⟨⟨answer, afterIp⟩, prep, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases answer with
  | none =>
    cases Library.ok_inj run
    rw [StackEffect.Tx.prepare_ip_eq] at prep
    obtain ⟨⟨header, _⟩, _, prep⟩ := Library.bind_ok_inv prep
    cases header with
    | none => cases Library.ok_inj prep; exact caught
    | some _ =>
      obtain ⟨_, _, prep⟩ := Library.bind_ok_inv prep
      obtain ⟨_, _, prep⟩ := Library.bind_ok_inv prep
      obtain ⟨_, _, prep⟩ := Library.bind_ok_inv prep
      cases (Library.ok_pair_inj prep).1
  | some step =>
    cases step with
    | Emit _ => cases (Library.ok_pair_inj run).1
    | DrainLink retry =>
      obtain ⟨⟨offer, afterLink⟩, link, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨now, _⟩ := prepare_link_at_call link
      obtain ⟨afterRetry, retried, run⟩ := Library.bind_ok_inv run
      have kept : afterRetry.last_now = afterLink.last_now ∧ afterRetry.link = afterLink.link := by
        cases retry with
        | none => cases Library.ok_inj retried; exact ⟨rfl, rfl⟩
        | some choice =>
          obtain ⟨⟨waited, _⟩, wait, retried⟩ := Library.bind_ok_inv retried
          simp only [uncurry_apply_pair] at retried
          obtain ⟨_, _, retried⟩ := Library.bind_ok_inv retried
          cases Library.ok_inj retried
          have same : waited = afterLink := by
            cases offer <;> cases choice <;>
              simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte, Bool.false_eq_true, Std.bind_ok] at wait
            all_goals first
              | exact (Library.ok_pair_inj wait).1.symm
              | (obtain ⟨_, _, wait⟩ := Library.bind_ok_inv wait
                 obtain ⟨_, _, wait⟩ := Library.bind_ok_inv wait
                 exact (Library.ok_pair_inj wait).1.symm)
          rw [same]; exact ⟨rfl, rfl⟩
      cases offer with
      | none =>
        cases Library.ok_inj run
        unfold LinkAtCall
        rw [kept.1, kept.2]
        exact now
      | some _ => cases (Library.ok_pair_inj run).1

/-- A preparation that offers nothing brought Link to the time of the call. -/
theorem prepare_lower_none_at_call {s next : stackOn! lm im}
    (run : tx.Stack.prepare_lower lm.mem im.mem s = ok (none, next)) : LinkAtCall next := by
  unfold tx.Stack.prepare_lower at run
  obtain ⟨drainLink, _, run⟩ := Library.bind_ok_inv run
  cases drainLink with
  | true =>
    simp only [↓reduceIte] at run
    unfold tx.Stack.prepare_lower_link at run
    obtain ⟨⟨offer, afterLink⟩, link, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨now, _⟩ := prepare_link_at_call link
    cases offer with
    | some _ => cases (Library.ok_pair_inj run).1
    | none =>
      obtain ⟨drainIp, _, run⟩ := Library.bind_ok_inv run
      cases drainIp with
      | true => exact prepare_lower_ip_at_call now run
      | false =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact now
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨link, advanced, run⟩ := Library.bind_ok_inv run
    have now : LinkAtCall { s with link } := by
      rw [LinkEffect.advance_eq] at advanced
      cases Library.ok_inj advanced
      change (Machines.callNow s.last_now).val ≤ (LinkEffect.advancedNow s.link.now s.last_now).val
      rw [LinkEffect.advancedNow_val, Machines.callNow_val]
      omega
    obtain ⟨drainIp, _, run⟩ := Library.bind_ok_inv run
    cases drainIp with
    | true => exact prepare_lower_ip_at_call now run
    | false =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact now

/-- The last step of a drain that goes on. -/
theorem _root_.StackGlue.LowerDrain.last_step {D : Type} {driver : device.Device D} {now : time.Instant} {s next : stackOn! lm im}
    {dev nextDev : D} {marked changed : Bool} (run : LowerDrain driver now s dev marked next nextDev true changed)
    (ready : LowerStackReady s) : ∃ mid midDev, LowerStackReady mid ∧ mid.last_now = s.last_now ∧
      iface.egress.InterfaceOf.lower_step lm.mem im.mem driver mid now midDev = ok (.Nothing, next, nextDev) := by
  obtain ⟨continued, going, again⟩ : ∃ continued, true = continued ∧
      LowerDrain driver now s dev marked next nextDev continued changed := ⟨_, rfl, run⟩
  clear run
  induction again with
  | idle step => exact ⟨_, _, ready, rfl, step⟩
  | retry step => exact absurd rfl (lower_step_ne_retry step)
  | blocked => cases going
  | sent step _ ih =>
    obtain ⟨midReady, same⟩ := lower_step_keeps_ready step ready
    obtain ⟨mid, midDev, lastReady, clock, last⟩ := ih midReady going
    exact ⟨mid, midDev, lastReady, clock.trans same, last⟩

end LinkClock

variable {p : PublicProfile}

theorem public_drain_ready_law (p : PublicProfile) {before : p.State} {now : time.Instant} {stack : stackOn! p.link p.ip}
    {dev : p.D} {marked changed : Bool} {m : PublicModel p}
    (run : LowerDrain p.driver now before.ifaceState.stack before.dev marked stack dev true changed)
    (ready : LowerStackReady before.ifaceState.stack)
    (maxTime : before.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (at_ : PublicPollAt p ⟨{ before.ifaceState with stack }, dev, before.sockets⟩ m) :
    PublicTurnReady p ⟨{ before.ifaceState with stack }, dev, before.sockets⟩ m := by
  obtain ⟨mid, _, midReady, clock, last⟩ := run.last_step ready
  have bound : mid.ip.host.now.val ≤ callTime mid.last_now := by
    have top := (callNow_eq_of_le_max_instant_ms (clock ▸ maxTime)).1
    exact Nat.le_min.mpr ⟨midReady.ipClock, Nat.le_sub_one_of_lt (midReady.ipClock.trans_lt top)⟩
  refine ⟨(lower_step_nothing_last6_fresh bound last).2, ?_⟩
  rcases at_.lower.lower with staged | aligned
  · have caught := prepare_lower_none_at_call (lower_step_nothing_prepared last)
    have late := m.base.linkClock.clock_le staged.link
    exact ⟨m.base.linkClock.to_rel staged.link (UScalar.eq_of_val_eq (Nat.le_antisymm late (staged.targetTime.trans caught))),
      staged.ip, staged.clock⟩
  · exact aligned

#print axioms public_drain_ready_law

end StackGlue.Poll
