import StackProofs.Acceptance.OnMemory
import CoreProofs.Lemmas.Loop.Admissible
import Library
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_drain_loop

/-! A finite run of lower emissions, including the final device answer. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue

variable {D : Type} {im : IpMemory}

/-- Each sent frame continues with the returned stack and device. The final
step keeps the writeback even when the device lends no frame. -/
inductive LowerDrain (driver : device.Device D) (now : time.Instant) :
    stackOn! lm im → D → Bool → stackOn! lm im → D → Bool → Bool → Prop
  | idle {s next : stackOn! lm im} {dev nextDev : D} {changed : Bool}
      (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev =
        ok (.Nothing, next, nextDev)) :
      LowerDrain driver now s dev changed next nextDev true changed
  | retry {s next : stackOn! lm im} {dev nextDev : D} {changed : Bool}
      (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev =
        ok (.Retry, next, nextDev)) :
      LowerDrain driver now s dev changed next nextDev true changed
  | blocked {s next : stackOn! lm im} {dev nextDev : D} {changed : Bool}
      (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev =
        ok (.Full, next, nextDev)) :
      LowerDrain driver now s dev changed next nextDev false changed
  | sent {s mid next : stackOn! lm im} {dev midDev nextDev : D} {changed continued finalChanged : Bool}
      (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev =
        ok (.Sent, mid, midDev))
      (rest : LowerDrain driver now mid midDev true next nextDev continued finalChanged) :
      LowerDrain driver now s dev changed next nextDev continued finalChanged

private theorem lower_drain_loop_of_run
    {driver : device.Device D} {now : time.Instant} {s next : stackOn! lm im}
    {dev nextDev : D} {changed continued finalChanged : Bool}
    (run : LowerDrain driver now s dev changed next nextDev continued finalChanged)
    (ifaceState : ifaceOn! lm im) :
    iface.egress.InterfaceOf.lower_drain_loop lm.mem im.mem driver dev
      { ifaceState with stack := s } now changed =
      ok (continued, ifaceState.now, ifaceState.cx, ifaceState.changed, ifaceState.local_turns, next, nextDev, finalChanged) := by
  induction run with
  | idle step | retry step | blocked step =>
    rw [iface.egress.InterfaceOf.lower_drain_loop.eq_def]
    simp only [step, Std.bind_ok, uncurry_apply_pair]
  | sent step _ ih =>
    rw [iface.egress.InterfaceOf.lower_drain_loop.eq_def]
    simp only [step, Std.bind_ok, uncurry_apply_pair]
    exact ih

/-- The translated lower drain executes every step of the finite run in
order and returns its device, stack and changed bit. -/
theorem lower_drain_of_run
    {driver : device.Device D} {now : time.Instant} {ifaceState : ifaceOn! lm im}
    {next : stackOn! lm im} {dev nextDev : D} {changed continued finalChanged : Bool}
    (run : LowerDrain driver now ifaceState.stack dev changed next nextDev continued finalChanged) :
    iface.egress.InterfaceOf.lower_drain lm.mem im.mem driver ifaceState now dev changed =
      ok (continued, { ifaceState with stack := next }, nextDev, finalChanged) := by
  unfold iface.egress.InterfaceOf.lower_drain
  have loop := lower_drain_loop_of_run run ifaceState
  have eta : { ifaceState with stack := ifaceState.stack } = ifaceState := by cases ifaceState; rfl
  rw [eta] at loop
  simp only [loop, Std.bind_ok, uncurry_apply_pair]

private theorem lower_drain_loop_to_run (driver : device.Device D) (now : time.Instant) :
    ∀ (dev : D) (s : ifaceOn! lm im) (changed : Bool) out,
      iface.egress.InterfaceOf.lower_drain_loop lm.mem im.mem driver dev s now changed = ok out →
      LowerDrain driver now s.stack dev changed out.2.2.2.2.2.1 out.2.2.2.2.2.2.1
        out.1 out.2.2.2.2.2.2.2 := by
  apply iface.egress.InterfaceOf.lower_drain_loop.fixpoint_induct lm.mem im.mem driver now
    (motive := fun loop => ∀ dev s changed out, loop dev s changed = ok out →
      LowerDrain driver now s.stack dev changed out.2.2.2.2.2.1 out.2.2.2.2.2.2.1
        out.1 out.2.2.2.2.2.2.2)
  · exact Loop.answers_admissible3 _
  · intro loop ih dev s changed out returned
    obtain ⟨⟨answer, next, nextDev⟩, step, rest⟩ := Library.bind_ok_inv returned
    cases answer
    case Sent =>
      change loop nextDev { s with stack := next } true = ok out at rest
      exact .sent step (ih nextDev { s with stack := next } true out rest)
    case Retry =>
      change ok (true, s.now, s.cx, s.changed, s.local_turns, next, nextDev, changed) = ok out at rest
      rw [ok.injEq] at rest
      subst out
      exact .retry step
    case Nothing =>
      change ok (true, s.now, s.cx, s.changed, s.local_turns, next, nextDev, changed) = ok out at rest
      rw [ok.injEq] at rest
      subst out
      exact .idle step
    case Full =>
      change ok (false, s.now, s.cx, s.changed, s.local_turns, next, nextDev, changed) = ok out at rest
      rw [ok.injEq] at rest
      subst out
      exact .blocked step

/-- Every returned lower drain follows a finite sequence of the actual
lower steps, including the last writeback when the device is full. -/
theorem lower_drain_to_run
    {driver : device.Device D} {now : time.Instant} {s out : ifaceOn! lm im}
    {dev nextDev : D} {changed continued finalChanged : Bool}
    (returned : iface.egress.InterfaceOf.lower_drain lm.mem im.mem driver s now dev changed =
      ok (continued, out, nextDev, finalChanged)) :
    LowerDrain driver now s.stack dev changed out.stack nextDev continued finalChanged := by
  unfold iface.egress.InterfaceOf.lower_drain at returned
  obtain ⟨⟨ready, time, cx, due, turns, stack, outDev, marked⟩, loop, result⟩ :=
    Library.bind_ok_inv returned
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at result
  obtain ⟨rfl, rfl, rfl, rfl⟩ := result
  exact lower_drain_loop_to_run driver now dev s changed _ loop

#print axioms lower_drain_of_run
#print axioms lower_drain_to_run

end StackGlue
