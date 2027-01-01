import IpLayer.Top.Ready
import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Tx.Memory
import CoreProofs.Lemmas.Loop.Admissible
import Library
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_drain_loop

/-! A finite run of lower emissions, including the final device answer. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue

variable {D : Type} {im : IpMemory}

/-- Every place of IP for a reply is taken, and IP has a message to send now. -/
def Pressed (s : stackOn! lm im) : Prop :=
  s.ip.host.icmp.most ≤ s.ip.host.icmp.len ∧ Ip.ready (ipMem im) s.ip s.last_now = ok true

/-- IP has a place for a reply, or no message to send now. -/
def Eased (s : stackOn! lm im) : Prop :=
  s.ip.host.icmp.len < s.ip.host.icmp.most ∨ Ip.ready (ipMem im) s.ip s.last_now = ok false

theorem Eased.not_pressed {s : stackOn! lm im} (eased : Eased s) : ¬ Pressed s
  | ⟨full, ready⟩ => eased.elim (Nat.not_lt.mpr full) fun not => Bool.noConfusion (Library.ok_inj (not.symm.trans ready))

theorem Eased.of_not_pressed {s : stackOn! lm im} (runs : ∃ ready, Ip.ready (ipMem im) s.ip s.last_now = ok ready) (not : ¬ Pressed s) :
    Eased s := by
  obtain ⟨ready, runs⟩ := runs
  cases ready with
  | false => exact .inr runs
  | true => exact .inl (Nat.lt_of_not_le fun full => not ⟨full, runs⟩)

/-- The drain goes on after a step that answered `went` and left `after`. -/
def GoesOn (went : iface.Went) (after : stackOn! lm im) : Prop :=
  went = .Sent ∨ went = .Nothing ∧ Pressed after

/-- Each frame sent, and each message given up while IP is pressed, continues with the returned stack and device. The final
step keeps the writeback even when the device lends no frame. -/
inductive LowerDrain (driver : device.Device D) (now : fictionet_core.Time) :
    stackOn! lm im → D → Bool → stackOn! lm im → D → Bool → Bool → Prop
  | idle {s next : stackOn! lm im} {dev nextDev : D} {changed : Bool}
      (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev =
        ok (.Nothing, next, nextDev))
      (eased : Eased next) :
      LowerDrain driver now s dev changed next nextDev true changed
  | dropped {s mid next : stackOn! lm im} {dev midDev nextDev : D} {changed continued finalChanged : Bool}
      (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev =
        ok (.Nothing, mid, midDev))
      (pressed : Pressed mid)
      (rest : LowerDrain driver now mid midDev changed next nextDev continued finalChanged) :
      LowerDrain driver now s dev changed next nextDev continued finalChanged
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

/-- After a step that sent nothing the drain goes on where IP is pressed, and stops where it is eased. -/
private theorem goes_on_ran {R : Type} {s : stackOn! lm im} {stop go : Result R} {out : R} :
    (do
      let full ← icmp.Icmp.is_full (ipMem im) s.ip.host.icmp
      if full then do
        let ready ← tx.Stack.ip_ready lm.mem im.mem s
        if ready then go else stop
      else stop) = ok out ↔ Pressed s ∧ go = ok out ∨ Eased s ∧ stop = ok out := by
  obtain ⟨full, asked, is⟩ := IpEffect.full_runs (mem := ipMem im) s.ip.host.icmp
  simp only [asked, tx.Stack.ip_ready, Std.bind_ok, Pressed, Eased, ← is]
  cases full with
  | false => simp_all
  | true =>
    have full : ¬ s.ip.host.icmp.len < s.ip.host.icmp.most := Nat.not_lt.mpr (is.mp rfl)
    cases Ip.ready (ipMem im) s.ip s.last_now with
    | ret ready => cases ready <;> simp [full]
    | _ => simp [full]

private theorem lower_drain_loop_of_run
    {driver : device.Device D} {now : fictionet_core.Time} {s next : stackOn! lm im}
    {dev nextDev : D} {changed continued finalChanged : Bool}
    (run : LowerDrain driver now s dev changed next nextDev continued finalChanged)
    (ifaceState : ifaceOn! lm im) :
    iface.egress.InterfaceOf.lower_drain_loop lm.mem im.mem driver dev
      { ifaceState with stack := s } now changed =
      ok (continued, ifaceState.now, ifaceState.cx, ifaceState.changed, ifaceState.local_turns, next, nextDev, finalChanged) := by
  induction run with
  | idle step eased =>
    rw [iface.egress.InterfaceOf.lower_drain_loop.eq_def]
    simp only [step, Std.bind_ok, uncurry_apply_pair]
    exact goes_on_ran.mpr (.inr ⟨eased, rfl⟩)
  | dropped step pressed _ ih =>
    rw [iface.egress.InterfaceOf.lower_drain_loop.eq_def]
    simp only [step, Std.bind_ok, uncurry_apply_pair]
    exact goes_on_ran.mpr (.inl ⟨pressed, ih⟩)
  | retry step | blocked step =>
    rw [iface.egress.InterfaceOf.lower_drain_loop.eq_def]
    simp only [step, Std.bind_ok, uncurry_apply_pair]
  | sent step _ ih =>
    rw [iface.egress.InterfaceOf.lower_drain_loop.eq_def]
    simp only [step, Std.bind_ok, uncurry_apply_pair]
    exact ih

/-- The translated lower drain executes every step of the finite run in
order and returns its device, stack and changed bit. -/
theorem lower_drain_of_run
    {driver : device.Device D} {now : fictionet_core.Time} {ifaceState : ifaceOn! lm im}
    {next : stackOn! lm im} {dev nextDev : D} {changed continued finalChanged : Bool}
    (run : LowerDrain driver now ifaceState.stack dev changed next nextDev continued finalChanged) :
    iface.egress.InterfaceOf.lower_drain lm.mem im.mem driver ifaceState now dev changed =
      ok (continued, { ifaceState with stack := next }, nextDev, finalChanged) := by
  unfold iface.egress.InterfaceOf.lower_drain
  have loop := lower_drain_loop_of_run run ifaceState
  have eta : { ifaceState with stack := ifaceState.stack } = ifaceState := by cases ifaceState; rfl
  rw [eta] at loop
  simp only [loop, Std.bind_ok, uncurry_apply_pair]

private theorem lower_drain_loop_to_run (driver : device.Device D) (now : fictionet_core.Time) :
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
      obtain ⟨pressed, rest⟩ | ⟨eased, rest⟩ := goes_on_ran.mp rest
      · exact .dropped step pressed (ih nextDev { s with stack := next } changed out rest)
      · cases Library.ok_inj rest; exact .idle step eased
    case Full =>
      change ok (false, s.now, s.cx, s.changed, s.local_turns, next, nextDev, changed) = ok out at rest
      rw [ok.injEq] at rest
      subst out
      exact .blocked step

/-- Every returned lower drain follows a finite sequence of the actual
lower steps, including the last writeback when the device is full. -/
theorem lower_drain_to_run
    {driver : device.Device D} {now : fictionet_core.Time} {s out : ifaceOn! lm im}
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
