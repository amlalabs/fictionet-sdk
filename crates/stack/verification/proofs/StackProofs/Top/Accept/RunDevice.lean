import StackProofs.Effect.Iface.ImplNow
import StackProofs.Top.Accept.RunSteps
import StackProofs.Top.Accept.DeviceClock
import StackProofs.Top.Glue.PollAsksCall

/-! # The whole-stack statement, the device part of a step, for the lists of the run

The clause is `StepOf.device` (Acceptance/ProgramCall.lean): at the clock the interface shows after
the call, a poll received all the device had and then asked for room and sent; `poll_egress` only
asked and sent; `poll_ingress_single` received once; no other call took the device.

Here the frames read, the frames written and the lengths refused are those of the device calls the
code of the call leaves on the recording device (`PublicCall.DeviceOrder`, one list), read as native
calls (`PublicDeviceOrder`): `readIn`, `wroteIn`, `refusedIn` of RunSteps.lean. So the refused
lengths are the asks of the run the device did not meet, and no other list. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

section

variable {D : Type} {driver : device.Device D} {now : fictionet_core.Time}

/-- Device calls that are all asks for room, each at `now`, are the text's `Sends`: the lengths
not met are the refused ones, the frames written are the sent ones. None of them reads a frame. -/
theorem sends_of_order {dev out : D} {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)}
    (order : PublicDeviceOrder driver dev entries calls out) (asks : PublicDeviceCall.AsksOnly calls)
    (times : ∀ call ∈ calls, call.now = now) :
    Sends driver now dev (refusedIn calls) (wroteIn calls) out ∧ readIn calls = [] := by
  induction order with
  | done dev => exact ⟨.nothing dev, rfl⟩
  | nothing _ _ _ =>
    rcases asks _ (List.Mem.head _) with ⟨_, _, same⟩ | ⟨_, _, same⟩ <;> cases same
  | received _ _ _ _ =>
    rcases asks _ (List.Mem.head _) with ⟨_, _, same⟩ | ⟨_, _, same⟩ <;> cases same
  | @noRoom dev out at_ len raw back entries calls transmit unavailable _ ih =>
    obtain rfl : at_ = now := times _ (List.Mem.head _)
    obtain ⟨sends, read⟩ := ih (fun call here => asks call (List.Mem.tail _ here))
      (fun call here => times call (List.Mem.tail _ here))
    refine ⟨.refused transmit ?_ sends, read⟩
    intro buf lent
    rcases unavailable with none_ | ⟨short, some_, less⟩
    · rw [none_] at lent; cases lent
    · rw [some_] at lent; cases lent; exact less
  | @wrote dev next out at_ len buffer emitted written back write entries calls transmit enough length filled send
      same _ ih =>
    obtain rfl : at_ = now := times _ (List.Mem.head _)
    obtain ⟨sends, read⟩ := ih (fun call here => asks call (List.Mem.tail _ here))
      (fun call here => times call (List.Mem.tail _ here))
    have fit : emitted.length ≤ buffer.length := by scalar_tac
    have long : emitted.length = len.val := by scalar_tac
    have first : wroteIn (.wrote at_ write :: calls) = emitted.val :: wroteIn calls := by
      simp only [wroteIn, List.filterMap_cons, same]
    rw [first]
    refine ⟨.sent transmit enough length ?_ send sends, read⟩
    rw [filled, grantWriteback_val fit, long]

theorem readIn_append (first second : List (PublicDeviceCall D)) :
    readIn (first ++ second) = readIn first ++ readIn second := List.filterMap_append

theorem wroteIn_append (first second : List (PublicDeviceCall D)) :
    wroteIn (first ++ second) = wroteIn first ++ wroteIn second := List.filterMap_append

theorem refusedIn_append (first second : List (PublicDeviceCall D)) :
    refusedIn (first ++ second) = refusedIn first ++ refusedIn second := List.filterMap_append

/-- The calls of the receive part of a poll: the frames, and nothing asked. -/
theorem received_lists (limit : Usize) (frames : List (Slice U8)) :
    readIn (frames.map (PublicDeviceCall.received (D := D) now limit) ++ [.nothing now]) = frames.map (·.val) ∧
      wroteIn (frames.map (PublicDeviceCall.received (D := D) now limit) ++ [.nothing now]) = [] ∧
      refusedIn (frames.map (PublicDeviceCall.received (D := D) now limit) ++ [.nothing now]) = [] := by
  induction frames with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons frame rest ih =>
    obtain ⟨read, wrote, refused⟩ := ih
    exact ⟨congrArg (frame.val :: ·) read, wrote, refused⟩

end

variable {p : PublicProfile}

/-- **`poll`**: it receives all the device has, then asks and sends. -/
theorem run_poll_device {before next : p.State} {m : PublicModel p} {timestamp : fictionet_core.Time}
    {answer : iface.PollResult}
    {ran : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, next.toTuple)}
    (reached : PublicReached p before m) {entries : List (PublicDeviceEntry p.D)}
    {calls : List (PublicDeviceCall p.D)}
    (order : (PublicCall.poll (p := p) (before := before) timestamp answer next ran).DeviceOrder entries)
    (native : PublicDeviceOrder p.driver before.dev entries calls next.dev) :
    ∃ clock, iface.InterfaceOf.impl.now p.link.mem p.ip.mem next.ifaceState = ok clock ∧
      OnTheDevice (PublicCall.poll (p := p) (before := before) timestamp answer next ran) clock
        (readIn calls) (refusedIn calls) (wroteIn calls) := by
  obtain ⟨input, frames, rxEntries, loopEntries, loopCalls, began, trace, rxOrder, loopOrder, asks, times, whole⟩ :=
    PublicCall.poll_asks ran 0#usize
  obtain rfl := order.unique whole
  obtain ⟨read, wrote, refused⟩ := deviceLists_unique native (rxOrder.append loopOrder)
  obtain ⟨sends, none_⟩ := sends_of_order loopOrder asks times
  obtain ⟨rxRead, rxWrote, rxRefused⟩ := received_lists (D := p.D) (now := input.now) 0#usize frames
  refine ⟨next.ifaceState.now, StackEffect.impl_now_eq _, ?_⟩
  rw [poll_clock reached.lower.ready ran began, read, wrote, refused]
  rw [readIn_append, refusedIn_append, wroteIn_append, rxRead, rxWrote, rxRefused, none_,
    List.append_nil, List.nil_append, List.nil_append]
  exact (show ∃ middle, Receives p.driver input.now before.dev (frames.map (·.val)) middle ∧
      Sends p.driver input.now middle _ _ next.dev from ⟨input.state.dev, receives_of_trace trace, sends⟩)

/-- **`poll_egress`**: it only asks and sends. -/
theorem run_poll_egress_device {before next : p.State} {m : PublicModel p} {timestamp : fictionet_core.Time}
    {answer : iface.PollResult}
    {ran : iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)}
    (reached : PublicReached p before m) {entries : List (PublicDeviceEntry p.D)}
    {calls : List (PublicDeviceCall p.D)}
    (order : (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran).DeviceOrder entries)
    (native : PublicDeviceOrder p.driver before.dev entries calls next.dev) :
    ∃ clock, iface.InterfaceOf.impl.now p.link.mem p.ip.mem next.ifaceState = ok clock ∧
      OnTheDevice (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran) clock
        (readIn calls) (refusedIn calls) (wroteIn calls) := by
  obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, entries', calls', run, loopOrder, asks, times,
    whole⟩ := PublicCall.pollEgress_asks ran
  obtain rfl := order.unique whole
  obtain ⟨read, wrote, refused⟩ := deviceLists_unique native loopOrder
  obtain ⟨sends, none_⟩ := sends_of_order loopOrder asks times
  refine ⟨next.ifaceState.now, StackEffect.impl_now_eq _, ?_⟩
  rw [poll_egress_clock reached.lower.ready ran run.advance, read, wrote, refused]
  exact (show readIn calls' = [] ∧ Sends p.driver eff before.dev _ _ next.dev from ⟨none_, sends⟩)

/-- **`poll_ingress_single`**: one receive. -/
theorem run_poll_one_device {before next : p.State} {m : PublicModel p} {timestamp : fictionet_core.Time}
    {answer : iface.PollIngressSingleResult}
    {ran : iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)}
    (reached : PublicReached p before m) {entries : List (PublicDeviceEntry p.D)}
    {calls : List (PublicDeviceCall p.D)}
    (order : (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran).DeviceOrder
      entries)
    (native : PublicDeviceOrder p.driver before.dev entries calls next.dev) :
    ∃ clock, iface.InterfaceOf.impl.now p.link.mem p.ip.mem next.ifaceState = ok clock ∧
      OnTheDevice (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran) clock
        (readIn calls) (refusedIn calls) (wroteIn calls) := by
  obtain ⟨eff, timed, cfg, acquiring, active, ready, frame, entries', run, one, whole⟩ :=
    PublicCall.pollIngressSingle_asks ran 0#usize
  obtain rfl := order.unique whole
  obtain ⟨read, wrote, refused⟩ := deviceLists_unique native one
  refine ⟨next.ifaceState.now, StackEffect.impl_now_eq _, ?_⟩
  rw [poll_one_clock reached.lower.ready ran run.advance, read, wrote, refused]
  cases frame with
  | none =>
    cases one with
    | nothing receive rest =>
      cases rest
      exact (show ([] : List Nat) = [] ∧ ([] : List (List U8)) = [] ∧ _ from ⟨rfl, rfl, .inl ⟨receive, rfl⟩⟩)
  | some frame =>
    cases one with
    | received receive release rest =>
      cases rest
      exact (show ([] : List Nat) = [] ∧ ([] : List (List U8)) = [] ∧ _ from
        ⟨rfl, rfl, .inr ⟨frame, _, receive, release, rfl⟩⟩)

#print axioms sends_of_order
#print axioms run_poll_device
#print axioms run_poll_egress_device
#print axioms run_poll_one_device

end StackAccept
