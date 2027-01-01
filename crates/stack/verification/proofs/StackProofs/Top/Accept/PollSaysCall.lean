import StackProofs.Top.Accept.DeviceClock
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.PollUnchanged

/-! # What a poll told the program

`CallRan.pollSays`: `PollSays` for every call but the two questions for the next poll. The answers that say no
socket changed are `PublicCall.Saw.poll_unchanged`. `poll_ingress_single` asks the device once, and answers `None`
exactly when the device had no frame. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p}

/-- The one receive of `poll_ingress_single` had no frame exactly when the answer is `None`. -/
private theorem receive_none_iff {acquiring active : Bool} {eff : fictionet_core.Time} {ready out : p.State}
    {frame : Option (Slice U8)} {answer : iface.PollIngressSingleResult}
    (receive : IngressSingleReceive p.driver p.tcp p.udp acquiring active eff ready frame answer out) :
    ∃ dev, p.driver.receive ready.dev eff = ok (frame, dev) ∧ (answer = .None ↔ frame = none) := by
  cases receive with
  | empty receive => exact ⟨_, receive, by simp⟩
  | frame receive => exact ⟨_, receive, by split <;> simp⟩

/-- `poll_ingress_single` answers `None` exactly when its step read no frame. -/
theorem pollOne_none_iff {timestamp : fictionet_core.Time} {answer : iface.PollIngressSingleResult}
    {ran : iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp
      before.dev before.sockets = ok (answer, after.toTuple)}
    (reached : PublicReached p before m) {step : Step}
    (shown : StepOf (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer after ran) step) :
    answer = .None ↔ step.read = [] := by
  obtain ⟨eff, _, _, _, _, ready, frame, run⟩ := ingress_single_run_iff.mp ran
  obtain ⟨at_, now, -, -, -, device⟩ := shown.device
  obtain rfl : after.ifaceState.now = at_ := Library.ok_inj ((StackEffect.impl_now_eq _).symm.trans now)
  rw [poll_one_clock reached.lower.ready ran run.advance] at device
  obtain ⟨_, gave, none_⟩ := receive_none_iff run.receive
  rw [run.device] at gave
  rw [none_]
  rcases device with ⟨gave', read⟩ | ⟨_, _, gave', -, read⟩ <;> cases Library.ok_inj (gave.symm.trans gave') <;>
    simp [read]

/-- `PollSays` for every call but the two questions for the next poll. -/
theorem CallRan.pollSays {o : Offsets} {s : Settings} {n : Nat} {call : PublicCall p before after}
    {next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
    {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}
    (c : CallRan o s n call m next seen entries calls items g r step)
    (notAt : ∀ asked due, step.call ≠ .wakeAt asked due) (notIn : ∀ asked wait, step.call ≠ .wakeIn asked wait) :
    PollSays o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g step := by
  have quiet := PublicCall.Saw.poll_unchanged c.saw c.items
  have said := c.ran.shown.said
  unfold PollSays
  rw [said]
  cases call with
  | poll _ answer => cases answer with
    | None => exact quiet (.inl ⟨_, rfl⟩)
    | SocketStateChanged => trivial
  | pollEgress _ answer => cases answer with
    | None => exact quiet (.inr (.inl ⟨_, rfl⟩))
    | SocketStateChanged => trivial
  | pollIngressSingle _ answer =>
    have none_ := pollOne_none_iff c.stood.with_.reached c.ran.shown
    cases answer with
    | None => exact none_.mp rfl
    | PacketProcessed => exact ⟨(nomatch none_.mpr ·), quiet (.inr (.inr ⟨_, rfl⟩))⟩
    | SocketStateChanged => exact fun read => nomatch none_.mpr read
  | pollAt => exact (notAt _ _ said).elim
  | pollDelay => exact (notIn _ _ said).elim
  | _ => trivial

#print axioms pollOne_none_iff
#print axioms CallRan.pollSays

end StackAccept
