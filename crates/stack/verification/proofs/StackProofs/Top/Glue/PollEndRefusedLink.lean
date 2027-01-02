import LinkLayer.Top.ClockBound
import LinkLayer.Top.StationKept
import StackProofs.Top.Glue.PollEndLeaves
import StackProofs.Top.Glue.PollEndRestLink

/-! # What Link has left to do where any egress loop ends

Where no step of the loop answered Full, no timer of Link is due. Where one did, Link may still have a frame, or was just asked
for a neighbor, but it has reached the clock of the stack. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : fictionet_core.Time} {isIp udpEmpty : Bool}

/-- A step below the transports whose frame the device did not take. Link has run to the clock of the stack. -/
private theorem lower_full_link (laws : PublicPollStepLaws p) {s : p.Iface} {dev dev' : p.D} {set : p.Sockets}
    {stack : stackOn! p.link p.ip} (here : PublicLowerState p isIp ⟨s, dev, set⟩)
    (run : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.stack now dev = ok (.Full, stack, dev')) :
    stack.link.now = stack.last_now := by
  obtain ⟨⟨answer, after, ⟨_, _, _, _, prepared, -⟩, left⟩, -, clock, early⟩ := here.lower_unsent_link laws run nofun
  have late := LinkLayerTop.prepare_now_ge prepared
  have same : after.now = (unlimitedStack stack).link.now := by
    obtain ⟨rfl, -⟩ | ⟨⟨rfl, _⟩, _, _, header⟩ := left
    · rfl
    · exact (congrArg (·.now) (LinkEffect.header_frame p.link.mem header)).symm
  exact (LinkReceiveLimit.limited_now ..).symm.trans
    (UScalar.eq_of_val_eq (le_antisymm clock (same ▸ (Nat.le_min.mpr ⟨le_rfl, by omega⟩).trans late)))

/-- **Where any egress loop ends**, no timer of Link is due, or a step of the loop answered Full and Link has reached the clock
of the stack. -/
theorem egress_loop_link_leaves (laws : PublicPollStepLaws p) {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (here : PublicLoopState p isIp start) :
    TimersRest out.ifaceState.stack.link out.ifaceState.stack.last_now ∨
      noFull = false ∧ out.ifaceState.stack.link.now = out.ifaceState.stack.last_now := by
  cases noFull with
  | true => exact .inl (egress_loop_link_rests laws run rfl here)
  | false =>
    exact .inr ⟨rfl, (run.leaves laws (Leaves := fun stack => stack.link.now = stack.last_now)
      (fun ⟨⟨_, at_, _⟩, _, settled⟩ => at_.lower.settled_clock settled) (lower_full_link laws) here
      (fun taken => taken.keeps_link (Kept := fun t link => link.now = t) fun same ran =>
        UScalar.eq_of_val_eq (le_antisymm (LinkLayerTop.ClockBound.want same.le le_rfl ran) (same.ge.trans (LinkLayerTop.StationLater.want ran).2)))
      id).2⟩

end StackGlue.Poll
