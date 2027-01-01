import LinkLayer.Top.FrameOffered
import StackProofs.Top.Glue.PollEndLeaves
import StackProofs.Top.Glue.PollEndRestLink

/-! # What Link has left to do where any egress loop ends

The device may take no frame. When the frame was IP's or a transport's, Link had nothing to send before it, and no
timer of Neighbor Discovery is due. When it was Link's own, Link offered it at the clock of the stack, and a step of
the loop answered Full. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : fictionet_core.Time} {isIp udpEmpty : Bool}

/-- No timer of Link is due at the clock of the stack, or a frame Link offered at that clock was not taken. -/
def LinkRestsOrOffered (stack : stackOn! p.link p.ip) : Prop :=
  TimersRest stack.link stack.last_now ∨ FrameOffered stack.link ∧ stack.link.now = stack.last_now

/-- A step below the transports whose frame the device did not take. -/
private theorem lower_full_link (laws : PublicPollStepLaws p) {s : p.Iface} {dev dev' : p.D} {set : p.Sockets}
    {stack : stackOn! p.link p.ip} (here : PublicLowerState p isIp ⟨s, dev, set⟩)
    (run : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.stack now dev = ok (.Full, stack, dev')) :
    LinkRestsOrOffered stack := by
  obtain ⟨⟨answer, after, prepared, left⟩, never, clock, early⟩ := here.lower_unsent_link laws run nofun
  obtain ⟨rfl, idle⟩ | ⟨⟨rfl, _⟩, _, _, header⟩ := left
  · obtain ⟨_, rfl⟩ := Option.ne_none_iff_exists'.mp (idle.not.mpr nofun)
    obtain ⟨_, _, _, _, run, kind⟩ := prepared
    have late := LinkLayerTop.prepare_now_ge run
    refine .inr ⟨FrameOffered.any_limit.mp (kind.elim (·.offered_of_prepare run)
      (·.elim (·.1.offered_of_prepare run) (·.1.offered_of_prepare run))),
      (LinkReceiveLimit.limited_now ..).symm.trans (UScalar.eq_of_val_eq (le_antisymm clock ?_))⟩
    exact (Nat.le_min.mpr ⟨le_rfl, by omega⟩).trans late
  · have same : after.deferred = .Never := (congrArg (·.deferred) (LinkEffect.header_frame p.link.mem header)).symm.trans never
    exact .inl (TimersRest.any_limit.mp ((prepared.rests same early).header header))

/-- **Where any egress loop ends**, no timer of Link is due, or a step of the loop answered Full and the frame the device
did not take was Link's own. -/
theorem egress_loop_link_leaves (laws : PublicPollStepLaws p) {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (here : PublicLoopState p isIp start) :
    TimersRest out.ifaceState.stack.link out.ifaceState.stack.last_now ∨
      noFull = false ∧ LinkRestsOrOffered out.ifaceState.stack := by
  cases noFull with
  | true => exact .inl (egress_loop_link_rests laws run rfl here)
  | false => exact .inr ⟨rfl, (run.leaves laws (link_rest_kept laws) .inl (lower_full_link laws) here id).2⟩

end StackGlue.Poll
