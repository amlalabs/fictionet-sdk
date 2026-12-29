import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollReceiveLoop
import StackProofs.Top.Glue.PollNativeIpAdmissionCompletedReached
import StackProofs.Top.Glue.PollConfiguredNativeHooks

/-! # The receive loop of a poll, by one induction over its native run -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The plain loop picks the delivery by the medium it read once. While an address is
acquired the native code reads the medium at each frame. -/
private theorem receive_loop_ran (laws : PublicPollStepLaws p) {now : time.Instant} {isIp acquiring marked : Bool}
    {s : p.Iface} {dev : p.D} {set : p.Sockets} {result : Bool × p.Iface × p.D × p.Sockets}
    (run : ReceiveLoopRun isIp acquiring p.driver p.tcp p.udp now s dev set marked result) {m : PublicModel p}
    (medium : acquiring = false → isIp = isIpMediumBool m.base.medium) (at_ : PublicPollAt p ⟨s, dev, set⟩ m)
    (synced : PublicSynced p ⟨s, dev, set⟩ m) :
    PublicPollMade p ⟨s, dev, set⟩ ⟨result.2.1, result.2.2.1, result.2.2.2⟩ m
      (PublicDeviceTook p now ⟨s, dev, set⟩ ⟨result.2.1, result.2.2.1, result.2.2.2⟩)
      (FrameSteps p isIp acquiring now ⟨s, dev, set⟩)
      (PublicSynced p ⟨result.2.1, result.2.2.1, result.2.2.2⟩) := by
  induction run generalizing m with
  | @stop s d d₁ ss received none_ =>
    have idle : PublicPollMade p ⟨s, d, ss⟩ ⟨s, d₁, ss⟩ m (PublicDeviceTook p now ⟨s, d, ss⟩ ⟨s, d₁, ss⟩) (PublicNoSteps p)
        (PublicSynced p ⟨s, d₁, ss⟩) :=
      (PublicPollRan.madeNone at_ (b := ⟨s, d₁, ss⟩) (d := (· = [])) (e := PublicSynced p ⟨s, d₁, ss⟩)
      ⟨m, [], .refl m, rfl, rfl, (fun _ here => nomatch here), (fun _ here => nomatch here),
        (fun _ here => nomatch here), rfl, .of_none rfl rfl (.refl _), .same rfl rfl rfl rfl,
        at_.of_same_link rfl rfl rfl at_.lower at_.tcp at_.udp at_.crossed at_.synced, synced, .same⟩).weaken
      (by rintro _ rfl; exact ⟨[], .none none_, rfl⟩) fun _ _ _ h => h
    exact idle.map fun _ none => by rw [show _ = [] from none]; exact .stop none_
  | @step s stack d d₁ d₂ ss ss₁ received frame result taken delivered released _ ih =>
    have branch : acquiring = false → (isIp = true → s.stack.link.medium = .Ip) ∧
        (isIp = false → s.stack.link.medium = .Ethernet) := fun plain => by
      have read := (medium plain).trans (congrArg isIpMediumBool at_.lower.medium.symm)
      obtain ⟨bare, ether, _⟩ := medium_of_isIpMediumBool read
      exact ⟨bare, ether⟩
    have native : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) s.stack ss frame = ok (stack, ss₁) := by
      rw [← deliver_branch_eq isIp acquiring p.tcp p.udp s.stack ss frame branch]
      exact delivered
    obtain ⟨calls, made, chain⟩ := deliver_frame_calls native
    have named : ReasmNamed6 s.stack.ip := by
      rcases at_.lower.lower with staged | aligned
      · exact staged.ip.reasmNamed6
      · exact aligned.ip.reasmNamed6
    have one := (PublicPollRan.still_ (steps := [⟨.frame frame, calls⟩]) (made := (· = [⟨.frame frame, calls⟩])) at_
      (laws.frame (before := ⟨s, d, ss⟩) taken native released m at_ synced) (by rw [ipCallsOf_one]; exact chain)
      (by rw [ipCallsOf_one]; exact frameCalls_still named made) rfl (fun _ _ h => h)
      (came := .inl ⟨_, rfl, _, rfl⟩))
    refine one.then (fun m' base at_ synced => ih (fun plain => by rw [base]; exact medium plain) at_ synced) ?_ ?_
    · rintro _ _ rfl ⟨frames, trace, rfl⟩
      exact ⟨frame :: frames, .frame taken released trace, rfl⟩
    · rintro _ _ rfl then_
      exact .frame taken made delivered released then_

theorem public_receive_frames_ran (laws : PublicPollStepLaws p) {before after : p.State} {now : time.Instant}
    {isIp acquiring received : Bool}
    (medium : acquiring = false → isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState now
      before.dev before.sockets = ok (received, after.toTuple)) {m : PublicModel p}
    (at_ : PublicPollAt p before m) (synced : PublicSynced p before m) :
    PublicPollMade p before after m (PublicDeviceTook p now before after) (FrameSteps p isIp acquiring now before)
      (PublicSynced p after) := by
  have loop := (receive_frames_loop_iff isIp acquiring p.driver p.tcp p.udp now before.ifaceState before.dev
    before.sockets false (received, after.toTuple)).1 run
  exact receive_loop_ran laws loop (fun plain => (medium plain).trans (by rw [at_.lower.medium])) at_ synced

#print axioms public_receive_frames_ran

end StackGlue.Poll
