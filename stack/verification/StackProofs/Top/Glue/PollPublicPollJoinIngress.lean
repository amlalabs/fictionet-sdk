import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollReceiveLoop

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
    PublicPollRan p ⟨s, dev, set⟩ ⟨result.2.1, result.2.2.1, result.2.2.2⟩ m
      (PublicDeviceTook p now ⟨s, dev, set⟩ ⟨result.2.1, result.2.2.1, result.2.2.2⟩)
      (PublicSynced p ⟨result.2.1, result.2.2.1, result.2.2.2⟩) := by
  induction run generalizing m with
  | @stop s d d₁ ss received none_ =>
    exact ⟨m, [], .refl m, ⟨[], .none none_, rfl⟩, rfl, (fun _ here => nomatch here), (fun _ here => nomatch here), (fun _ here => nomatch here), rfl,
      ⟨at_.lower, at_.tcp, at_.udp, at_.crossed, at_.synced⟩, synced⟩
  | @step s stack d d₁ d₂ ss ss₁ received frame result taken delivered released _ ih =>
    have native : Stack.deliver_frame (socketUpper p.tcp p.udp) s.stack ss frame = ok (stack, ss₁) := by
      rw [← deliver_branch_eq isIp acquiring p.tcp p.udp s.stack ss frame fun plain => by
        have read := (medium plain).trans (congrArg isIpMediumBool at_.lower.medium.symm)
        obtain ⟨bare, ether, _⟩ := medium_of_isIpMediumBool read
        exact ⟨bare, ether⟩]
      exact delivered
    have one := (laws.frame (before := ⟨s, d, ss⟩) taken native released m at_ synced).first.weaken (fun _ h => h)
      (e' := fun next => next.base = m.base ∧ PublicSynced p ⟨{ s with stack }, d₂, ss₁⟩ next)
      fun _ base _ h => ⟨base, h⟩
    refine one.then (fun next at_ h => ih (fun plain => by rw [h.1]; exact medium plain) at_ h.2) ?_
    rintro _ _ rfl ⟨frames, trace, rfl⟩
    exact ⟨frame :: frames, .frame taken released trace, rfl⟩

theorem public_receive_frames_ran (laws : PublicPollStepLaws p) {before after : p.State} {now : time.Instant}
    {isIp acquiring received : Bool}
    (medium : acquiring = false → isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring p.driver p.tcp p.udp before.ifaceState now
      before.dev before.sockets = ok (received, after.toTuple)) {m : PublicModel p}
    (at_ : PublicPollAt p before m) (synced : PublicSynced p before m) :
    PublicPollRan p before after m (PublicDeviceTook p now before after) (PublicSynced p after) := by
  have loop := (receive_frames_loop_iff isIp acquiring p.driver p.tcp p.udp now before.ifaceState before.dev
    before.sockets false (received, after.toTuple)).1 run
  exact receive_loop_ran laws loop (fun plain => (medium plain).trans (by rw [at_.lower.medium])) at_ synced

#print axioms public_receive_frames_ran

end StackGlue.Poll
