import StackProofs.Top.Glue.PollReceiveLoopRefine
import StackProofs.Top.Glue.PollReturnsLive

/-! # The loop over the device returns

It ends when the device has no frame left, and by nothing else: each round takes one away. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {b : PublicBase p}

theorem PollLive.receive_loop {Holds : p.D → Prop} {waiting : p.D → Nat} (device : DeviceReceives p.driver Holds waiting)
    (premises : PollPremises p) (now : fictionet_core.Time) (isIp acquiring : Bool)
    (medium : acquiring = false → isIp = isIpMediumBool b.medium) {s : p.State} (live : PollLive b s) (holds : Holds s.dev)
    (received : Bool) : ∃ got next, iface.ingress.InterfaceOf.receive_frames_loop isIp acquiring p.link.mem p.ip.mem p.driver p.tcp p.udp now
      s.ifaceState s.dev s.sockets received = ok (got, EgressState.toTuple next) ∧ PollLive b next ∧ Holds next.dev := by
  induction left : waiting s.dev using Nat.strong_induction_on generalizing s received with
  | _ n again =>
  subst left
  obtain ⟨frame, lent, receive, idle, more⟩ := device.receive now holds
  rw [iface.ingress.InterfaceOf.receive_frames_loop.eq_def, receive, Std.bind_ok]
  cases frame with
  | none =>
    obtain ⟨m, base, reached, synced⟩ := live
    exact ⟨received, ⟨s.ifaceState, lent, s.sockets⟩, rfl,
      ⟨m, base, reached.of_same_link rfl rfl rfl reached.lower reached.tcp reached.udp reached.crossed reached.synced, synced⟩, idle rfl⟩
  | some frame =>
    obtain ⟨released, release, holds', fewer⟩ := more (by exact nofun)
    obtain ⟨stack, set, deliver, live'⟩ := live.frame premises receive release
    have mediumOk : acquiring = false → (isIp = true → s.ifaceState.stack.link.medium = .Ip) ∧
        (isIp = false → s.ifaceState.stack.link.medium = .Ethernet) := by
      intro plain
      obtain ⟨m, base, reached, _⟩ := live
      have is : s.ifaceState.stack.link.medium = b.medium := base ▸ reached.lower.medium
      have said := medium plain
      rw [is, said]
      cases b.medium <;> simp [isIpMediumBool]
    have branch := deliver_branch_eq isIp acquiring p.tcp p.udp s.ifaceState.stack s.sockets frame mediumOk
    rw [deliver] at branch
    obtain ⟨got, next, rest, live'', holds''⟩ := again _ fewer live' holds' true rfl
    refine ⟨got, next, ?_, live'', holds''⟩
    unfold deliverForBranch at branch
    cases acquiring <;> cases isIp <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.uncurry_apply_pair] at branch ⊢ <;>
      simp only [branch, Std.bind_ok, Std.uncurry_apply_pair, release] <;> exact rest

#print axioms PollLive.receive_loop

end StackGlue.Poll
