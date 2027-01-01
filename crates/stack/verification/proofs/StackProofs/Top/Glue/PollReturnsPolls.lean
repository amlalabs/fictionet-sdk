import StackProofs.Top.Glue.PollReturnsEgressLoop
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollReturnsReceive
import StackProofs.Effect.Iface.PollResultOf
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Top.Glue.PollPublicPollEquations

/-! # `poll` and `poll_egress` return

`poll` ends with a device that runs out of frames: with one that always has another, its loop over
the device never ends, and that is no fault of the stack. `poll_egress` does not ask the device for
a frame. Both need a device that takes what the stack writes, up to the interface's own MTU. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {b : PublicBase p} {Holds : p.D → Prop}

private theorem PollLive.is_ip {s : p.State} (entered : PollEntered b s) :
    Stack.is_ip_medium p.link.mem p.ip.mem s.ifaceState.stack = ok (isIpMediumBool b.medium) := by
  obtain ⟨m, base, reached⟩ := entered
  rw [(stack_is_ip_medium_spec s.ifaceState.stack).1, ← base, ← reached.lower.medium]

/-- The egress and the sweep after it. -/
theorem PollLive.frame_cycle (steps : TransportSteps p) (premises : PollPremises p)
    (sends : DeviceSends p.driver Holds b.frameMost) (now : fictionet_core.Time) (received empty : Bool)
    {s : p.State} (live : PollLive b s) (holds : Holds s.dev) : ∃ answer out,
      iface.InterfaceOf.finish_frame_cycle (isIpMediumBool b.medium) p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets
        received empty = ok (answer, EgressState.toTuple out) := by
  obtain ⟨m, base, reached, synced⟩ := live
  obtain ⟨changed, mid, loop, _, stands⟩ := InEgress.loop steps sends premises now empty received
    (s := s) (tick := s.ifaceState.stack.last_now) ⟨m, base, reached, synced, holds, rfl⟩
  obtain ⟨swept, set, sweep, _⟩ := PollLive.sweep ⟨_, stands.base, stands.reached, stands.synced⟩
  unfold iface.InterfaceOf.finish_frame_cycle
  dsimp only [EgressState.toTuple] at loop
  simp only [loop, sweep, StackEffect.last_now_eq, StackEffect.poll_result_of_eq, Std.bind_ok, Std.uncurry_apply_pair]
  exact ⟨_, ⟨mid.ifaceState, mid.dev, set⟩, rfl⟩

private theorem PollLive.ready_egress (steps : TransportSteps p) (premises : PollPremises p)
    (sends : DeviceSends p.driver Holds b.frameMost) (now : fictionet_core.Time) (acquiring : Bool) {s : p.State} (live : PollLive b s)
    (holds : Holds s.dev) : ∃ answer out, iface.egress.InterfaceOf.ready_egress acquiring p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now
      s.dev s.sockets = ok (answer, EgressState.toTuple out) := by
  obtain ⟨set, first, live⟩ : ∃ set, (if acquiring then do
        let (_, set) ← iface.InterfaceOf.prepare_sockets_bootstrap p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets
        ok set
      else ok s.sockets) = ok set ∧ PollLive b (s.withSockets set) := by
    cases acquiring with
    | false => exact ⟨_, rfl, live⟩
    | true =>
      obtain ⟨_, next, run, live⟩ := live.entered.prepare premises
      exact ⟨next, by simp only [↓reduceIte, run, Std.bind_ok, Std.uncurry_apply_pair], live⟩
  have medium := PollLive.is_ip live.entered
  obtain ⟨answer, out, cycle⟩ := live.frame_cycle steps premises sends now false false holds
  refine ⟨answer, out, ?_⟩
  unfold iface.egress.InterfaceOf.ready_egress
  unfold iface.InterfaceOf.finish_frame_cycle at cycle
  dsimp only [EgressState.withSockets] at medium cycle
  obtain ⟨⟨_, _, _, _⟩, loop, rest⟩ := Library.bind_ok_inv cycle
  simp only [first, medium, Std.bind_ok]
  cases is : isIpMediumBool b.medium <;> rw [is] at loop <;>
    simp only [Bool.false_eq_true, ↓reduceIte, loop, Std.uncurry_apply_pair, Std.bind_ok] <;> exact rest

/-- **`poll_egress` returns**, with a device that takes what the stack writes. -/
theorem PublicReached.pollEgress_returns {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    (steps : TransportSteps p) (premises : PollPremises p) (sends : DeviceSends p.driver Holds m.base.frameMost)
    (holds : Holds before.dev) (timestamp : fictionet_core.Time) : (PublicAsk.pollEgress timestamp : PublicAsk p).Returns before := by
  obtain ⟨eff, timed, ready, clock, configured, entered⟩ := reached.enters premises timestamp
  change ∃ answer next, iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp
    before.dev before.sockets = ok (answer, EgressState.toTuple next)
  rw [poll_egress_eq]
  simp only [clock, configured, Std.bind_ok, Std.uncurry_apply_pair]
  split
  · obtain ⟨has, reads⟩ :=
      reached.pollTables.has_ipv4_bootstrap_returns (clockedSockets before.sockets timed.stack.last_now timed.clockMicros)
    simp only [reads, Std.bind_ok]
    cases has with
    | true =>
      obtain ⟨_, first, prepares, live⟩ := entered.prepare premises
      obtain ⟨_, next, set, pull, live⟩ := live.pull_phase premises
      obtain ⟨answer, out, run⟩ := live.ready_egress steps premises sends eff true holds
      unfold iface.egress.InterfaceOf.acquisition_egress
      dsimp only [EgressState.withIface, EgressState.withSockets] at prepares pull
      simp only [↓reduceIte, prepares, Std.bind_ok, Std.uncurry_apply_pair]
      refine ⟨answer, out, ?_⟩
      erw [pull]
      simp only [Std.bind_ok, Std.uncurry_apply_pair]
      exact run
    | false =>
      obtain ⟨first, syncs, live⟩ := entered.slow_sync premises
      obtain ⟨_, next, set, pull, live⟩ := live.pull_phase premises
      obtain ⟨answer, out, run⟩ := live.ready_egress steps premises sends eff false holds
      dsimp only [EgressState.withIface, EgressState.withSockets] at syncs pull
      simp only [Bool.false_eq_true, ↓reduceIte, syncs, Std.bind_ok]
      refine ⟨answer, out, ?_⟩
      erw [pull]
      simp only [Std.bind_ok, Std.uncurry_apply_pair]
      exact run
  · rename_i same
    have live := entered.matched (Classical.not_not.mp fun other => same (bne_iff_ne.mpr other))
    obtain ⟨_, next, set, pull, live⟩ := live.pull_phase premises
    obtain ⟨answer, out, run⟩ := live.ready_egress steps premises sends eff false holds
    refine ⟨answer, out, ?_⟩
    erw [pull]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
    exact run

variable {waiting : p.D → Nat}

/-- The frames, the pull after them, the egress and the sweep. -/
private theorem PollLive.frames_cycle (steps : TransportSteps p) (premises : PollPremises p)
    (device : DeviceReceives p.driver Holds waiting) (sends : DeviceSends p.driver Holds b.frameMost) (now : fictionet_core.Time)
    {s : p.State} (live : PollLive b s) (holds : Holds s.dev) : ∃ answer out, (do
        let (_, i, set) ← iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets
        let (received, i, d, set) ← iface.ingress.InterfaceOf.receive_frames (isIpMediumBool b.medium) false p.link.mem p.ip.mem p.driver p.tcp p.udp
          i now s.dev set
        let (empty, i, set) ← iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp i set
        iface.InterfaceOf.finish_frame_cycle (isIpMediumBool b.medium) p.link.mem p.ip.mem p.driver p.tcp p.udp i now d set received empty) =
      ok (answer, EgressState.toTuple out) := by
  obtain ⟨_, _, _, pull0, live⟩ := live.pull_phase premises
  obtain ⟨got, mid, frames, live, holds⟩ := live.receive_loop device premises now _ false (fun _ => rfl) holds false
  obtain ⟨empty, next, set, pull, live⟩ := live.pull_phase premises
  obtain ⟨answer, out, cycle⟩ := live.frame_cycle steps premises sends now got empty holds
  refine ⟨answer, out, ?_⟩
  unfold iface.ingress.InterfaceOf.receive_frames
  dsimp only [EgressState.toTuple] at frames
  simp only [pull0, frames, pull, Std.bind_ok, Std.uncurry_apply_pair]
  exact cycle

/-- The poll while a socket acquires its address. -/
private theorem PollEntered.acquisition (steps : TransportSteps p) (premises : PollPremises p)
    (device : DeviceReceives p.driver Holds waiting) (sends : DeviceSends p.driver Holds b.frameMost) (now : fictionet_core.Time)
    {s : p.State} (entered : PollEntered b s) (holds : Holds s.dev) : ∃ answer out,
      iface.InterfaceOf.acquisition_poll p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
        ok (answer, EgressState.toTuple out) := by
  obtain ⟨_, first, prepares, live⟩ := entered.prepare premises
  obtain ⟨_, i₁, set₁, pull, live⟩ := live.pull_phase premises
  obtain ⟨active, set₂, again, live⟩ := live.entered.prepare premises
  obtain ⟨opened, opens, live⟩ := live.acquiring active
  obtain ⟨got, mid, frames, live, holds⟩ := live.receive_loop device premises now false true nofun holds false
  obtain ⟨closed, closes, live⟩ := live.acquiring false
  obtain ⟨_, i₂, set₃, last, live⟩ := live.pull_phase premises
  have medium := PollLive.is_ip live.entered
  obtain ⟨answer, out, cycle⟩ := live.frame_cycle steps premises sends now got false holds
  refine ⟨answer, out, ?_⟩
  unfold iface.InterfaceOf.acquisition_poll iface.ingress.InterfaceOf.receive_frames
  dsimp only [EgressState.withSockets, EgressState.withStack, EgressState.toTuple] at prepares pull again opens frames closes last medium cycle
  simp only [prepares, pull, again, opens, frames, closes, last, medium, Std.bind_ok, Std.uncurry_apply_pair]
  cases is : isIpMediumBool b.medium <;> rw [is] at cycle <;> exact cycle

/-- **`poll` returns**, with a device that runs out of frames and takes what the stack writes. -/
theorem PublicReached.poll_returns {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    (steps : TransportSteps p) (premises : PollPremises p) (device : DeviceReceives p.driver Holds waiting)
    (sends : DeviceSends p.driver Holds m.base.frameMost) (holds : Holds before.dev) (timestamp : fictionet_core.Time) :
    (PublicAsk.poll timestamp : PublicAsk p).Returns before := by
  obtain ⟨eff, timed, ready, clock, configured, entered⟩ := reached.enters premises timestamp
  change ∃ answer next, iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp
    before.dev before.sockets = ok (answer, EgressState.toTuple next)
  have whole : ∃ answer next, iface.InterfaceOf.poll_medium (isIpMediumBool m.base.medium) p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState
      timestamp before.dev before.sockets = ok (answer, EgressState.toTuple next) := by
    rw [poll_medium_dispatch _ _ _ _ _ _ _ _ _ _ _ clock configured]
    split
    · obtain ⟨has, reads⟩ := reached.pollTables.has_ipv4_bootstrap_returns
        (clockedSockets before.sockets timed.stack.last_now timed.clockMicros)
      simp only [reads, Std.bind_ok]
      cases has with
      | true => exact entered.acquisition steps premises device sends eff holds
      | false =>
        obtain ⟨first, syncs, live⟩ := entered.slow_sync premises
        dsimp only [EgressState.withIface, EgressState.withSockets] at syncs
        simp only [Bool.false_eq_true, ↓reduceIte, syncs, Std.bind_ok]
        exact live.frames_cycle steps premises device sends eff holds
    · rename_i same
      have live := entered.matched (Classical.not_not.mp fun other => same (bne_iff_ne.mpr other))
      exact live.frames_cycle steps premises device sends eff holds
  have medium := PollLive.is_ip (b := m.base) ⟨m, rfl, reached⟩
  unfold iface.InterfaceOf.poll
  rw [medium, Std.bind_ok]
  cases is : isIpMediumBool m.base.medium <;> rw [is] at whole <;> exact whole

#print axioms PublicReached.pollEgress_returns
#print axioms PublicReached.poll_returns

end StackGlue.Poll
