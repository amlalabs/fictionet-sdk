import StackProofs.Top.Glue.PollReturnsLive
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Stack.LastNow
import StackProofs.Top.Glue.PollPublicPollEquations

/-! # `poll_ingress_single` returns

It asks the device for one frame. So it needs no count of the frames that wait. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {b : PublicBase p}

/-- One frame, if the device has one, delivered, released and settled. -/
private theorem PollLive.receive_frame {Holds : p.D → Prop} {waiting : p.D → Nat}
    (device : DeviceReceives p.driver Holds waiting) (premises : PollPremises p) (now : fictionet_core.Time)
    (acquiring active : Bool) {s : p.State} (live : PollLive b s) (holds : Holds s.dev) : ∃ received next,
      iface.ingress.InterfaceOf.receive_frame acquiring p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets active =
        ok (received, EgressState.toTuple next) ∧ PollLive b next := by
  obtain ⟨frame, lent, receive, _, more⟩ := device.receive now holds
  unfold iface.ingress.InterfaceOf.receive_frame
  simp only [receive, Std.bind_ok, Std.uncurry_apply_pair]
  cases frame with
  | none =>
    obtain ⟨m, base, at_, synced⟩ := live
    exact ⟨_, { s with dev := lent }, rfl, m, base, { at_ with }, synced⟩
  | some frame =>
    obtain ⟨released, release, _⟩ := more (by exact nofun)
    obtain ⟨stack, set, delivers, live⟩ : ∃ stack set, (if acquiring then do
          let s1 ← Stack.set_acquiring4 p.link.mem p.ip.mem s.ifaceState.stack active
          let (s2, set) ← Stack.deliver_frame p.link.mem p.ip.mem (sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp) s1
            s.sockets frame
          let s3 ← Stack.set_acquiring4 p.link.mem p.ip.mem s2 false
          ok (s3, set)
        else Stack.deliver_frame p.link.mem p.ip.mem (sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp) s.ifaceState.stack
          s.sockets frame) = ok (stack, set) ∧
        PollLive b ⟨{ s.ifaceState with stack }, released, set⟩ := by
      cases acquiring with
      | false => exact live.frame premises receive release
      | true =>
        obtain ⟨opened, opens, live⟩ := live.acquiring active
        obtain ⟨mid, set, deliver, live⟩ := live.frame premises receive release
        obtain ⟨closed, closes, live⟩ := live.acquiring false
        refine ⟨closed, set, ?_, live⟩
        simp only [↓reduceIte, opens, Std.bind_ok]
        erw [deliver]
        simp only [Std.bind_ok, Std.uncurry_apply_pair, closes]
    obtain ⟨_, final, pulled, pull, live⟩ := live.pull_phase premises
    simp only [delivers, release, pull, Std.bind_ok, Std.uncurry_apply_pair]
    exact ⟨_, ⟨final, released, pulled⟩, rfl, live⟩

/-- One frame, if the device has one, and the end of the poll. -/
theorem PollLive.socket_ingress {Holds : p.D → Prop} {waiting : p.D → Nat} (device : DeviceReceives p.driver Holds waiting)
    (premises : PollPremises p) (now : fictionet_core.Time) (acquiring : Bool) {s : p.State} (live : PollLive b s)
    (holds : Holds s.dev) : ∃ answer next, iface.ingress.InterfaceOf.socket_ingress acquiring p.link.mem p.ip.mem p.driver p.tcp p.udp
      s.ifaceState now s.dev s.sockets = ok (answer, EgressState.toTuple next) := by
  obtain ⟨ready, active, first, live⟩ : ∃ ready active, (if acquiring then do
        let (active, set) ← iface.InterfaceOf.prepare_sockets_bootstrap p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets
        ok (set, active)
      else ok (s.sockets, false)) = ok (ready, active) ∧ PollLive b (s.withSockets ready) := by
    cases acquiring with
    | false => exact ⟨_, _, rfl, live⟩
    | true =>
      obtain ⟨active, next, run, live⟩ := live.entered.prepare premises
      exact ⟨next, active, by simp only [↓reduceIte, run, Std.bind_ok, Std.uncurry_apply_pair], live⟩
  obtain ⟨total, counts⟩ := live.rx_total
  obtain ⟨received, next, taken, live⟩ := live.receive_frame device premises now acquiring active holds
  obtain ⟨swept, last, finish, live⟩ := live.finish
  obtain ⟨total', counts'⟩ := live.rx_total
  dsimp only [EgressState.withSockets, EgressState.toTuple] at counts taken counts'
  unfold iface.ingress.InterfaceOf.socket_ingress
  simp only [first, counts, taken, StackEffect.last_now_eq, finish, counts', Std.bind_ok, Std.uncurry_apply_pair]
  split
  · split <;> exact ⟨_, next.withSockets last, rfl⟩
  · exact ⟨_, next.withSockets { last with arrived_changed := _ }, rfl⟩

/-- **`poll_ingress_single` returns**, with a device whose `receive` and `release` do. -/
theorem PublicReached.pollIngressSingle_returns {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {Holds : p.D → Prop} {waiting : p.D → Nat} (device : DeviceReceives p.driver Holds waiting) (holds : Holds before.dev)
    (premises : PollPremises p) (timestamp : fictionet_core.Time) :
    (PublicAsk.pollIngressSingle timestamp : PublicAsk p).Returns before := by
  obtain ⟨eff, timed, ready, clock, configured, entered⟩ := reached.enters premises timestamp
  change ∃ answer next, iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp
    before.dev before.sockets = ok (answer, EgressState.toTuple next)
  rw [poll_ingress_single_eq]
  simp only [clock, configured, Std.bind_ok, Std.uncurry_apply_pair]
  split
  · obtain ⟨has, reads⟩ :=
      reached.pollTables.has_ipv4_bootstrap_returns (clockedSockets before.sockets timed.stack.last_now timed.clockMicros)
    simp only [reads, Std.bind_ok]
    cases has with
    | true =>
      obtain ⟨_, first, prepares, live⟩ := entered.prepare premises
      obtain ⟨_, next, set, pull, live⟩ := live.pull_phase premises
      obtain ⟨answer, out, run⟩ := live.socket_ingress device premises eff true holds
      unfold iface.ingress.InterfaceOf.acquisition_ingress
      dsimp only [EgressState.withIface, EgressState.withSockets] at prepares pull
      simp only [↓reduceIte, prepares, Std.bind_ok, Std.uncurry_apply_pair]
      refine ⟨answer, out, ?_⟩
      erw [pull]
      simp only [Std.bind_ok, Std.uncurry_apply_pair]
      exact run
    | false =>
      obtain ⟨first, syncs, live⟩ := entered.slow_sync premises
      obtain ⟨_, next, set, pull, live⟩ := live.pull_phase premises
      obtain ⟨answer, out, run⟩ := live.socket_ingress device premises eff false holds
      dsimp only [EgressState.withIface, EgressState.withSockets] at syncs pull
      simp only [Bool.false_eq_true, ↓reduceIte, syncs, Std.bind_ok]
      refine ⟨answer, out, ?_⟩
      erw [pull]
      simp only [Std.bind_ok, Std.uncurry_apply_pair]
      exact run
  · rename_i same
    have live := entered.matched (Classical.not_not.mp fun other => same (bne_iff_ne.mpr other))
    obtain ⟨_, next, set, pull, live⟩ := live.pull_phase premises
    obtain ⟨answer, out, run⟩ := live.socket_ingress device premises eff false holds
    refine ⟨answer, out, ?_⟩
    erw [pull]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
    exact run

#print axioms PublicReached.pollIngressSingle_returns

end StackGlue.Poll
