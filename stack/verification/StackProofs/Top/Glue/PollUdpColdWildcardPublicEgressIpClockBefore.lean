import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressIpClockReceive

/-! # The last IPv6 route through everything a poll does before egress -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

private theorem iface_advance_time_changed {s s' : iface.InterfaceOf R MB} {timestamp eff : time.Instant}
    (run : iface.InterfaceOf.advance_time s timestamp = ok (eff, s')) : s'.changed = s.changed := by
  unfold iface.InterfaceOf.advance_time at run
  iterate 2 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · cases (Library.ok_pair_inj run).2; rfl
  · iterate 4 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2; rfl

private theorem routes_due_entry {s s' : iface.InterfaceOf R MB}
    (run : iface.InterfaceOf.routes_due s = ok s') :
    lastRoute6 s'.stack.ip = lastRoute6 s.stack.ip ∨ lastRoute6 s'.stack.ip = noLastRoute6 := by
  unfold iface.InterfaceOf.routes_due at run
  obtain ⟨⟨applied, st'⟩, configured, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  cases applied with
  | true => exact .inr (stack_configure_last6Fresh_iff configured).1
  | false =>
    unfold Stack.configure at configured
    iterate 4 obtain ⟨_, -, configured⟩ := Library.bind_ok_inv configured
    obtain ⟨valid, -, configured⟩ := Library.bind_ok_inv configured
    cases valid with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq, true_and] at configured
      rw [← configured]
      exact .inl rfl
    | true =>
      simp only [↓reduceIte] at configured
      obtain ⟨_, -, configured⟩ := Library.bind_ok_inv configured
      obtain ⟨⟨_, _, _, _⟩, -, configured⟩ := Library.bind_ok_inv configured
      simp only [uncurry_apply_pair] at configured
      iterate 10 obtain ⟨_, -, configured⟩ := Library.bind_ok_inv configured
      cases (Library.ok_pair_inj configured).1

private theorem set_acquiring4_route6Kept {kept : StackIpHost R MB} {st st' : Stack R MB}
    {acquiring : Bool} (run : Stack.set_acquiring4 st acquiring = ok st')
    (earlier : Route6Kept kept st.ip.host) : Route6Kept kept st'.ip.host := by
  unfold Stack.set_acquiring4 fictionet_layer_ip.Ip.set_acquiring4 at run
  cases medium : st.link.medium <;> (
    simp only [medium] at run
    obtain ⟨_, set, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    split at set <;> (cases Library.ok_inj set; exact earlier))

/-- The clock, a new configuration, the receive loop and the pulls of one
public poll, acquisition included, keep the last IPv6 route or empty it. None
writes a new one. Without a pending configuration the static routes stay. -/
theorem poll_before_egress_lastRoute6
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {timestamp : time.Instant}
    {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    (lastRoute6 input.state.ifaceState.stack.ip = lastRoute6 start.ifaceState.stack.ip ∨
        lastRoute6 input.state.ifaceState.stack.ip = noLastRoute6) ∧
      (start.ifaceState.changed = false →
        liveRoutes6 input.state.ifaceState.stack.ip = liveRoutes6 start.ifaceState.stack.ip) := by
  have receivePull : ∀ {isIp : Bool} {st0 : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      {now0 : time.Instant},
      (do
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
          driver tcp udp st0.ifaceState now0 st0.dev st0.sockets
        let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
        ok (PollEgressInput.mk ⟨state, dev, sockets⟩ now0 isIp received udpEmpty)) = ok input →
      Route6Kept st0.ifaceState.stack.ip.host input.state.ifaceState.stack.ip.host := by
    intro isIp st0 now0 run
    obtain ⟨⟨_, s1, _, _⟩, received, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, s2, _⟩, pulled, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact pull_phase_route6Kept tcp udp pulled
      (receive_frames_route6Kept isIp false driver tcp udp received (.refl _))
  unfold pollBeforeEgress at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, s1⟩, advance, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have ip1 : s1.stack.ip = start.ifaceState.stack.ip := by rw [iface_advance_time_stack advance]
  have changed1 : s1.changed = start.ifaceState.changed := iface_advance_time_changed advance
  obtain ⟨s2, due, run⟩ := Library.bind_ok_inv run
  have entry2 : lastRoute6 s2.stack.ip = lastRoute6 start.ifaceState.stack.ip ∨
      lastRoute6 s2.stack.ip = noLastRoute6 := by
    split at due
    · exact ip1 ▸ routes_due_entry due
    · cases Library.ok_inj due; exact .inl (by rw [ip1])
  have routes2 : start.ifaceState.changed = false → s2.stack.ip = start.ifaceState.stack.ip := by
    intro quiet
    rw [changed1, quiet] at due
    cases Library.ok_inj due
    exact ip1
  have rest : Route6Kept s2.stack.ip.host input.state.ifaceState.stack.ip.host := by
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨boot, -, run⟩ := Library.bind_ok_inv run
      cases boot with
      | false =>
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        exact receivePull run
      | true =>
        obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨⟨_, s3, _⟩, pulled, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        have k3 := pull_phase_route6Kept tcp udp pulled (.refl s2.stack.ip.host)
        obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, set, run⟩ := Library.bind_ok_inv run
        have k4 := set_acquiring4_route6Kept set k3
        obtain ⟨⟨_, s4, _, _⟩, received, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        have k5 := receive_frames_route6Kept false true driver tcp udp received k4
        obtain ⟨_, unset, run⟩ := Library.bind_ok_inv run
        have k6 := set_acquiring4_route6Kept unset k5
        obtain ⟨⟨_, s5, _⟩, again, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        have k7 := pull_phase_route6Kept tcp udp again k6
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact k7
    · exact receivePull run
  refine ⟨?_, fun quiet => ?_⟩
  · rcases rest.2.2 with same | gone
    · rcases entry2 with same2 | gone2
      · exact .inl (same.trans same2)
      · exact .inr (same.trans gone2)
    · exact .inr gone
  · rw [liveRoutes6, liveRoutes6, rest.1, rest.2.1, routes2 quiet]

/-- The stack egress starts from is fresh exactly when no static IPv6 route is
installed or IP's clock has reached the poll clock, as long as the entry the
poll began with lasts to the poll clock. -/
theorem poll_before_egress_last6Fresh_iff
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {timestamp : time.Instant}
    {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input)
    (lasts : LastRoute6Lasts input.state.ifaceState.stack.last_now
      (lastRoute6 start.ifaceState.stack.ip)) :
    IpLast6FreshAtPollClock input.state.ifaceState.stack ↔
      (liveRoutes6 input.state.ifaceState.stack.ip ≠ [] →
        input.state.ifaceState.stack.ip.host.now.val =
          callTime input.state.ifaceState.stack.last_now) := by
  rw [ipLast6FreshAtPollClock_iff]
  refine ⟨fun fresh installed => (fresh installed).1, fun clock installed => ⟨clock installed, ?_⟩⟩
  rcases (poll_before_egress_lastRoute6 driver tcp udp run).1 with same | gone
  · rw [same]; exact lasts
  · rw [gone]; exact .inl rfl

#print axioms poll_before_egress_lastRoute6
#print axioms poll_before_egress_last6Fresh_iff

end StackGlue.Poll
