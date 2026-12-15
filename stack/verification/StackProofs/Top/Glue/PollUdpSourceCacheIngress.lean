import StackProofs.Top.Glue.PollConfiguredEvolvingUdpSync
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness

/-! Native receive and Link notice delivery preserve the UDP source cache. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

private theorem sync_link_due_keeps_udp_source_fields
    {before out : Stack R MB} (returned : Stack.sync_link_due before = ok out) :
    out.sources = before.sources ∧ out.addresses = before.addresses := by
  rw [StackEffect.sync_link_due_eq] at returned
  split at returned <;> cases Library.ok_inj returned <;> exact ⟨rfl, rfl⟩

private theorem ip_refused_keeps_udp_source_fields {S : Type} (upper : Upper S)
    {before out : Stack R MB} {ss ss' : S} {now : U64} {why : fictionet_interface_packets.Taken}
    (returned : Stack.ip_refused upper before ss now why = ok (out, ss')) :
    out.sources = before.sources ∧ out.addresses = before.addresses := by
  unfold Stack.ip_refused at returned
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨_, _, done⟩ := Library.bind_ok_inv rest
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj done
  exact ⟨rfl, rfl⟩

private theorem finish_ip_packet_keeps_udp_source_fields {S : Type} (upper : Upper S)
    {before out : Stack R MB} {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {ss ss' : S} {refused : Option fictionet_interface_packets.Taken}
    (returned : (do
      let (stack, sockets) ← match refused with
        | none => ok ({ before with link := link, ip := ip }, ss)
        | some why =>
          Stack.ip_refused upper { before with link := link, ip := ip } ss before.last_now why
      let synchronized ← Stack.sync_link_due stack
      ok (synchronized, sockets)) = ok (out, ss')) :
    out.sources = before.sources ∧ out.addresses = before.addresses := by
  obtain ⟨⟨handled, _⟩, finish, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨synced, refresh, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj rest
  obtain ⟨primary, addresses⟩ := sync_link_due_keeps_udp_source_fields refresh
  cases refused with
  | none =>
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj finish
    exact ⟨primary, addresses⟩
  | some why =>
    obtain ⟨p, a⟩ := ip_refused_keeps_udp_source_fields upper finish
    exact ⟨primary.trans p, addresses.trans a⟩

/-- Native Link delivery retains the cached UDP sources and addresses. -/
theorem deliver_frame_keeps_udp_source_fields {S : Type} (upper : Upper S)
    {before out : Stack R MB} {ss ss' : S} {frame : Slice U8}
    (returned : Stack.deliver_frame upper before ss frame = ok (out, ss')) :
    out.sources = before.sources ∧ out.addresses = before.addresses := by
  unfold Stack.deliver_frame at returned
  obtain ⟨⟨arrival, _⟩, _, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨handled, _⟩, finish, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨synced, refresh, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj rest
  obtain ⟨primary, addresses⟩ := sync_link_due_keeps_udp_source_fields refresh
  cases arrival with
  | Done =>
    unfold Stack.link_took at finish
    obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
    obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj finish
    exact ⟨primary, addresses⟩
  | Held =>
    obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj finish
    exact ⟨primary, addresses⟩
  | Refused why =>
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj finish
    exact ⟨primary, addresses⟩
  | Up packet =>
    obtain ⟨⟨refused, _, _⟩, _, finish⟩ := Library.bind_ok_inv finish
    cases refused with
    | none =>
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj finish
      exact ⟨primary, addresses⟩
    | some why =>
      obtain ⟨p, a⟩ := ip_refused_keeps_udp_source_fields upper finish
      exact ⟨primary.trans p, addresses.trans a⟩

theorem deliver_frame_eth_keeps_udp_source_fields {S : Type} (upper : Upper S)
    {before out : Stack R MB} {ss ss' : S} {frame : Slice U8}
    (returned : Stack.deliver_frame_eth upper before ss frame = ok (out, ss')) :
    out.sources = before.sources ∧ out.addresses = before.addresses := by
  unfold Stack.deliver_frame_eth at returned
  dsimp only at returned
  split at returned
  · split at returned
    · obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
      split at returned
      · iterate 20 obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
        split at returned
        · obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
          obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
          obtain ⟨⟨_, _, _⟩, _, returned⟩ := Library.bind_ok_inv returned
          exact finish_ip_packet_keeps_udp_source_fields upper returned
        · exact deliver_frame_keeps_udp_source_fields upper returned
      · exact deliver_frame_keeps_udp_source_fields upper returned
    · exact deliver_frame_keeps_udp_source_fields upper returned
  · exact deliver_frame_keeps_udp_source_fields upper returned

theorem deliver_frame_ip_keeps_udp_source_fields {S : Type} (upper : Upper S)
    {before out : Stack R MB} {ss ss' : S} {frame : Slice U8}
    (returned : Stack.deliver_frame_ip upper before ss frame = ok (out, ss')) :
    out.sources = before.sources ∧ out.addresses = before.addresses := by
  unfold Stack.deliver_frame_ip at returned
  obtain ⟨empty, _, returned⟩ := Library.bind_ok_inv returned
  cases empty with
  | true => exact deliver_frame_keeps_udp_source_fields upper returned
  | false =>
    obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
    split at returned
    · iterate 2 obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
      split at returned
      · obtain ⟨⟨_, _, _⟩, _, returned⟩ := Library.bind_ok_inv returned
        exact finish_ip_packet_keeps_udp_source_fields upper returned
      · exact deliver_frame_keeps_udp_source_fields upper returned
    · exact deliver_frame_keeps_udp_source_fields upper returned

private theorem deliverForBranch_keeps_udp_source_fields (isIp acquiring : Bool)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {before out : Stack R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {frame : Slice U8}
    (returned : deliverForBranch isIp acquiring tcp udp before ss frame = ok (out, ss')) :
    out.sources = before.sources ∧ out.addresses = before.addresses := by
  unfold deliverForBranch at returned
  cases acquiring with
  | true => exact deliver_frame_keeps_udp_source_fields (socketUpper tcp udp) returned
  | false =>
    cases isIp with
    | true => exact deliver_frame_ip_keeps_udp_source_fields (socketUpper tcp udp) returned
    | false => exact deliver_frame_eth_keeps_udp_source_fields (socketUpper tcp udp) returned

/-- Every ordinary or acquisition receive loop retains the cache used by
socket synchronization. The later generation check owns changes to it. -/
theorem receive_frames_keeps_udp_source_fields (isIp acquiring : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {before out : iface.InterfaceOf R MB} {now : time.Instant} {dev dev' : D}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {received : Bool}
    (returned : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp before
      now dev ss = ok (received, out, dev', ss')) :
    out.stack.sources = before.stack.sources ∧ out.stack.addresses = before.stack.addresses := by
  have run := (receive_frames_loop_iff isIp acquiring driver tcp udp now before dev ss false
    (received, out, dev', ss')).1 returned
  have keeps : ∀ {start : iface.InterfaceOf R MB} {device sockets seen result},
      ReceiveLoopRun isIp acquiring driver tcp udp now start device sockets seen result →
      result.2.1.stack.sources = start.stack.sources ∧
        result.2.1.stack.addresses = start.stack.addresses := by
    intro start device sockets seen result steps
    induction steps with
    | stop => exact ⟨rfl, rfl⟩
    | step _ delivered _ _ ih =>
      have one := deliverForBranch_keeps_udp_source_fields isIp acquiring tcp udp delivered
      exact ⟨ih.1.trans one.1, ih.2.trans one.2⟩
  exact keeps run

/-- Dispatching pending Link notices updates IP state before the generation
check, while retaining the existing cached UDP fields. -/
theorem drain_link_up_keeps_udp_source_fields {S : Type} (upper : Upper S)
    {before out : Stack R MB} {ss ss' : S}
    (returned : Stack.drain_link_up upper before ss = ok (out, ss')) :
    out.sources = before.sources ∧ out.addresses = before.addresses := by
  unfold Stack.drain_link_up at returned
  obtain ⟨⟨_, _, _⟩, _, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨synced, refresh, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj rest
  have fields := sync_link_due_keeps_udp_source_fields refresh
  exact fields

/-- Source validity depends only on the two cached address fields. -/
theorem StackUdpSourcesValid.of_cache_eq
    {before out : Stack R MB} (valid : StackUdpSourcesValid before)
    (primary : out.sources = before.sources) (addresses : out.addresses = before.addresses) :
    StackUdpSourcesValid out := by
  constructor
  · rw [primary]; exact valid.s4_not_group
  · rw [primary]; exact valid.s6_not_group
  · rw [primary, addresses]; exact valid.addrs4
  · rw [addresses]; exact valid.addrs6_not_group
  · rw [addresses]; exact valid.no_any_ip

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Maintenance either retains the incoming cache or copies the current IP
addresses after the optional native Link notice drain. -/
theorem poll_maintenance_now_preserves_udp_sources
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {before out : Stack R MB} {ss ss' : Sockets} {changed : Bool}
    (valid : StackUdpSourcesValid before)
    (copies : ∀ {lower cached : Stack R MB},
      (lower = before ∨ ∃ drained, Stack.drain_link_up (socketUpper tcp udp) before ss = ok (lower, drained)) →
      Stack.copied lower = ok cached → StackUdpSourcesValid cached)
    (returned : Stack.poll_maintenance_now (socketUpper tcp udp) before ss = ok (changed, out, ss')) :
    StackUdpSourcesValid out := by
  change Stack.poll_maintenance_now (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp)
    before ss = _ at returned
  rw [poll_maintenance_now_eq] at returned
  obtain ⟨⟨lower, afterLink⟩, drain, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨⟨changed', synced⟩, refresh, rest⟩ := Library.bind_ok_inv rest
  have output := Library.ok_inj rest
  simp only [Prod.mk.injEq] at output
  obtain ⟨rfl, rfl, _⟩ := output
  have cache : StackUdpSourcesValid lower ∧
      (lower = before ∨ ∃ drained, Stack.drain_link_up (socketUpper tcp udp) before ss = ok (lower, drained)) := by
    split at drain
    · obtain ⟨primary, addresses⟩ := drain_link_up_keeps_udp_source_fields (socketUpper tcp udp) drain
      exact ⟨valid.of_cache_eq primary addresses, .inr ⟨afterLink, drain⟩⟩
    · obtain ⟨rfl, _⟩ := Library.ok_pair_inj drain
      exact ⟨valid, .inl rfl⟩
  exact cache.1.sync6 refresh (copies cache.2)

/-- Socket synchronization within the pull phase retains the source cache
returned by maintenance. -/
theorem pull_phase_preserves_udp_sources
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {before out : iface.InterfaceOf R MB} {ss ss' : Sockets} {empty : Bool}
    (valid : StackUdpSourcesValid before.stack)
    (copies : ∀ {lower cached : Stack R MB},
      (lower = before.stack ∨
        ∃ drained, Stack.drain_link_up (socketUpper tcp udp) before.stack ss = ok (lower, drained)) →
      Stack.copied lower = ok cached → StackUdpSourcesValid cached)
    (returned : iface.InterfaceOf.pull_phase tcp udp before ss = ok (empty, out, ss')) :
    StackUdpSourcesValid out.stack := by
  have native := returned
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, stack, middle⟩, maintained, _⟩ := Library.bind_ok_inv native
  have kept := poll_maintenance_now_preserves_udp_sources tcp udp valid copies maintained
  rw [pull_phase_eq tcp udp before ss maintained] at returned
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at returned
    rw [← returned.2.1]
    exact kept
  | true =>
    simp only [↓reduceIte] at returned
    obtain ⟨needs, _, returned⟩ := Library.bind_ok_inv returned
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at returned
      rw [← returned.2.1]
      exact kept
    | true =>
      simp only [↓reduceIte] at returned
      obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
      simp only [ok.injEq, Prod.mk.injEq] at returned
      rw [← returned.2.1]
      exact kept

#print axioms deliver_frame_keeps_udp_source_fields
#print axioms deliver_frame_eth_keeps_udp_source_fields
#print axioms deliver_frame_ip_keeps_udp_source_fields
#print axioms receive_frames_keeps_udp_source_fields
#print axioms drain_link_up_keeps_udp_source_fields
#print axioms StackUdpSourcesValid.of_cache_eq
#print axioms poll_maintenance_now_preserves_udp_sources
#print axioms pull_phase_preserves_udp_sources

end StackGlue.Poll
