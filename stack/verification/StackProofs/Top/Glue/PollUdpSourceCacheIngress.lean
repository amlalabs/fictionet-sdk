import StackProofs.Top.Glue.PollConfiguredEvolvingUdpSync
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness

/-! Native receive and Link notice delivery preserve the UDP source cache. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The stack's copy of what UDP reads of IP is untouched: its sources, addresses and payload sizes. -/
abbrev UdpSourceCacheEq (before out : Stack R MB) : Prop :=
  out.sources = before.sources ∧ out.addresses = before.addresses ∧ out.sizes = before.sizes ∧
    out.generation = before.generation

theorem UdpSourceCacheEq.trans {before mid out : Stack R MB}
    (next : UdpSourceCacheEq mid out) (prior : UdpSourceCacheEq before mid) : UdpSourceCacheEq before out :=
  ⟨next.1.trans prior.1, next.2.1.trans prior.2.1, next.2.2.1.trans prior.2.2.1, next.2.2.2.trans prior.2.2.2⟩

theorem sync_link_due_keeps_udp_source_fields
    {before out : Stack R MB} (returned : Stack.sync_link_due before = ok out) :
    UdpSourceCacheEq before out := by
  rw [StackEffect.sync_link_due_eq] at returned
  split at returned <;> cases Library.ok_inj returned <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem ip_refused_keeps_udp_source_fields {S : Type} (upper : Upper S)
    {before out : Stack R MB} {ss ss' : S} {now : U64} {why : fictionet_interface_packets.Taken}
    (returned : Stack.ip_refused upper before ss now why = ok (out, ss')) :
    UdpSourceCacheEq before out := by
  unfold Stack.ip_refused at returned
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨_, _, done⟩ := Library.bind_ok_inv rest
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj done
  exact ⟨rfl, rfl, rfl, rfl⟩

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
    UdpSourceCacheEq before out := by
  obtain ⟨⟨handled, _⟩, finish, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨synced, refresh, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj rest
  have kept := sync_link_due_keeps_udp_source_fields refresh
  cases refused with
  | none =>
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj finish
    exact kept
  | some why =>
    have refused := ip_refused_keeps_udp_source_fields upper finish
    exact kept.trans refused

/-- Native Link delivery retains the cached UDP sources and addresses. -/
theorem deliver_frame_keeps_udp_source_fields {S : Type} (upper : Upper S)
    {before out : Stack R MB} {ss ss' : S} {frame : Slice U8}
    (returned : Stack.deliver_frame upper before ss frame = ok (out, ss')) :
    UdpSourceCacheEq before out := by
  unfold Stack.deliver_frame at returned
  obtain ⟨⟨arrival, _⟩, _, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨handled, _⟩, finish, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨synced, refresh, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj rest
  have kept := sync_link_due_keeps_udp_source_fields refresh
  cases arrival with
  | Done =>
    unfold Stack.link_took at finish
    obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
    obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj finish
    exact kept
  | Held =>
    obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj finish
    exact kept
  | Refused why =>
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj finish
    exact kept
  | Up packet =>
    obtain ⟨⟨refused, _, _⟩, _, finish⟩ := Library.bind_ok_inv finish
    cases refused with
    | none =>
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj finish
      exact kept
    | some why =>
      have refused := ip_refused_keeps_udp_source_fields upper finish
      exact kept.trans refused

theorem deliver_frame_eth_keeps_udp_source_fields {S : Type} (upper : Upper S)
    {before out : Stack R MB} {ss ss' : S} {frame : Slice U8}
    (returned : Stack.deliver_frame_eth upper before ss frame = ok (out, ss')) :
    UdpSourceCacheEq before out := by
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
    UdpSourceCacheEq before out := by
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
    UdpSourceCacheEq before out := by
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
    UdpSourceCacheEq before.stack out.stack := by
  have run := (receive_frames_loop_iff isIp acquiring driver tcp udp now before dev ss false
    (received, out, dev', ss')).1 returned
  have keeps : ∀ {start : iface.InterfaceOf R MB} {device sockets seen result},
      ReceiveLoopRun isIp acquiring driver tcp udp now start device sockets seen result →
      UdpSourceCacheEq start.stack result.2.1.stack := by
    intro start device sockets seen result steps
    induction steps with
    | stop => exact ⟨rfl, rfl, rfl, rfl⟩
    | step _ delivered _ _ ih =>
      exact ih.trans (deliverForBranch_keeps_udp_source_fields isIp acquiring tcp udp delivered)
  exact keeps run

/-- Dispatching pending Link notices updates IP state before the generation
check, while retaining the existing cached UDP fields. -/
theorem drain_link_up_keeps_udp_source_fields {S : Type} (upper : Upper S)
    {before out : Stack R MB} {ss ss' : S}
    (returned : Stack.drain_link_up upper before ss = ok (out, ss')) :
    UdpSourceCacheEq before out := by
  unfold Stack.drain_link_up at returned
  obtain ⟨⟨_, _, _⟩, _, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨synced, refresh, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj rest
  have fields := sync_link_due_keeps_udp_source_fields refresh
  exact fields

/-- Address validity depends only on the two cached address fields. -/
theorem StackUdpAddressValidity.of_cache_eq
    {before out : Stack R MB} (valid : StackUdpAddressValidity before)
    (primary : out.sources = before.sources) (addresses : out.addresses = before.addresses) :
    StackUdpAddressValidity out := by
  constructor
  · rw [primary]; exact valid.s4_not_group
  · rw [primary]; exact valid.s6_not_group
  · rw [primary, addresses]; exact valid.addrs4
  · rw [addresses]; exact valid.addrs6_not_group

theorem StackUdpSourcesValid.of_cache_eq
    {before out : Stack R MB} (valid : StackUdpSourcesValid before)
    (primary : out.sources = before.sources) (addresses : out.addresses = before.addresses) :
    StackUdpSourcesValid out :=
  StackUdpAddressValidity.of_cache_eq valid primary addresses

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- A property of the source/address cache may follow its literal writeback. -/
abbrev UdpCachePreservedByReadback (cache : Stack R MB → Prop) : Prop :=
  ∀ {before out : Stack R MB}, cache before → out.sources = before.sources →
    out.addresses = before.addresses → cache out

/-- Maintenance either retains the incoming cache or copies the current IP
addresses after the optional native Link notice drain. -/
theorem poll_maintenance_now_preserves_udp_cache
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {before out : Stack R MB} {ss ss' : Sockets} {changed : Bool}
    {cache : Stack R MB → Prop} (keeps : UdpCachePreservedByReadback cache)
    (valid : cache before)
    (copies : ∀ {lower cached : Stack R MB},
      (lower = before ∨ ∃ drained, Stack.drain_link_up (socketUpper tcp udp) before ss = ok (lower, drained)) →
      Stack.copied lower = ok cached → cache cached)
    (returned : Stack.poll_maintenance_now (socketUpper tcp udp) before ss = ok (changed, out, ss')) :
    cache out := by
  change Stack.poll_maintenance_now (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp)
    before ss = _ at returned
  rw [poll_maintenance_now_eq] at returned
  obtain ⟨⟨lower, afterLink⟩, drain, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨⟨changed', synced⟩, refresh, rest⟩ := Library.bind_ok_inv rest
  have output := Library.ok_inj rest
  simp only [Prod.mk.injEq] at output
  obtain ⟨rfl, rfl, _⟩ := output
  have facts : cache lower ∧
      (lower = before ∨ ∃ drained, Stack.drain_link_up (socketUpper tcp udp) before ss = ok (lower, drained)) := by
    split at drain
    · obtain ⟨primary, addresses, _⟩ := drain_link_up_keeps_udp_source_fields (socketUpper tcp udp) drain
      exact ⟨keeps valid primary addresses, .inr ⟨afterLink, drain⟩⟩
    · obtain ⟨rfl, _⟩ := Library.ok_pair_inj drain
      exact ⟨valid, .inl rfl⟩
  exact sync6_preserves_cache facts.1 refresh (copies facts.2)

theorem poll_maintenance_now_preserves_udp_sources
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {before out : Stack R MB} {ss ss' : Sockets} {changed : Bool}
    (valid : StackUdpSourcesValid before)
    (copies : ∀ {lower cached : Stack R MB},
      (lower = before ∨ ∃ drained, Stack.drain_link_up (socketUpper tcp udp) before ss = ok (lower, drained)) →
      Stack.copied lower = ok cached → StackUdpSourcesValid cached)
    (returned : Stack.poll_maintenance_now (socketUpper tcp udp) before ss = ok (changed, out, ss')) :
    StackUdpSourcesValid out :=
  poll_maintenance_now_preserves_udp_cache tcp udp StackUdpSourcesValid.of_cache_eq valid copies returned

/-- Socket synchronization within the pull phase retains the source cache
returned by maintenance. -/
theorem pull_phase_preserves_udp_cache
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {before out : iface.InterfaceOf R MB} {ss ss' : Sockets} {empty : Bool}
    {cache : Stack R MB → Prop} (keeps : UdpCachePreservedByReadback cache)
    (valid : cache before.stack)
    (copies : ∀ {lower cached : Stack R MB},
      (lower = before.stack ∨
        ∃ drained, Stack.drain_link_up (socketUpper tcp udp) before.stack ss = ok (lower, drained)) →
      Stack.copied lower = ok cached → cache cached)
    (returned : iface.InterfaceOf.pull_phase tcp udp before ss = ok (empty, out, ss')) :
    cache out.stack := by
  have native := returned
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, stack, middle⟩, maintained, _⟩ := Library.bind_ok_inv native
  have kept := poll_maintenance_now_preserves_udp_cache tcp udp keeps valid copies maintained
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

theorem pull_phase_preserves_udp_sources
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {before out : iface.InterfaceOf R MB} {ss ss' : Sockets} {empty : Bool}
    (valid : StackUdpSourcesValid before.stack)
    (copies : ∀ {lower cached : Stack R MB},
      (lower = before.stack ∨
        ∃ drained, Stack.drain_link_up (socketUpper tcp udp) before.stack ss = ok (lower, drained)) →
      Stack.copied lower = ok cached → StackUdpSourcesValid cached)
    (returned : iface.InterfaceOf.pull_phase tcp udp before ss = ok (empty, out, ss')) :
    StackUdpSourcesValid out.stack :=
  pull_phase_preserves_udp_cache tcp udp StackUdpSourcesValid.of_cache_eq valid copies returned

private theorem advance_time_preserves_udp_cache
    {before out : iface.InterfaceOf R MB} {timestamp effective : time.Instant} (ss : Sockets)
    {cache : Stack R MB → Prop} (keeps : UdpCachePreservedByReadback cache)
    (valid : cache before.stack)
    (returned : iface.InterfaceOf.advance_time before timestamp = ok (effective, out)) :
    cache out.stack := by
  obtain ⟨tick, next, result, _, _, _, stackEq, _, _, _, _⟩ :=
    advance_time_related before timestamp ss
      (control := initControl) (joined := joinedView before ss initControl) rfl
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (result.symm.trans returned)
  have primary := congrArg Stack.sources stackEq
  have addresses := congrArg Stack.addresses stackEq
  exact keeps valid primary addresses

private theorem set_acquiring4_preserves_udp_cache
    {before out : Stack R MB} {active : Bool} {cache : Stack R MB → Prop}
    (keeps : UdpCachePreservedByReadback cache) (valid : cache before)
    (returned : Stack.set_acquiring4 before active = ok out) :
    cache out := by
  unfold Stack.set_acquiring4 at returned
  cases medium : before.link.medium <;>
    rw [medium] at returned <;>
    obtain ⟨_, _, result⟩ := Library.bind_ok_inv returned <;>
    cases Library.ok_inj result <;> exact keeps valid rfl rfl

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr

/-- The entire prefix carries valid cached UDP sources, using the native
configuration and IP address-copy evidence at the steps that may refresh them. -/
theorem poll_before_egress_preserves_udp_cache
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {start : State} {input : Input} {timestamp : time.Instant}
    {cache : Stack R MB → Prop} (keeps : UdpCachePreservedByReadback cache)
    (valid : cache start.ifaceState.stack)
    (configuration : ∀ {effective timed out applied},
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (effective, timed) →
      Stack.configure timed.stack timed.cx.addressing.v4 timed.cx.addressing.n4
        timed.cx.addressing.v6 timed.cx.addressing.n6 timed.cx.addressing.routing = ok (applied, out) →
      cache timed.stack → cache out)
    (maintenanceCopies : ∀ {before out : iface.InterfaceOf R MB}
      {ss ss' : Sockets} {empty : Bool} {lower cached : Stack R MB},
      iface.InterfaceOf.pull_phase tcp udp before ss = ok (empty, out, ss') →
      (lower = before.stack ∨
        ∃ drained, Stack.drain_link_up (socketUpper tcp udp) before.stack ss = ok (lower, drained)) →
      Stack.copied lower = ok cached → cache cached)
    (returned : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    cache input.state.ifaceState.stack := by
  have pullValid : ∀ {s next : iface.InterfaceOf R MB} {ss nextSockets : Sockets} {empty : Bool},
      cache s.stack →
      iface.InterfaceOf.pull_phase tcp udp s ss = ok (empty, next, nextSockets) →
      cache next.stack :=
    fun h pull => pull_phase_preserves_udp_cache tcp udp keeps h (maintenanceCopies pull) pull
  have receivePull : ∀ {isIp : Bool} {ready : State} {time : time.Instant},
      cache ready.ifaceState.stack →
      (do
        let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp ready.ifaceState ready.sockets
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
          driver tcp udp state time ready.dev sockets
        let (empty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
        ok (PollEgressInput.mk ⟨state, dev, sockets⟩ time isIp received empty)) = ok input →
      cache input.state.ifaceState.stack := by
    intro isIp ready time atCache run
    obtain ⟨⟨_, _, _⟩, pull0, rest⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _, _, _⟩, receive, rest⟩ := Library.bind_ok_inv rest
    obtain ⟨⟨_, _, _⟩, pull, rest⟩ := Library.bind_ok_inv rest
    cases Library.ok_inj rest
    have pulled0 := pullValid atCache pull0
    obtain ⟨primary, addresses, _⟩ := receive_frames_keeps_udp_source_fields isIp false driver tcp udp receive
    exact pullValid (keeps pulled0 primary addresses) pull
  unfold pollBeforeEgress at returned
  obtain ⟨isIp, _, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨effective, timed, _⟩, clock, returned⟩ := Library.bind_ok_inv returned
  have advance := (advance_clocks_inv clock).1
  have timedValid := advance_time_preserves_udp_cache start.sockets keeps valid advance
  obtain ⟨configured, routes, returned⟩ := Library.bind_ok_inv returned
  have configuredValid : cache configured.stack := by
    split at routes
    · unfold iface.InterfaceOf.routes_due at routes
      obtain ⟨⟨applied, stack⟩, config, routes⟩ := Library.bind_ok_inv routes
      cases Library.ok_inj routes
      exact configuration advance config timedValid
    · cases Library.ok_inj routes
      exact timedValid
  obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
  split at returned
  · obtain ⟨boot, _, returned⟩ := Library.bind_ok_inv returned
    cases boot with
    | false =>
      obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
      exact receivePull configuredValid returned
    | true =>
      obtain ⟨⟨_, _⟩, _, returned⟩ := Library.bind_ok_inv returned
      obtain ⟨⟨_, _, _⟩, beforeReceive, returned⟩ := Library.bind_ok_inv returned
      have pulled := pullValid configuredValid beforeReceive
      obtain ⟨⟨_, _⟩, _, returned⟩ := Library.bind_ok_inv returned
      obtain ⟨_, enable, returned⟩ := Library.bind_ok_inv returned
      have enabled := set_acquiring4_preserves_udp_cache keeps pulled enable
      obtain ⟨⟨_, _, _, _⟩, receive, returned⟩ := Library.bind_ok_inv returned
      obtain ⟨primary, addresses, _⟩ := receive_frames_keeps_udp_source_fields false true driver tcp udp receive
      obtain ⟨_, disable, returned⟩ := Library.bind_ok_inv returned
      have disabled := set_acquiring4_preserves_udp_cache keeps (keeps enabled primary addresses) disable
      obtain ⟨⟨_, _, _⟩, afterReceive, returned⟩ := Library.bind_ok_inv returned
      obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj returned
      exact pullValid disabled afterReceive
  · exact receivePull configuredValid returned

theorem poll_before_egress_preserves_udp_sources
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {start : State} {input : Input} {timestamp : time.Instant}
    (valid : StackUdpSourcesValid start.ifaceState.stack)
    (configuration : ∀ {effective timed out applied},
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (effective, timed) →
      Stack.configure timed.stack timed.cx.addressing.v4 timed.cx.addressing.n4
        timed.cx.addressing.v6 timed.cx.addressing.n6 timed.cx.addressing.routing = ok (applied, out) →
      StackUdpSourcesValid timed.stack → StackUdpSourcesValid out)
    (maintenanceCopies : ∀ {before out : iface.InterfaceOf R MB}
      {ss ss' : Sockets} {empty : Bool} {lower cached : Stack R MB},
      iface.InterfaceOf.pull_phase tcp udp before ss = ok (empty, out, ss') →
      (lower = before.stack ∨
        ∃ drained, Stack.drain_link_up (socketUpper tcp udp) before.stack ss = ok (lower, drained)) →
      Stack.copied lower = ok cached → StackUdpSourcesValid cached)
    (returned : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    StackUdpSourcesValid input.state.ifaceState.stack :=
  poll_before_egress_preserves_udp_cache driver tcp udp StackUdpSourcesValid.of_cache_eq valid configuration maintenanceCopies returned

#print axioms sync_link_due_keeps_udp_source_fields
#print axioms deliver_frame_keeps_udp_source_fields
#print axioms deliver_frame_eth_keeps_udp_source_fields
#print axioms deliver_frame_ip_keeps_udp_source_fields
#print axioms receive_frames_keeps_udp_source_fields
#print axioms drain_link_up_keeps_udp_source_fields
#print axioms StackUdpSourcesValid.of_cache_eq
#print axioms StackUdpAddressValidity.of_cache_eq
#print axioms poll_maintenance_now_preserves_udp_sources
#print axioms pull_phase_preserves_udp_sources
#print axioms poll_before_egress_preserves_udp_cache
#print axioms poll_before_egress_preserves_udp_sources

end StackGlue.Poll
