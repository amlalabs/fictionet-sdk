import FictionetStack.Groups.iface_InterfaceOf_set_addressing
import StackProofs.Top.Glue.ClockedSockets
import StackProofs.Top.Glue.PollAddressedTransportReplay
import StackProofs.Top.Glue.PollEntryAcquireReplay
import StackProofs.Top.Glue.PollEntrySocketSyncRows
import StackProofs.Top.Glue.PollEntryRoutesReplay
import StackProofs.Top.Glue.PollEntryDrainRows
import StackProofs.Top.Glue.PollEntryReceiveRows
import StackProofs.Top.Glue.PollStateInvariant
import StackProofs.Top.Glue.PollTcpIngressRows
import StackProofs.Effect.Stack.ConfigGen

/-! Entry replay under the same configuration and transport API as egress. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The native report, route, acquisition, socket sync and addressed transport calls. -/
abbrev openPollAddressedConfigApi
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) (allowTcp : Bool := true) :=
  pollAddressedTransportApi (R := R) (MB := MB) tcp udp
    (chainRoutesApi (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu) allowTcp))

theorem with_addressed_config_api {deviceMtu : U32} {before after : Layers}
    (run : PollReach tcp udp (openPollApi tcp udp deviceMtu) before after) (allowTcp : Bool := true) :
    PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) before after :=
  with_addressed_transport_api (run.withAcquireCalls.withSocketSyncCalls allowTcp).withRoutesCalls

/-- At native sync points, the reached row view supplies the MTU match when
the configured history omits TCP synchronization requests. -/
abbrev ConfiguredSyncAdmission
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) (allowTcp : Bool) (initial : Layers) : Prop :=
  ∀ {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control} {joined : Layers},
    (allowTcp = false → s.cx.device_ip_mtu = deviceMtu) →
    PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined →
    RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s ss control joined →
    allowTcp = true ∨ s.cx.device_ip_mtu = ss.tcp.host.device_mtu

theorem advance_time_keeps_context
    {before after : iface.InterfaceOf R MB} {timestamp effective : time.Instant}
    (run : iface.InterfaceOf.advance_time before timestamp = ok (effective, after)) :
    after.cx = before.cx := by
  unfold iface.InterfaceOf.advance_time at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases (Library.ok_pair_inj run).2
    rfl
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    rfl

/-- A deferred addressing update records the requested context and clears the
pending change when applied. If native configuration refuses it, the installed
stack is preserved while the context still holds the request. -/
theorem set_addressing_routes_due_iff
    (before after : iface.InterfaceOf R MB) (addressing : iface.Addressing) :
    (do
      let pending ← iface.InterfaceOf.set_addressing before addressing
      iface.InterfaceOf.routes_due pending) = ok after ↔
    ∃ (applied : Bool) (stack : Stack R MB),
      Stack.configure before.stack addressing.v4 addressing.n4 addressing.v6 addressing.n6
        addressing.routing = ok (applied, stack) ∧
      after = { before with cx := { before.cx with addressing }, changed := false, stack } ∧
      (applied = false → stack = before.stack) := by
  simp only [iface.InterfaceOf.set_addressing, Std.bind_ok, iface.InterfaceOf.routes_due]
  constructor
  · intro run
    obtain ⟨⟨applied, stack⟩, configured, returned⟩ := Library.bind_ok_inv run
    exact ⟨applied, stack, configured, (Library.ok_inj returned).symm,
      (stack_configure_return_fields configured).1⟩
  · rintro ⟨applied, stack, configured, rfl, _⟩
    rw [configured, Std.bind_ok]
    rfl

theorem routes_due_keeps_context {before after : iface.InterfaceOf R MB}
    (run : iface.InterfaceOf.routes_due before = ok after) : after.cx = before.cx := by
  unfold iface.InterfaceOf.routes_due at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

/-- After the routes that came due, no setting is left to apply. -/
theorem due_routes_settle {timed configured : iface.InterfaceOf R MB}
    (run : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok configured) :
    configured.changed = false := by
  split at run
  next =>
    unfold iface.InterfaceOf.routes_due at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rfl
  next still => cases Library.ok_inj run; exact Bool.eq_false_iff.mpr still

/-- Attach the scheduled transport send to the configured call history and
to the actual granted device buffer and transmitted bytes. -/
theorem scheduled_upper_send_of_addressed_config
    {deviceMtu : U32} {initial before after : Layers} {tick : U64}
    {now : time.Instant} {dev written : D} {len : Usize}
    {grant room assembled frame : Slice U8} {back : Option (Slice U8) → D}
    (reach : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial before)
    (prepared : scheduledUpperSend (StackDriven.Prepare.networkTakes R MB).LayerInst
      (StackDriven.Prepare.transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).LayerInst before tick room assembled =
      ok (some (after, frame.val)))
    (transmit : driver.transmit dev now len = ok (some grant, back))
    (exactLen : grant.len = len)
    (wire : driver.send (back (some frame)) = ok written) :
    PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial after ∧
      TxDeviceTrace driver now dev [⟨dev, len, grant, frame, written⟩] written := by
  have ran : PollReach tcp udp (openPollApi tcp udp deviceMtu) before after :=
    scheduled_upper_send_reaches .start prepared
  exact ⟨reach.append (with_addressed_config_api ran), .sent transmit exactLen wire (.nil written)⟩

/-- Retain the native upper reservation and record the denied device loan
with its original buffer writeback. -/
theorem scheduled_upper_denial_of_addressed_config
    {deviceMtu : U32} {initial before after : Layers} {tick : U64}
    {now : time.Instant} {dev : D} {len : Usize} {back : Option (Slice U8) → D}
    (reach : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial before)
    (reserved : scheduledUpperReserve (StackDriven.Prepare.networkTakes R MB).LayerInst
      (StackDriven.Prepare.transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).LayerInst before tick = ok (some (after, len)))
    (lent : iface.egress.lent driver dev now len = ok (none, back)) :
    PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial after ∧
      TxDeviceTrace driver now dev [] (back none) := by
  have ran : PollReach tcp udp (openPollApi tcp udp deviceMtu) before after :=
    scheduled_upper_reservation_reaches .start reserved
  cases transmit_receipt_of_lent lent with
  | denied transmit unavailable =>
    exact ⟨reach.append (with_addressed_config_api ran), .denied transmit unavailable (.nil _)⟩

/-- Replay a native denied reservation on the joined TCP table and retain
the exact denial and socket writebacks in the configured history. -/
theorem scheduled_upper_denial_of_addressed_config_by_rows
    {deviceMtu : U32} {allowTcp : Bool} {initial : Layers} {point : Point}
    {after : State} {now : time.Instant}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {outer : layer.Header fictionet_interface_frames.Device} {total : Usize}
    {raw : Option (Slice U8)} {back : Option (Slice U8) → D}
    (rows : RowsLawful TcpRows)
    (reach : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial point.joined)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (prepared : (StackDriven.Prepare.transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare
      (joinedView point.concrete.ifaceState point.concrete.sockets point.control).upper
      point.concrete.ifaceState.stack.last_now =
        ok (some unit, (joinedView after.ifaceState after.sockets
          { point.control with transportPending := .Upper outer.len unit.requested total }).upper))
    (header : (StackDriven.Prepare.networkTakes R MB).LayerInst.header
      (joinedView point.concrete.ifaceState point.concrete.sockets point.control).lower unit.requested =
        ok (.Now outer, (joinedView after.ifaceState after.sockets
          { point.control with transportPending := .Upper outer.len unit.requested total }).lower))
    (added : outer.len + unit.len = ok total)
    (transmit : driver.transmit point.concrete.dev now (if total < outer.least then outer.least else total) =
      ok (raw, back))
    (denial : raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < (if total < outer.least then outer.least else total))
    (writeback : after.dev = back raw) :
    ∃ joined,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined ∧
      RelatedByRows TcpRows after.ifaceState after.sockets
        { point.control with transportPending := .Upper outer.len unit.requested total } joined ∧
      TxDeviceTrace driver now point.concrete.dev [] after.dev := by
  obtain ⟨_, reserved, agrees⟩ := scheduled_upper_reservation_by_rows rows related.1 prepared header added rfl
  rw [← related.2] at reserved
  have ran : PollReach tcp udp (openPollApi tcp udp deviceMtu) point.joined _ :=
    scheduled_upper_reservation_reaches .start reserved
  refine ⟨_, reach.append (with_addressed_config_api ran allowTcp), Related.byRows rfl |>.writeTcpRows agrees, ?_⟩
  rw [writeback]
  exact .denied transmit denial (.nil _)

/-- Replay the transport retry with the actual joined TCP table and leave
the following lower step to the handoff. -/
theorem scheduled_upper_retry_of_addressed_config_by_rows
    {deviceMtu : U32} {allowTcp : Bool} {initial : Layers} {point : Point} {after : State}
    {networkPending : layer.Pending (fictionet_interface_packets.Frame U32)}
    (rows : RowsLawful TcpRows)
    (reach : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial point.joined)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (retried : scheduledUpperRetry (StackDriven.Prepare.networkTakes R MB).LayerInst
      (StackDriven.Prepare.transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).LayerInst
      (joinedView point.concrete.ifaceState point.concrete.sockets point.control)
      point.concrete.ifaceState.stack.last_now =
      ok (some (joinedView after.ifaceState after.sockets
        { point.control with networkPending, transportPending := .Nothing }))) :
    ∃ joined,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined ∧
      RelatedByRows TcpRows after.ifaceState after.sockets
        { point.control with networkPending, transportPending := .Nothing } joined := by
  obtain ⟨_, replayed, agrees⟩ := scheduled_upper_retry_by_rows rows related.1 retried
  rw [← related.2] at replayed
  have ran : PollReach tcp udp (openPollApi tcp udp deviceMtu) point.joined _ :=
    scheduled_upper_retry_reaches .start replayed
  exact ⟨_, reach.append (with_addressed_config_api ran allowTcp), Related.byRows rfl |>.writeTcpRows agrees⟩

/-- The entry report replay stays available after adding the native config calls. -/
theorem prefixReplay_with_addressed_config {initial : Layers} {deviceMtu : U32} :
    PrefixReplay tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial :=
  PrefixReplay.lift (fun {init} =>
    prefixReplay_with_addressed_pulls (initial := init)) with_addressed_config_api

/-- Replay every observed configuration write under the common poll API. -/
theorem prefixOperations_of_addressed_config {initial : Layers} {deviceMtu : U32}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop} :
    PrefixOperations tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial live where
  routesApplied _ _ _ _ _ prior related _ ran := by
    obtain ⟨reached, medium⟩ := routes_applied_reaches Reach.start related ran
      (api := chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu))
    exact ⟨prior.append (with_addressed_transport_api reached), medium⟩
  syncSocketsSlow _ _ _ _ _ prior related _ ran := by
    have reached := sync_sockets_slow_reaches_of_lift (deviceMtu := deviceMtu)
      (fun base => base.withAcquireCalls) Reach.start related ran
    exact prior.append (with_addressed_transport_api reached.withRoutesCalls)
  setAcquiring4 _ _ _ _ _ _ prior related _ ran :=
    set_acquiring4_reaches_of_lift
      (fun step => with_addressed_transport_api step.withSocketSyncCalls.withRoutesCalls) prior related ran

/-- Native route configuration works with the reached TCP row table unchanged. -/
theorem routes_applied_reaches_in_addressed_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool} {s : iface.InterfaceOf R MB}
    {next : Stack R MB} {ss : Sockets} {control : Control}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ran : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, next)) :
    ∃ final, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows { s with stack := next, changed := false } ss control final ∧
      final.upper = joined.upper ∧ next.link.medium = s.stack.link.medium := by
  let view : Sockets := { ss with tcp := { ss.tcp with host := { ss.tcp.host with
    rows := joined.upper.first.rows } } }
  have exactView : Related s view control joined := related.2
  obtain ⟨replayed, medium⟩ := routes_applied_reaches Reach.start exactView ran
    (tcp := tcp) (udp := udp)
    (api := chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu) allowTcp)
  have turn : next.turn = s.stack.turn := (stack_configure_factor ran).2.2.2.1
  refine ⟨_, prior.append (with_addressed_transport_api replayed), ⟨related.1, rfl⟩, ?_, medium⟩
  rw [exactView]
  simp only [joinedView, turn]

/-- IPv4 acquisition records its actual IP write without changing either transport view. -/
theorem set_acquiring4_reaches_in_addressed_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool} {s : iface.InterfaceOf R MB}
    {next : Stack R MB} {ss : Sockets} {control : Control} {active : Bool}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ran : Stack.set_acquiring4 s.stack active = ok next) :
    ∃ final, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows { s with stack := next } ss control final ∧
      final.upper = joined.upper := by
  let view : Sockets := { ss with tcp := { ss.tcp with host := { ss.tcp.host with
    rows := joined.upper.first.rows } } }
  have exactView : Related s view control joined := related.2
  have replayed := set_acquiring4_reaches_of_lift
    (fun step => with_addressed_transport_api (step.withSocketSyncCalls allowTcp).withRoutesCalls)
    prior exactView ran
  obtain ⟨write, _⟩ := set_acquiring4_related s view active exactView
  have same := Library.ok_inj (ran.symm.trans write)
  refine ⟨_, replayed, ⟨related.1, rfl⟩, ?_⟩
  rw [same, exactView]
  rfl

/-- The configured API keeps both TCP row views through native socket synchronization. -/
theorem sync_sockets_slow_reaches_in_addressed_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool} {s : iface.InterfaceOf R MB}
    {ss next : Sockets} {control : Control}
    (rows : RowsLawful TcpRows)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ran : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok next)
    (admission : allowTcp = true ∨ s.cx.device_ip_mtu = ss.tcp.host.device_mtu := by
      exact .inl rfl) :
    ∃ final, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows s next control final := by
  obtain ⟨final, reached, kept⟩ := sync_sockets_slow_reaches_by_rows_of_lift
    (deviceMtu := deviceMtu) (allowTcp := allowTcp) rows (fun base => base.withAcquireCalls) Reach.start related ran admission
  exact ⟨final, prior.append (with_addressed_transport_api reached.withRoutesCalls), kept⟩

/-- Bootstrap synchronization and the run's actual acquisition bit preserve the reached row view. -/
theorem prepare_bootstrap_reaches_in_addressed_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool} {s : iface.InterfaceOf R MB}
    {ss next : Sockets} {control : Control} {active : Bool}
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst ss.udp.count ss.udp.udp)
    (ran : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s ss = ok (active, next))
    (contextMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu := by simp)
    (admitSync : ConfiguredSyncAdmission tcp udp deviceMtu allowTcp initial := by
      exact fun {_ _ _ _} _ _ _ => .inl rfl) :
    ∃ final, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows s next control final ∧
      PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst next.udp.count next.udp.udp ∧
      facade.has_aux_flag next.config_gen = ok active ∧
      next.tcp.host.too_big = ss.tcp.host.too_big ∧ next.udp.udp.too_big = ss.udp.udp.too_big := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at ran
  simp only [StackEffect.config_gen_eq] at ran
  rw [Std.bind_ok] at ran
  obtain ⟨needs, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨middle, synced, ran⟩ := Library.bind_ok_inv ran
  have kept : ∃ joined', PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined' ∧
      RelatedByRows TcpRows s middle control joined' ∧
      PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst middle.udp.count middle.udp.udp ∧
      middle.tcp.host.too_big = ss.tcp.host.too_big ∧ middle.udp.udp.too_big = ss.udp.udp.too_big := by
    cases needs with
    | false =>
      cases Library.ok_inj synced
      exact ⟨joined, prior, related, ready, rfl, rfl⟩
    | true =>
      obtain ⟨joined', reached, byRows⟩ :=
        sync_sockets_slow_reaches_in_addressed_config_by_rows tcpRows prior related synced (admitSync contextMtu prior related)
      obtain ⟨ready', count, _, _, udpNotice, tcpNotice, _, _⟩ := sync_socket_fields udpRows ready synced
      exact ⟨joined', reached, byRows, count.symm ▸ ready', tcpNotice, udpNotice⟩
  obtain ⟨joined', reached, byRows, ready', tcpNotice, udpNotice⟩ := kept
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at ran
  obtain ⟨bit, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨gen, set, flag⟩ := has_aux_flag_aux_gen_set middle.config_gen bit
  rw [set, Std.bind_ok] at ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨joined', reached, byRows, ready', flag, tcpNotice, udpNotice⟩

/-- Replay the actual pull phase, including optional socket sync, on both row views. -/
theorem pull_phase_reaches_in_addressed_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool} {s next : iface.InterfaceOf R MB}
    {ss after : Sockets} {control : Control} {udpEmpty : Bool}
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst ss.udp.count ss.udp.udp)
    (linkDue : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val)
    (ran : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, next, after))
    (contextMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu := by simp)
    (admitSync : ConfiguredSyncAdmission tcp udp deviceMtu allowTcp initial := by
      exact fun {_ _ _ _} _ _ _ => .inl rfl) :
    ∃ final, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows next after control final ∧
      PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst after.udp.count after.udp.udp ∧
      next.now = s.now ∧ next.cx = s.cx ∧ next.changed = s.changed ∧
      next.stack.last_now = s.stack.last_now ∧ next.stack.turn = s.stack.turn ∧
      next.stack.link.medium = s.stack.link.medium ∧
      next.stack.link_due.val = min next.stack.link.due.val next.stack.link.arp_due.val ∧
      after.tcp.host.reports_owed = false ∧
      after.tcp.host.too_big = ss.tcp.host.too_big ∧ after.udp.udp.too_big = ss.udp.udp.too_big ∧
      (udpEmpty = true →
        after.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp after.udp = ok false) := by
  have readyAfter := PrefixUdp.pull_phase_ready udpRows ready ran
  have native := ran
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, stack, middle⟩, maintained, _⟩ := Library.bind_ok_inv native
  obtain ⟨reached, maintainedReach, maintainedRows, clock, turn, due, reports, tcpNotice, udpNotice, udpQuiet⟩ :=
    poll_maintenance_addressed_reaches_by_rows (deviceMtu := deviceMtu) tcpRows
      Reach.start related linkDue maintained
  have medium := maintenance_keeps_medium tcp udp (self := s) maintained
  have phaseReach := prior.append (with_addressed_config_api maintainedReach allowTcp)
  rw [pull_phase_eq tcp udp s ss maintained] at ran
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl, rfl⟩ := ran
    exact ⟨reached, phaseReach, maintainedRows, readyAfter, rfl, rfl, rfl,
      clock, turn, medium, due, reports, tcpNotice, udpNotice, udpQuiet⟩
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨needs, _, ran⟩ := Library.bind_ok_inv ran
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl, rfl⟩ := ran
      exact ⟨reached, phaseReach, maintainedRows, readyAfter, rfl, rfl, rfl,
      clock, turn, medium, due, reports, tcpNotice, udpNotice, udpQuiet⟩
    | true =>
      simp only [↓reduceIte] at ran
      obtain ⟨_, synced, ran⟩ := Library.bind_ok_inv ran
      have result := Library.ok_inj ran
      simp only [Prod.mk.injEq] at result
      obtain ⟨rfl, rfl, rfl⟩ := result
      obtain ⟨final, finalReach, finalRows⟩ :=
        sync_sockets_slow_reaches_in_addressed_config_by_rows tcpRows phaseReach maintainedRows synced
          (admitSync contextMtu phaseReach maintainedRows)
      have readyMiddle := PrefixUdp.maintenance_ready udpRows (s := s) ready maintained
      obtain ⟨_, _, _, error, syncUdp, syncTcp, syncReports, _⟩ := sync_socket_fields udpRows readyMiddle synced
      refine ⟨final, finalReach, finalRows, readyAfter, rfl, rfl, rfl,
        clock, turn, medium, due, syncReports.trans reports, syncTcp.trans tcpNotice,
        syncUdp.trans udpNotice, fun quiet => ⟨error.trans (udpQuiet quiet).1, ?_⟩⟩
      exact sync_preserves_waiting_false udpRows readyMiddle synced (udpQuiet quiet).2

/-- Egress inputs established by the configured entry on row-agreeing views. -/
structure EgressEntryByRows
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (input : Input) (start control : Control) (joined : Layers) : Prop where
  live : UdpLiveEgressPoint tcp udp ⟨input.state, control, joined⟩
  ifaceInv : PollIfaceInvariants input.state.ifaceState
  medium : (input.isIp = true → input.state.ifaceState.stack.link.medium = .Ip) ∧
    (input.isIp = false → input.state.ifaceState.stack.link.medium = .Ethernet)
  now : input.state.ifaceState.now = input.now
  changedFalse : input.state.ifaceState.changed = false
  pathNoticesEmpty : input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none
  tcpReportsEmpty : input.state.sockets.tcp.host.reports_owed = false
  udpEmpty : input.udpEmpty = true → input.state.sockets.udp.udp.send_error = none ∧
    sockets.udp.UdpSockets.waiting udp input.state.sockets.udp = ok false
  pendingKept : control.networkPending = start.networkPending ∧
    control.transportPending = start.transportPending

/-- The ordinary ingress and pull phase produce the exact egress input from
both row views, without a TCP deadline-cache premise. -/
theorem ordinary_before_egress_reaches_addressed_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool} {isIp : Bool} {start : State}
    {now : time.Instant} {input : Input} {control : Control}
    (tcpRows : RowsLawful TcpRows) (tcpArrival : TcpArrivalRows tcp)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows start.ifaceState start.sockets control joined)
    (ready : PrefixUdp.socketReady udp start.sockets)
    (medium : (isIp = true → start.ifaceState.stack.link.medium = .Ip) ∧
      (isIp = false → start.ifaceState.stack.link.medium = .Ethernet))
    (nowEq : start.ifaceState.now = now) (changedFalse : start.ifaceState.changed = false)
    (inv : PollIfaceInvariants start.ifaceState)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (run : (do
      let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp start.ifaceState start.sockets
      let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
        driver tcp udp state now start.dev sockets
      let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
      ok ⟨⟨state, dev, sockets⟩, now, isIp, received, udpEmpty⟩) = ok input)
    (contextMtu : allowTcp = false → start.ifaceState.cx.device_ip_mtu = deviceMtu := by simp)
    (admitSync : ConfiguredSyncAdmission tcp udp deviceMtu allowTcp initial := by
      exact fun {_ _ _ _} _ _ _ => .inl rfl) :
    ∃ frames control' final,
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧ input.received = !frames.isEmpty ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      EgressEntryByRows tcp udp input control control' final := by
  obtain ⟨⟨_, _, _⟩, prePulled, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _, _⟩, received, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _⟩, pulled, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨_, preReach, preRows, preReady, preNow, preContext, preChanged, preClock, _, preMedium,
    preDue, _, preTcp, preUdp, _⟩ :=
    pull_phase_reaches_in_addressed_config_by_rows tcpRows udpRows prior related ready inv.linkDue
      prePulled contextMtu admitSync
  obtain ⟨frames, control', _, trace, flag, rxReach, rxRows, rxTcp, rxUdp, networkPending,
    transportPending, rxNow, rxContext, rxChanged, rxClock, _, rxMedium, rxReady, rxDue⟩ :=
    receive_frames_reaches_by_rows tcpRows tcpArrival udpRows entries preReach
      (fun _ => ⟨fun ip => preMedium.trans (medium.1 ip), fun eth => preMedium.trans (medium.2 eth)⟩)
      preRows ⟨preTcp.trans quiet.1, preUdp.trans quiet.2⟩ preReady preDue received
  obtain ⟨final, reached, keptRows, keptReady, pullNow, _, pullChanged, pullClock, _, pullMedium,
    due, reports, tcpNotice, udpNotice, udpEmpty⟩ :=
    pull_phase_reaches_in_addressed_config_by_rows tcpRows udpRows rxReach rxRows rxReady rxDue pulled
      (fun disabled => by rw [rxContext, preContext]; exact contextMtu disabled) admitSync
  have keptMedium := pullMedium.trans (rxMedium.trans preMedium)
  refine ⟨frames, control', final, trace, flag, reached, ⟨⟨keptRows, keptReady⟩, ?_,
    ⟨fun ip => keptMedium.trans (medium.1 ip), fun eth => keptMedium.trans (medium.2 eth)⟩,
    pullNow.trans (rxNow.trans (preNow.trans nowEq)),
    pullChanged.trans (rxChanged.trans (preChanged.trans changedFalse)),
    ⟨tcpNotice.trans rxTcp, udpNotice.trans rxUdp⟩, reports, udpEmpty, ⟨networkPending, transportPending⟩⟩⟩
  exact ⟨by rw [pullClock, rxClock, preClock]; exact inv.lastNowLeMax,
    by rw [pullNow, rxNow, preNow, pullClock, rxClock, preClock]; exact inv.clockMicros, due⟩

private theorem set_acquiring4_fields {s : iface.InterfaceOf R MB} {stack : Stack R MB}
    {ss : Sockets} {control : Control} {active : Bool}
    (run : Stack.set_acquiring4 s.stack active = ok stack) :
    stack.last_now = s.stack.last_now ∧ stack.link = s.stack.link ∧ stack.link_due = s.stack.link_due := by
  obtain ⟨write, _⟩ := set_acquiring4_related s ss active
    (control := control) (joined := joinedView s ss control) rfl
  cases Library.ok_inj (run.symm.trans write)
  exact ⟨rfl, rfl, rfl⟩

/-- The acquisition ingress uses the returned auxiliary flag, runs the real
receive loop and clears acquisition before the final native maintenance phase. -/
theorem acquisition_before_egress_reaches_addressed_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool} {start : State}
    {now : time.Instant} {input : Input} {control : Control}
    (tcpRows : RowsLawful TcpRows) (tcpArrival : TcpArrivalRows tcp)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows start.ifaceState start.sockets control joined)
    (ready : PrefixUdp.socketReady udp start.sockets)
    (nowEq : start.ifaceState.now = now) (changedFalse : start.ifaceState.changed = false)
    (inv : PollIfaceInvariants start.ifaceState)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (run : (do
      let (_, sockets) ← iface.InterfaceOf.prepare_sockets_bootstrap tcp udp start.ifaceState start.sockets
      let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp start.ifaceState sockets
      let (active, sockets) ← iface.InterfaceOf.prepare_sockets_bootstrap tcp udp state sockets
      let stack ← Stack.set_acquiring4 state.stack active
      let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames false true
        driver tcp udp { state with stack } now start.dev sockets
      let stack ← Stack.set_acquiring4 state.stack false
      let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp { state with stack } sockets
      let isIp ← Stack.is_ip_medium state.stack
      ok ⟨⟨state, dev, sockets⟩, now, isIp, received, false⟩) = ok input)
    (contextMtu : allowTcp = false → start.ifaceState.cx.device_ip_mtu = deviceMtu := by simp)
    (admitSync : ConfiguredSyncAdmission tcp udp deviceMtu allowTcp initial := by
      exact fun {_ _ _ _} _ _ _ => .inl rfl) :
    ∃ frames control' final,
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧ input.received = !frames.isEmpty ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      EgressEntryByRows tcp udp input control control' final := by
  obtain ⟨⟨_, _⟩, initialBootstrap, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, state, _⟩, initialPull, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, refreshedBootstrap, run⟩ := Library.bind_ok_inv run
  obtain ⟨acquiring, setAcquiring, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, rxState, _, _⟩, received, run⟩ := Library.bind_ok_inv run
  obtain ⟨clear, clearAcquiring, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _⟩, finalPull, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, mediumRead, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨_, firstReach, firstRows, firstReady, _, firstTcp, firstUdp⟩ :=
    prepare_bootstrap_reaches_in_addressed_config_by_rows tcpRows udpRows prior related ready initialBootstrap contextMtu admitSync
  obtain ⟨_, secondReach, secondRows, secondReady, pullNow, pullContext, pullChanged, pullClock,
    _, _, pullDue, _, secondTcp, secondUdp, _⟩ :=
    pull_phase_reaches_in_addressed_config_by_rows tcpRows udpRows firstReach firstRows firstReady
      inv.linkDue initialPull contextMtu admitSync
  obtain ⟨_, bootReach, bootRows, bootReady, _, bootTcp, bootUdp⟩ :=
    prepare_bootstrap_reaches_in_addressed_config_by_rows tcpRows udpRows secondReach secondRows secondReady
      refreshedBootstrap (fun disabled => by rw [pullContext]; exact contextMtu disabled) admitSync
  obtain ⟨_, beforeRxReach, beforeRxRows, _⟩ :=
    set_acquiring4_reaches_in_addressed_config_by_rows bootReach bootRows setAcquiring
  obtain ⟨acquiringClock, acquiringLink, acquiringDue⟩ :=
    set_acquiring4_fields (s := state) (ss := start.sockets) (control := control) setAcquiring
  have beforeRxDue : acquiring.link_due.val = min acquiring.link.due.val acquiring.link.arp_due.val := by
    rw [acquiringDue, acquiringLink]; exact pullDue
  obtain ⟨frames, control', _, trace, flag, rxReach, rxRows, rxTcp, rxUdp, networkPending, transportPending,
    rxNow, rxContext, rxChanged, rxClock, _, _, rxReady, rxDue⟩ :=
    receive_frames_reaches_by_rows tcpRows tcpArrival udpRows entries beforeRxReach (fun impossible => by cases impossible)
      beforeRxRows ⟨bootTcp.trans (secondTcp.trans (firstTcp.trans quiet.1)),
        bootUdp.trans (secondUdp.trans (firstUdp.trans quiet.2))⟩ bootReady beforeRxDue received
  obtain ⟨_, clearedReach, clearedRows, _⟩ :=
    set_acquiring4_reaches_in_addressed_config_by_rows rxReach rxRows clearAcquiring
  obtain ⟨clearClock, clearLink, clearDue⟩ :=
    set_acquiring4_fields (s := rxState) (ss := start.sockets) (control := control') clearAcquiring
  have clearedDue : clear.link_due.val = min clear.link.due.val clear.link.arp_due.val := by
    rw [clearDue, clearLink]; exact rxDue
  obtain ⟨final, reached, keptRows, keptReady, finalNow, _, finalChanged, finalClock, _, _, due, reports,
    tcpNotice, udpNotice, _⟩ :=
    pull_phase_reaches_in_addressed_config_by_rows tcpRows udpRows clearedReach clearedRows
      rxReady clearedDue finalPull (fun disabled => by rw [rxContext, pullContext]; exact contextMtu disabled) admitSync
  refine ⟨frames, control', final, trace, flag, reached, ⟨⟨keptRows, keptReady⟩, ?_, is_ip_medium_spec mediumRead,
    finalNow.trans (rxNow.trans (pullNow.trans nowEq)),
    finalChanged.trans (rxChanged.trans (pullChanged.trans changedFalse)),
    ⟨tcpNotice.trans rxTcp, udpNotice.trans rxUdp⟩, reports, (fun impossible => by cases impossible),
    ⟨networkPending, transportPending⟩⟩⟩
  exact ⟨by rw [finalClock, clearClock, rxClock, acquiringClock, pullClock]; exact inv.lastNowLeMax,
    by rw [finalNow, rxNow, pullNow, finalClock, clearClock, rxClock, acquiringClock, pullClock]; exact inv.clockMicros,
    due⟩

/-- The full configured poll prefix on successive native TCP row views. -/
theorem poll_before_egress_reaches_addressed_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool} {start : State} {timestamp : time.Instant}
    {input : Input} {control : Control}
    (tcpRows : RowsLawful TcpRows) (tcpArrival : TcpArrivalRows tcp)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows start.ifaceState start.sockets control joined)
    (ready : PrefixUdp.socketReady udp start.sockets)
    (inv : PollIfaceInvariants start.ifaceState)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input)
    (contextMtu : allowTcp = false → start.ifaceState.cx.device_ip_mtu = deviceMtu := by simp)
    (admitSync : ConfiguredSyncAdmission tcp udp deviceMtu allowTcp initial := by
      exact fun {_ _ _ _} _ _ _ => .inl rfl) :
    ∃ frames control' final,
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧ input.received = !frames.isEmpty ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      EgressEntryByRows tcp udp input control control' final := by
  unfold pollBeforeEgress at run
  obtain ⟨isIp, mediumRead, run⟩ := Library.bind_ok_inv run
  have medium := is_ip_medium_spec mediumRead
  obtain ⟨⟨now, timed, ss1⟩, clocked, run⟩ := Library.bind_ok_inv run
  obtain ⟨advance, hss1⟩ := advance_clocks_inv clocked
  let view := socketWithRows start.sockets joined.upper.first.rows
  have exactStart : Related start.ifaceState view control joined := related.2
  obtain ⟨_, _, advanceExact, nowEq, _, _, sameStack, _, _, clockInv, exactTimed⟩ :=
    advance_time_related start.ifaceState timestamp view exactStart
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (advance.symm.trans advanceExact)
  obtain ⟨_, bounded, clock⟩ := clockInv inv.lastNowLeMax inv.clockMicros
  have timeRows : RelatedByRows TcpRows timed ss1 control joined := by rw [hss1]; exact ⟨related.1, exactTimed⟩
  have ready1 : PrefixUdp.socketReady udp ss1 := by rw [hss1]; exact ready
  have quiet1 : ss1.tcp.host.too_big = none ∧ ss1.udp.udp.too_big = none := by rw [hss1]; exact quiet
  have timeDue : timed.stack.link_due.val = min timed.stack.link.due.val timed.stack.link.arp_due.val := by
    rw [sameStack]; exact inv.linkDue
  have timeMedium : (isIp = true → timed.stack.link.medium = .Ip) ∧
      (isIp = false → timed.stack.link.medium = .Ethernet) := by
    rw [sameStack]; exact medium
  obtain ⟨cfg, config, run⟩ := Library.bind_ok_inv run
  have cfgContext : cfg.cx = start.ifaceState.cx := by
    have timeContext := advance_time_keeps_context advance
    split at config
    · exact (routes_due_keeps_context config).trans timeContext
    · cases Library.ok_inj config
      exact timeContext
  have cfgMtu : allowTcp = false → cfg.cx.device_ip_mtu = deviceMtu := fun disabled => by
    rw [cfgContext]
    exact contextMtu disabled
  have configured : ∃ current,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial current ∧
      RelatedByRows TcpRows cfg ss1 control current ∧
      PollIfaceInvariants cfg ∧ cfg.now = now ∧ cfg.changed = false ∧
      (isIp = true → cfg.stack.link.medium = .Ip) ∧ (isIp = false → cfg.stack.link.medium = .Ethernet) := by
    cases changed : timed.changed with
    | false =>
      simp only [changed, Bool.false_eq_true, ↓reduceIte, ok.injEq] at config
      subst cfg
      exact ⟨joined, prior, timeRows, ⟨bounded, nowEq.symm ▸ clock, timeDue⟩, nowEq, changed, timeMedium⟩
    | true =>
      simp only [changed, ↓reduceIte] at config
      unfold iface.InterfaceOf.routes_due at config
      obtain ⟨⟨applied, _⟩, wrote, config⟩ := Library.bind_ok_inv config
      cases Library.ok_inj config
      obtain ⟨_, unchanged, updated, _⟩ := routes_due_related timed view wrote exactTimed
      cases applied with
      | false =>
        cases unchanged rfl
        exact ⟨joined, prior, timeRows, ⟨bounded, nowEq.symm ▸ clock, timeDue⟩,
          nowEq, rfl, timeMedium⟩
      | true =>
        obtain ⟨_, finalClock, finalDue, _⟩ := updated rfl
        obtain ⟨current, reached, rows, _, finalMedium⟩ :=
          routes_applied_reaches_in_addressed_config_by_rows prior timeRows wrote
        exact ⟨current, reached, rows, ⟨by rw [finalClock]; exact bounded,
          by rw [nowEq, finalClock]; exact clock, finalDue⟩, nowEq, rfl,
          ⟨fun ip => finalMedium.trans (timeMedium.1 ip), fun eth => finalMedium.trans (timeMedium.2 eth)⟩⟩
  obtain ⟨current, reached, cfgRows, cfgInv, cfgNow, cfgChanged, cfgMedium⟩ := configured
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨bootstrap, _, run⟩ := Library.bind_ok_inv run
    cases bootstrap with
    | true =>
      exact acquisition_before_egress_reaches_addressed_config_by_rows
        (start := { start with ifaceState := cfg, sockets := ss1 }) tcpRows tcpArrival udpRows entries
        reached cfgRows ready1 cfgNow cfgChanged cfgInv quiet1 run cfgMtu admitSync
    | false =>
      obtain ⟨synced, sync, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, syncReach, syncRows⟩ := sync_sockets_slow_reaches_in_addressed_config_by_rows tcpRows reached cfgRows sync (admitSync cfgMtu reached cfgRows)
      obtain ⟨syncReady, count, _, _, udpNotice, tcpNotice, _, _⟩ := sync_socket_fields udpRows ready1 sync
      exact ordinary_before_egress_reaches_addressed_config_by_rows
        (start := { start with ifaceState := cfg, sockets := synced }) tcpRows tcpArrival udpRows entries
        syncReach syncRows (show PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst
          synced.udp.count synced.udp.udp from count.symm ▸ syncReady) cfgMedium cfgNow cfgChanged cfgInv
        ⟨tcpNotice.trans quiet1.1, udpNotice.trans quiet1.2⟩ run cfgMtu admitSync
  · exact ordinary_before_egress_reaches_addressed_config_by_rows
      (start := { start with ifaceState := cfg, sockets := ss1 }) tcpRows tcpArrival udpRows entries
      reached cfgRows ready1 cfgMedium cfgNow cfgChanged cfgInv quiet1 run cfgMtu admitSync

/-- The native configured poll prefix replays on independently written TCP tables. -/
theorem poll_prefix_of_addressed_config
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool} {start : State} {timestamp : time.Instant}
    {input : Input} {control : Control}
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows start.ifaceState start.sockets control joined)
    (ready : PrefixUdp.socketReady udp start.sockets)
    (inv : PollIfaceInvariants start.ifaceState)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input)
    (contextMtu : allowTcp = false → start.ifaceState.cx.device_ip_mtu = deviceMtu := by simp)
    (admitSync : ConfiguredSyncAdmission tcp udp deviceMtu allowTcp initial := by
      exact fun {_ _ _ _} _ _ _ => .inl rfl) :
    ∃ frames control' final,
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧ input.received = !frames.isEmpty ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      EgressEntryByRows tcp udp input control control' final :=
  poll_before_egress_reaches_addressed_config_by_rows tcpRows (tcp_arrival_rows_with_storage tcpRows)
    udpRows entries prior related ready inv quiet run contextMtu admitSync

/-- The native entry execution establishes its reach and socket facts in the
same call API that egress and closing use. -/
theorem PrefixLive.of_addressed_config {initial : Layers} {deviceMtu : U32}
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) :
    PrefixConfigBridge tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (PrefixLive tcp udp (PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial)) :=
  PrefixLive.of_operations tcpRows udpRows entries (prefixReplay_with_addressed_config)
    prefixOperations_of_addressed_config

/-- Assemble configured egress with the live network history on native and
joined states. The idle transport steps and socket writes frame that history. -/
theorem egress_history_of_addressed_config_with_network
    {deviceMtu : U32} {allowTcp : Bool} {initial : Layers} {now : time.Instant}
    {isIp udpEmpty tcpIdle : Bool} {networkLive : Stack R MB → Network R MB → Prop}
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (expires : NetworkExpires (D := D) tcp udp networkLive)
    (lower : ∀ (point : Point) (answer : iface.Went) (stack : Stack R MB) (dev : D),
      UdpNetworkLiveEgressPoint tcp udp networkLive point →
      iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
        point.concrete.dev = ok (answer, stack, dev) →
      ∃ control joined output,
        let next : Point := ⟨{ point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev },
          control, joined⟩
        LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst point answer output next ∧
        RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
        networkLive stack joined.lower)
    (tcpOutcome : ∀ {dev0 : D}, TcpActiveOutcomeAtCursor driver now tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial (UdpNetworkLiveEgressPoint tcp udp networkLive) isIp dev0)
    (udpReplay : ∀ {dev0 : D}, UdpStepOutcomeAtCursor driver now tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial (UdpNetworkLiveEgressPoint tcp udp networkLive) isIp dev0) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      initial (UdpNetworkLiveEgressPoint tcp udp networkLive) := by
  refine egressHistorySpec_of_udp_network_ready
    (tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
    tcpRows udpRows (fun run => with_addressed_config_api run allowTcp) (tcp_text_waits_reaches .start)
    (addressed_transport_replays_expire _) expires lower ?_
  intro _ _ _ _ _ _ _ _ cursor _ active returned
  refine egress_turn_of_native_turns ?_
    (fun cursor' udpRan => udp_turn_with_addressed_replay
      (fun cursor'' step => udpReplay cursor'' step) cursor' udpRan) cursor active returned
  intro _ _ _ _ _ _ tcpCursor tcpRan
  refine tcp_turn_of_addressed_transports
    (base := chainRoutesApi (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu) allowTcp))
    (scheduler := pollUdpCallsApi udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu))
    (fun ran => (ran.withAcquireCalls.withSocketSyncCalls allowTcp).withRoutesCalls)
    tcpRows (fun _ live => live.1.1) ?_ ?_ ?_
    tcpOutcome tcpCursor tcpRan
  · intro _ _ _ live _ sameLower _ _ related
    exact ⟨⟨related, live.1.2⟩, sameLower.symm ▸ live.2⟩
  · intro _ tick live _ _
    exact ⟨⟨tcp_due_at_keeps_relatedByRows tick live.1.1, live.1.2⟩, live.2⟩
  · intro _ _ _ live done
    exact ⟨⟨(egress_done_keeps_relatedByRows_point live.1.1 done).2, live.1.2⟩, live.2⟩

/-- Assemble configured egress from the lower and active transport receipts.
TCP's clock, wake, and completion writes leave the UDP readiness invariant intact,
including when a deferred TCP host is skipped by its cached wake. -/
theorem egress_history_of_addressed_config
    {deviceMtu : U32} {initial : Layers} {now : time.Instant}
    {isIp udpEmpty tcpIdle : Bool}
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (clock : ∀ point : Point, UdpLiveEgressPoint tcp udp point →
      point.concrete.ifaceState.stack.ip.host.now.val ≤ Machines.callTime point.concrete.ifaceState.stack.last_now)
    (lower : ∀ (point : Point) (answer : iface.Went) (stack : Stack R MB) (dev : D),
      UdpLiveEgressPoint tcp udp point →
      iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
        point.concrete.dev = ok (answer, stack, dev) →
      ∃ control joined output,
        let next : Point := ⟨{ point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev },
          control, joined⟩
        LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst point answer output next ∧
        RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined)
    (tcpActive : ∀ {dev0 : D}, TcpActiveReplayAtCursor driver now tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu) initial (UdpLiveEgressPoint tcp udp) isIp dev0)
    (udpReplay : ∀ {dev0 : D}, UdpStepOutcomeAtCursor driver now tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu) initial (UdpLiveEgressPoint tcp udp) isIp dev0) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle (openPollAddressedConfigApi tcp udp deviceMtu)
      initial (UdpLiveEgressPoint tcp udp) := by
  have history := egress_history_of_addressed_config_with_network (allowTcp := true)
    (driver := driver) (now := now)
    (deviceMtu := deviceMtu) (initial := initial) (isIp := isIp) (udpEmpty := udpEmpty) (tcpIdle := tcpIdle)
    (networkLive := fun _ _ => True) tcpRows udpRows (fun live _ => ⟨clock _ live.1, trivial⟩) ?_
  · rw [udpNetworkLiveEgressPoint_true] at history
    exact history (fun {dev0} => TcpActiveReplayAtCursor.activeOutcome (tcpActive (dev0 := dev0))) udpReplay
  · intro point answer stack dev live step
    obtain ⟨control, joined, output, call, kept⟩ := lower point answer stack dev live.1 step
    exact ⟨control, joined, output, call, kept, trivial⟩

/-- A public poll can use the addressed API from the native entry through the closing sweep. -/
theorem public_poll_history_of_addressed_config
    {deviceMtu : U32} {initial joined : Layers} {rfc : Layers → Prop}
    {start out : State} {control : Control} {timestamp : time.Instant} {answer : iface.PollResult}
    (rows : RowsLawful TcpRows)
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop)
    (entry : PrefixConfigBridge tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial live)
    (inv : Input → Point → Prop)
    (entered : ∀ {input : Input} {control' : Control} {joined' : Layers},
      EgressEntryInv tcp udp live control input control' joined' →
      inv input ⟨input.state, control', joined'⟩)
    (egress : ∀ input udpEmpty tcpIdle, pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressHistorySpec driver input.now tcp udp input.isIp udpEmpty tcpIdle
        (openPollAddressedConfigApi tcp udp deviceMtu) initial (inv input))
    (pull : ∀ input, pollBeforeEgress driver tcp udp start timestamp = ok input →
      PullEnters tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial input.state.ifaceState.cx
        (inv input) (inv input))
    (related : Related start.ifaceState start.sockets control joined)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined)
    (lastNowLeMax : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clockMicros : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (linkDue : start.ifaceState.stack.link_due.val =
      min start.ifaceState.stack.link.due.val start.ifaceState.stack.link.arp_due.val)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (startLive : live start.ifaceState start.sockets control joined)
    (closingRelated : ∀ (input : Input) (point : Point), inv input point →
      RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (headline : ∀ final, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial final →
      rfc final)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ input rx tx controlOut final,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
      input.received = !rx.isEmpty ∧
      TxDeviceTrace driver input.now input.state.dev tx out.dev ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧ rfc final := by
  refine public_poll_history_of_live_receipts live entry inv entered egress pull related prior lastNowLeMax
    clockMicros linkDue quiet startLive ?_ headline returned
  intro input point _ invariant reach sweep same
  obtain ⟨final, _, recordedSweep, kept, _⟩ := finish_egress_poll_reaches_with_lifted_calls rows
    with_addressed_config_api reach (closingRelated input point invariant) sweep same
  exact ⟨final, recordedSweep, kept⟩

#print axioms set_addressing_routes_due_iff
#print axioms with_addressed_config_api
#print axioms scheduled_upper_send_of_addressed_config
#print axioms scheduled_upper_retry_of_addressed_config_by_rows
#print axioms scheduled_upper_denial_of_addressed_config
#print axioms scheduled_upper_denial_of_addressed_config_by_rows
#print axioms prefixReplay_with_addressed_config
#print axioms prefixOperations_of_addressed_config
#print axioms routes_applied_reaches_in_addressed_config_by_rows
#print axioms set_acquiring4_reaches_in_addressed_config_by_rows
#print axioms sync_sockets_slow_reaches_in_addressed_config_by_rows
#print axioms prepare_bootstrap_reaches_in_addressed_config_by_rows
#print axioms pull_phase_reaches_in_addressed_config_by_rows
#print axioms ordinary_before_egress_reaches_addressed_config_by_rows
#print axioms acquisition_before_egress_reaches_addressed_config_by_rows
#print axioms poll_before_egress_reaches_addressed_config_by_rows
#print axioms poll_prefix_of_addressed_config
#print axioms PrefixLive.of_addressed_config
#print axioms egress_history_of_addressed_config_with_network
#print axioms egress_history_of_addressed_config
#print axioms public_poll_history_of_addressed_config

end StackGlue.Poll
