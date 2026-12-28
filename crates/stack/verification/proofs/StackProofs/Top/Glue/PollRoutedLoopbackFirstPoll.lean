import StackProofs.Top.Glue.PollRoutedLoopbackRepoll
import StackProofs.Top.Glue.PollBareIpLoopbackFirstPoll
import StackProofs.Lemmas.StandardMessages

/-! # Routed bare-IP loopback: builder, configure and first poll

The bare-IP loopback interface configured with two static IPv4 rows and the
default gateway `203.0.113.254` (`PollPublicRoutedNonemptyExampleSetup`),
with the standard owned socket set. The first actual `InterfaceOf.poll` at the
reached clock runs the slow socket synchronization, the empty receive, the
pull phase and the frame cycle. With routes installed, the lower drain runs
`Ip.prepare`, whose route branch calls `Host.set_now`: the poll moves the IP
clock to `callNow last_now`, leaves the rest of the interface, sends no frame
and answers `PollResult.None`. The returned socket set is settled
(`RoutedSettledSockets`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)

/-- Everything the routed loopback's builder, configure and first poll
return: the actual constructor, the standard owned socket set, the configure
commit and its readback, and the first poll's exact answer, interface and
synchronized sockets. -/
def RoutedFirstPoll (r0 r1 : routes.Route4) (sources : fictionet_layer_link.Sources)
    (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant) (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (initialTcpMtu : U32) (fresh configured : iface.InterfaceOf R0 MB0) (ss out : AppVecSockets) : Prop :=
  iface.InterfaceOf.new R0 MB0 bareIpLoopbackDevice none sources ports ipv4Ids ⟨[], none⟩ stamp =
    ok (some fresh, ⟨[], none⟩) ∧
  iface.InterfaceOf.configure fresh (routedLoopbackAddressing r0 r1) = ok (true, configured) ∧
  StandardOwnedSocketStart id tcpKey udpKey initialTcpMtu ss ∧
  configured.cx.addressing = routedLoopbackAddressing r0 r1 ∧ configured.cx.device_ip_mtu = 1500#u32 ∧
  configured.now = stamp ∧ configured.changed = false ∧ configured.stack.link.medium = .Ip ∧
  configured.stack.ip.host.v4_len = 1#usize ∧ configured.stack.ip.host.v4.val[0]? = some bareIpLoopbackCidr ∧
  configured.stack.ip.host.routes4_len = 2#usize ∧ configured.stack.ip.host.routes4.val.take 2 = [r0, r1] ∧
  configured.stack.ip.host.config.gateway4 = routedDefault4 ∧
  configured.stack.ip.host.redirect4_set = false ∧
  configured.stack.ip.host.last4 = (0#u32, none) ∧ configured.stack.ip.host.last4_until = core.num.U64.MAX ∧
  configured.stack.sources = (bareIpLoopbackCidr.address, 0#u128) ∧
  configured.stack.sizes = (1480#usize, 1460#usize) ∧
  StackConfigGenMarked configured.stack.config_gen ∧
  iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
      configured stamp ⟨[], none⟩ ss =
    ok (.None, routedPolled configured, ⟨[], none⟩, out) ∧
  facade.aux_gen_set configured.stack.config_gen false = ok out.config_gen ∧
  out.tcp.host.device_mtu = 1500#u32 ∧ out.tcp.count = 0#usize ∧ out.udp.count = 0#usize ∧
  out.udp.udp.source4 = bareIpLoopbackCidr.address ∧ out.udp.udp.size4_max = 1480#usize

/-- The routed loopback's builder, configure and first poll, with the
configured stack's readbacks and the first poll's settled socket set. -/
theorem routed_first_poll_ready (r0 r1 : routes.Route4)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32) :
    ∃ (fresh configured : iface.InterfaceOf R0 MB0) (ss out : AppVecSockets),
      RoutedFirstPoll r0 r1 sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu fresh configured ss out ∧
      RoutedLoopbackReady r0 r1 configured.stack ∧ RoutedRestackReady configured.stack ∧
      RoutedSettledSockets out ∧ out.tcp.host.micros = configured.clockMicros := by
  obtain ⟨fresh, configured, make, configure, addressing, mtu, now, unchanged, ready, restack⟩ :=
    routed_loopback_interface_configure_restack r0 r1 sources ports ipv4Ids stamp
  obtain ⟨ss, start⟩ := standard_owned_socket_constructor_at_mtu id tcpKey udpKey initialTcpMtu
  have start' := start
  obtain ⟨_, _, _, _, _, _, _, _, newSet, tcpCount, udpCount, _, _, _, _, udpRowsEq, _, _, idle⟩ := start'
  have fields := socket_set_new_fields newSet
  obtain ⟨x, rowsNow, addr, empty⟩ : ∃ x : RoutedUdpRow,
      ss.udp.udp.rows.slice.val = [x, x] ∧ x.address = none ∧ x.tx.len = 0#usize := by
    rw [udpRowsEq]
    exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨rows, gen, syncRun, genCall, syncedRows⟩ :=
    routed_sync_rows configured (clockedSockets ss configured.stack.last_now configured.clockMicros) x ready.sources ready.sizes idle.tcpDeferred
      (by rw [clockedSockets_config_gen, idle.generation]; decide) idle.udpDeferred rowsNow addr empty
  let synced : AppVecSockets := { clockedSockets ss configured.stack.last_now configured.clockMicros with
    tcp := { (clockedSockets ss configured.stack.last_now configured.clockMicros).tcp with
      host := { (clockedSockets ss configured.stack.last_now configured.clockMicros).tcp.host with
        device_mtu := configured.cx.device_ip_mtu }
      due_at := 0#u64
      input := true
      touched := true },
    udp := { ss.udp with
      udp := { ss.udp.udp with
        source4 := bareIpLoopbackCidr.address
        source6 := 0#u128
        addresses := configured.stack.addresses
        size4_max := 1480#usize
        size6_max := 1460#usize
        rows } },
    config_gen := gen }
  have pollRun := bare_ip_loopback_first_poll configured ss synced stamp now unchanged ready.medium
    idle.generation ready.generation syncRun
  have pulled := bare_ip_loopback_pull_after_receive configured synced _ _ syncedRows empty empty
    idle.udpError idle.tcpReports idle.tcpDeferred ready.noNotices ready.linkLater ready.sixCurrent
  have pulled2 := bare_ip_loopback_pull_after_receive configured { synced with udp_quiet := true } _ _ syncedRows empty empty
    idle.udpError idle.tcpReports idle.tcpDeferred ready.noNotices ready.linkLater ready.sixCurrent
  have syncedIdle : OwnedTcpIdle synced.tcp.host :=
    ⟨idle.tcpIdle.row, idle.tcpIdle.count, idle.tcpIdle.owed, idle.tcpIdle.deferred, idle.tcpIdle.prepared⟩
  have finish := routed_finish configured r0 r1 { synced with udp_quiet := true } stamp ready syncedIdle
    rfl rfl idle.tcpFacade.1 idle.tcpFacade.2 fields.tcpCalled fields.tcpReported idle.tcpReports
  have quiet : ({ synced with udp_quiet := true } : AppVecSockets).arrived_changed = false := fields.arrivedChanged
  let out : AppVecSockets := { synced with
    udp_quiet := true
    tcp := { synced.tcp with
      now := configured.stack.last_now
      input := false
      touched := false
      called := false
      reported := false }
    arrived_changed := false }
  refine ⟨fresh, configured, ss, out, ⟨make, configure, start, addressing, mtu, now, unchanged, ready.medium,
    ready.v4Len, ready.v4Head, ready.routes4Len, ready.routes4, by rw [ready.config], ready.noRedirect,
    ready.last4, ready.last4Until, ready.sources, ready.sizes, ready.generation, ?_, genCall, mtu,
    tcpCount, udpCount, rfl, rfl⟩, ready, restack, ?_, rfl⟩
  · rw [pollRun]
    simp only [pulled, pulled2, Std.bind_ok, Std.uncurry_apply_pair]
    rw [finish, quiet]; rfl
  · have hostMtu : out.tcp.host.device_mtu = 1500#u32 := mtu
    exact {
      tcpDeferred := idle.tcpDeferred
      clear := routed_aux_gen_clear _ _ genCall
      udpError := idle.udpError
      udpDeferred := idle.udpDeferred
      rows := ⟨routedCheckedRow x, syncedRows, rfl, empty, rfl⟩
      reports := idle.tcpReports
      idle := syncedIdle
      pending := idle.tcpFacade.1
      room := idle.tcpFacade.2
      called := rfl
      reported := rfl
      mtu := hostMtu
      arrival := rfl }

#print axioms routed_first_poll_ready

end StackGlue.Poll
