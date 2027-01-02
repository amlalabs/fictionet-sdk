import StackProofs.Top.Glue.PollPublicInterfaceSettersReceive
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycle
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleMtu
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeOpenThree
import StackProofs.Top.Glue.PollBareIpLoopbackConfiguredQuiet
import StackProofs.Top.Glue.PollBareIpLoopbackFirstPoll
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollNetTraceStepAddTcp
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePollOps
import StackProofs.Top.Glue.PollToldSockets
import StackProofs.Lemmas.SameVec
import StackProofs.Lemmas.VecTcpRows

/-! # The constructors, the two sockets, the listen and the connect

The loopback fixtures write the interface's MTU into TCP before they make the socket set, and tell the sockets of the
address in the first poll. Here `set_ip_addrs` does both and pulls, before the sockets are added. Both ways reach the same
table once it has connected, and the first poll is the same. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

variable {ipArenas : Net.ip.Arenas} {arenas : Net.link.Arenas}

theorem listen_run {ss ssListen : AppVecSockets} {server : sockets.TcpHandle} {at_ : sockets.ListenEndpoint}
    (listen : ownedTcpListen ss server at_ = ok (.Ok (), ssListen)) :
    sockets.tcp_calls.TcpSockets.listen Net.tcp ss.tcp server at_ = ok (.Ok (), ssListen.tcp) ∧
      ssListen = { ss with tcp := ssListen.tcp } := by
  unfold ownedTcpListen sockets.SocketSet.tcp_mut at listen
  rw [Std.bind_ok] at listen
  simp only [Std.uncurry_apply_pair] at listen
  obtain ⟨⟨_, listening⟩, run, listened⟩ := Library.bind_ok_inv listen
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj listened
  exact ⟨run, rfl⟩

theorem connect_run {ss ssConnect : AppVecSockets} {client : sockets.TcpHandle} {i i' : ifaceOn! Net.link Net.ip}
    {remote : addresses.Endpoint} {local_ : sockets.ListenEndpoint}
    (connect : ownedTcpConnect ss client i remote local_ = ok (.Ok (), ssConnect, i')) :
    sockets.tcp_calls.TcpSockets.connect Net.tcp Net.link.mem Net.ip.mem ss.tcp client i remote local_ = ok (.Ok (), ssConnect.tcp, i') ∧
      ssConnect = { ss with tcp := ssConnect.tcp } := by
  unfold ownedTcpConnect sockets.SocketSet.tcp_mut at connect
  rw [Std.bind_ok] at connect
  simp only [Std.uncurry_apply_pair] at connect
  obtain ⟨⟨_, connecting, _⟩, run, connected⟩ := Library.bind_ok_inv connect
  obtain ⟨rfl, rest_⟩ := Library.ok_pair_inj connected
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest_
  exact ⟨run, rfl⟩

theorem home_octets : loopbackIpv4Octets = home := by
  apply Std.Array.ext
  rw [CodecMeaning.u32_to_be_bytes]
  rfl

/-- The calls of `Opening` up to the connect, from a constructed start. The first poll goes as it does on `connected`. -/
structure Began (rows : Usize) (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (id : U32)
    (tcpKey : Std.Array U8 32#usize) (serverPort clientPort : U16) (server client : sockets.TcpHandle)
    (iface1 : Net.Iface) (connected : Net.Sockets) where
  iface0 : Net.Iface
  (ss told added₁ added₂ : Net.Sockets)
  (listening connecting : Net.TcpTable)
  start : PublicNetStart Net (rest iface0 ss)
  started : Started rows sources ports ipv4Ids id tcpKey start
  setIpAddrs : iface.InterfaceOf.set_ip_addrs Net.link.mem Net.ip.mem Net.tcp Net.udp iface0 bareIpLoopbackCidrs ss = ok (true, iface1, told)
  adds : ∃ next, sockets.SocketSet.add_tcp Net.tcp Net.udp ss loopbackTcpBuffers = ok (.Ok server, next)
  addServer : sockets.SocketSet.add_tcp Net.tcp Net.udp told loopbackTcpBuffers = ok (.Ok server, added₁)
  addClient : sockets.SocketSet.add_tcp Net.tcp Net.udp added₁ loopbackTcpBuffers = ok (.Ok client, added₂)
  listen : sockets.tcp_calls.TcpSockets.listen Net.tcp added₂.tcp server ⟨none, serverPort⟩ =
    ok (.Ok (), listening)
  connect : sockets.tcp_calls.TcpSockets.connect Net.tcp Net.link.mem Net.ip.mem listening client iface1 (ended serverPort)
    ⟨some (.V4 home), clientPort⟩ = ok (.Ok (), connecting, iface1)
  table : connecting = connected.tcp
  first : iface.InterfaceOf.poll Net.link.mem Net.ip.mem Net.driver Net.tcp Net.udp iface1 ⟨0#u64⟩ ⟨[], none⟩ connected =
    iface.InterfaceOf.poll Net.link.mem Net.ip.mem Net.driver Net.tcp Net.udp iface1 ⟨0#u64⟩ ⟨[], none⟩ { added₂ with tcp := connecting }

/-- The word of the address leaves the table of a connect that had the MTU: it is marked already. -/
private theorem connected_synced {i : ifaceOn! Net.link .owned} {ss : AppVecSockets}
    (quiet : BareIpLoopbackStackQuiet i.stack) (deviceMtu : i.cx.device_ip_mtu = 1500#u32)
    (hostMtu : ss.tcp.host.device_mtu = 1500#u32) (cold : ss.tcp.host.deferred_mask = 0#u8)
    (due : ss.tcp.due_at = 0#u64) (input : ss.tcp.input = true) (touched : ss.tcp.touched = true)
    (fresh : ss.config_gen = 0#u64) (noError : ss.udp.udp.send_error = none)
    (udpCold : ss.udp.udp.deferred_at = core.num.U64.MAX) (rows : ss.udp.udp.rows = loopbackUdpArenas.rows) :
    ∃ synced, iface.InterfaceOf.sync_sockets_slow Net.link.mem Net.ip.mem vecTcpSocketsMemory (vecUdpSocketsMemory .Off) i ss = ok synced ∧
      synced.tcp = ss.tcp ∧ (NoUdpSocket ss.udp → NoUdpSocket synced.udp) ∧ synced.udp.udp.send_error = none := by
  obtain ⟨_, sync, count, error, -⟩ := bare_ip_loopback_sync_sockets_slow_empty_udp i ss quiet deviceMtu hostMtu cold
    (by rw [fresh]; decide) noError udpCold rows
  exact ⟨_, sync, by rw [← due]; cases table : ss.tcp; simp_all, count, error⟩

/-- Where every row is `closed`, every row has the memory that a new socket asks for. -/
private theorem room_of_closed {closed : LoopbackTcpRow} {rows : alloc.vec.Vec LoopbackTcpRow}
    (receive : closed.recv_buffer.storage = loopbackTcpBuf) (send : closed.send_buffer.storage = loopbackTcpBuf)
    (early : closed.early.rows = loopbackTcpRuns)
    (all : ∀ row ∈ rows.val, row = closed) {i : Usize} {row : LoopbackTcpRow}
    (read : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row)) :
    LoopbackRoom row := by
  obtain rfl := all row (List.mem_of_getElem? (Library.ok_inj ((SameVec.vec_row rows i).symm.trans read)))
  exact .of_storage receive send early

/-- The runs of a fixture, which has the MTU in TCP from the start, give the public ones. -/
private theorem began_of_runs {rows : Usize} {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Std.Array U8 32#usize} {serverPort clientPort : U16} {server client : sockets.TcpHandle}
    {iface0 iface1 : ifaceOn! Net.link .owned} {tcp0 tcp1 : AppVecTcpHost} {udp0 : AppVecUdpState}
    {ss0 ss1 ss2 ssListen ssConnect : AppVecSockets} {cfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas} {entries : alloc.vec.Vec sockets.TcpEntry}
    (waiting : 8 ≤ (_root_.Link.Calls.placesOf Net.ip.messagesRef ipArenas.messages).length)
    (sized : cfg.connections = rows)
    (room : ∀ i row, vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tcp1.rows i = ok (some row) →
      LoopbackRoom row)
    (ifaceNew : iface.InterfaceOf.new Net.link.mem Net.ip.mem bareIpLoopbackDevice arenas ipArenas none sources ports ipv4Ids 1500#usize
      ⟨[], none⟩ loopbackZeroInstant = ok (some iface0, ⟨[], none⟩))
    (setIpAddrs : iface.InterfaceOf.give_ip_addrs Net.link.mem Net.ip.mem iface0 bareIpLoopbackCidrs = ok (true, iface1))
    (tcpNew : fictionet_layer_tcp.Tcp.new vecTcpMemory cfg tcpArenas tcpKey = ok (some tcp0))
    (tcpMtu : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp0 1500#u32 = ok tcp1)
    (udpNew : fictionet_layer_udp.Udp.new (vecUdpMemory .Off) loopbackUdpConfig
      (loopbackUdpHostCfg udpKey) loopbackUdpArenas = ok (some udp0))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory .Off) id (tcp1, entries)
      (udp0, loopbackUdpEntriesTwo) = ok (.Ok ss0))
    (addServer : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss0 loopbackTcpBuffers = ok (.Ok server, ss1))
    (addClient : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss1 loopbackTcpBuffers = ok (.Ok client, ss2))
    (listen : ownedTcpListen ss2 server ⟨none, serverPort⟩ = ok (.Ok (), ssListen))
    (connect : ownedTcpConnect ssListen client iface1 ⟨loopbackIpv4Addr, serverPort⟩
      ⟨some loopbackIpv4Addr, clientPort⟩ = ok (.Ok (), ssConnect, iface1))
    (quiet : BareIpLoopbackStackQuiet iface1.stack ∧ iface1.now = loopbackZeroInstant ∧ iface1.changed = false)
    (synced : ∃ synced, iface.InterfaceOf.sync_sockets_slow Net.link.mem Net.ip.mem vecTcpSocketsMemory (vecUdpSocketsMemory .Off) iface1
      ssConnect = ok synced ∧ synced.tcp = ssConnect.tcp ∧ (NoUdpSocket ssConnect.udp → NoUdpSocket synced.udp) ∧
      synced.udp.udp.send_error = none)
    (cold : ss2.tcp.host.deferred_mask = 0#u8) (noReports : ss2.tcp.host.reports_owed = false)
    (newFine : ss2.tcp.host.micros = 0#u64) (silent : ssConnect.tcp.host.reports_owed = false) (fresh : ssConnect.config_gen = 0#u64)
    (clock : ssConnect.tcp.now = 0#u64) (fine : ssConnect.tcp.host.micros = 0#u64) :
    Nonempty (Began rows sources ports ipv4Ids id tcpKey serverPort clientPort server client iface1 ssConnect) := by
  have same_ : tcp0 = { tcp1 with device_mtu := tcp0.device_mtu } := by
    cases Library.ok_inj tcpMtu; rfl
  have rooms i row (read : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tcp0.rows i = ok (some row)) :=
    room i row ((congrArg (·.rows) same_ : tcp0.rows = tcp1.rows) ▸ read)
  obtain ⟨listenRun, listened⟩ := listen_run listen
  obtain ⟨connectRun, connected⟩ := connect_run connect
  obtain ⟨quiet, zero, unchanged⟩ := quiet
  obtain ⟨synced, sync, keeps, noUdp, udpError⟩ := synced
  have one := StackEffect.add_tcp_keeps_rows Net.storage.tcpEntries rfl addServer
  have two := StackEffect.add_tcp_keeps_rows Net.storage.tcpEntries rfl addClient
  have host₁ : ss1.tcp.host = ss0.tcp.host := congrArg (·.tcp.host) one
  have host₂ : ss2.tcp.host = ss1.tcp.host := congrArg (·.tcp.host) two
  have whole : ssConnect = { ss0 with tcp := ssConnect.tcp } := by rw [connected, listened, two, one]
  have marked : StackConfigGenMarked iface1.stack.config_gen :=
    ⟨quiet.configGenNz, tcp_loopback_has_aux_flag_false_of_clear _ quiet.configGenNoAux⟩
  have fields := socket_set_new_fields sockNew
  replace noUdp : NoUdpSocket synced.udp := noUdp (by rw [whole]; exact ⟨fields.udpCount, fields.udpLeaving⟩)
  have stamp : iface1.clockMicros = 0#u64 := clock_micros_zero zero
  have current := (first_sync_current fresh marked sync).1
  have made := socket_set_new_at_mtu sockNew tcp0.device_mtu
  rw [← same_] at made
  let mtu := iface1.cx.device_ip_mtu
  have added {before after : AppVecSockets} {h : sockets.TcpHandle}
      (run : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) before loopbackTcpBuffers = ok (.Ok h, after))
      (set : Net.Sockets) : sockets.SocketSet.add_tcp Net.tcp Net.udp { set with tcp := toldTable before.tcp mtu }
          loopbackTcpBuffers =
        ok (.Ok h, { set with tcp := toldTable after.tcp mtu }) := by
    refine (StackEffect.add_tcp_congr (ss := before)
      (other := { set with tcp := toldTable before.tcp mtu }) rfl rfl rfl rfl rfl run).trans ?_
    exact congrArg (fun ss : AppVecSockets => ok (core.result.Result.Ok h, { set with tcp := toldTable ss.tcp mtu }))
      (StackEffect.add_tcp_keeps_rows Net.storage.tcpEntries rfl run).symm
  refine ⟨{
    iface0, ss := { ss0 with tcp := tableAtMtu ss0.tcp tcp0.device_mtu }
    told := { synced with tcp := toldTable ss0.tcp mtu, udp_quiet := true }
    added₁ := { synced with tcp := toldTable ss1.tcp mtu, udp_quiet := true }
    added₂ := { synced with tcp := toldTable ss2.tcp mtu, udp_quiet := true }
    listening := toldTable ssListen.tcp mtu
    connecting := ssConnect.tcp
    start := {
      address := none, linkSources := sources, ports, ipv4Ids, device := ⟨[], none⟩, now := loopbackZeroInstant
      linkArenas := arenas, ipArenas, packetBytes := 1500#usize, waiting, fresh := iface0, receiveLimit := iface0.stack.link.receive_limit, id, tcpCfg := cfg, tcpArenas, tcpKey
      cookieKey := none, tcpFresh := tcp0, tcpHost := tcp0, tcpEntries := entries
      udpCfg := loopbackUdpConfig, udpHost := loopbackUdpHostCfg udpKey, udpArenas := loopbackUdpArenas
      udp := udp0, udpEntries := loopbackUdpEntriesTwo
      ifaceNew, limited := interface_set_receive_limit_kept _, tcpNew
      installed := rfl, udpNew, socketsNew := made }
    started := ⟨rfl, rfl, rfl, rfl, rfl, rfl, sized, rooms⟩
    setIpAddrs := set_ip_addrs_first setIpAddrs (whole ▸ fresh :) marked ⟨_, _, ?_,
      bare_ip_loopback_pull_phase_quiet iface1 { synced with tcp := toldTable ss0.tcp mtu } quiet
        (by rw [← noReports, host₂, host₁]) udpError noUdp⟩
    adds := ⟨_, StackEffect.add_tcp_congr (ss := ss0) rfl rfl rfl rfl rfl addServer⟩
    addServer := added addServer { synced with udp_quiet := true }
    addClient := added addClient { synced with udp_quiet := true }
    listen := tcp_listen_told listenRun _
    connect := ?_
    table := rfl
    first := ?_ }⟩
  · rw [quiet.lastNow, stamp]
    refine (congrArg (iface.InterfaceOf.sync_sockets_slow Net.link.mem Net.ip.mem Net.tcp Net.udp iface1) (clockedSockets_self _ fields.tcpNow
      (by rw [← newFine, host₂, host₁]))).trans ?_
    rw [whole] at sync
    exact sync_other_table sync (ts := tableAtMtu ss0.tcp tcp0.device_mtu) (by rw [← cold, host₂, host₁])
  · have run := tcp_connect_at_mtu connectRun mtu
    unfold loopbackIpv4Addr at run
    rw [home_octets] at run
    rw [tcp_listen_marks listenRun]
    exact run
  · refine (poll_after_sync (told := synced) zero unchanged fresh marked ?_).trans ?_
    · rw [quiet.lastNow, clockedSockets_self _ clock (fine.trans stamp.symm)]
      exact sync
    · have pulls (udp_quiet : Bool) := bare_ip_loopback_pull_phase_quiet iface1
        (clockedSockets { synced with udp_quiet } iface1.stack.last_now iface1.clockMicros) quiet
        (by change synced.tcp.host.reports_owed = false; rw [keeps]; exact silent) udpError noUdp
      have polls (udp_quiet : Bool) := bare_ip_loopback_told_poll iface1 { synced with udp_quiet } _ zero unchanged
        quiet.medium current
      rw [← keeps]
      refine (polls synced.udp_quiet).trans (.trans ?_ (polls true).symm)
      exact (congrArg (· >>= _) (pulls synced.udp_quiet)).trans (congrArg (· >>= _) (pulls true)).symm

/-- Two rows. -/
theorem began_two {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {id : U32}
    {tcpKey udpKey : Std.Array U8 32#usize} {f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} (o : BareIpLoopbackTcpOpenedState f serverPort clientPort) :
    Nonempty (Began 2#usize sources ports ipv4Ids id tcpKey serverPort clientPort f.server f.client f.iface1 o.ssConnect) := by
  obtain ⟨row, tcpNew⟩ := f.tcpNew
  have quiet := bare_ip_loopback_configured_interface_quiet _ _ _ _ _ _ f.ifaceNew f.ifaceSetIpAddrs f.deviceMtu f.mediumIp
    f.sources4 f.stackSizes f.v4Head f.v4Len loopback_zero_instant_ms
  exact began_of_runs f.waiting rfl (fun _ _ => room_of_closed f.closedRecvBuf f.closedSendBuf f.closedEarly (by
    rw [f.tcpRowsEq]; exact fun _ here => (List.mem_pair.mp here).elim _root_.id _root_.id)) f.ifaceNew f.ifaceSetIpAddrs tcpNew f.tcpMtu f.udpNew f.sockNew f.addServer f.addClient
    o.listenCall o.connectCall quiet
    (connected_synced quiet.1 f.deviceMtu o.hostDeviceMtu o.hostDeferredMask o.tcpDueAt o.tcpInput o.tcpTouched
      o.configGenEq (by rw [o.udpEq]; exact f.udpSendErr) (by rw [o.udpEq]; exact f.udpDeferredAt)
      (by rw [o.udpEq]; exact f.udpRowsEq))
    (by rw [f.tcpHostEq]; exact f.tcpDeferredMask) (by rw [f.tcpHostEq]; exact f.tcpReportsOwed) f.host_start.2
    o.hostReportsOwed o.configGenEq o.tcpNow o.hostMicros

/-- Three rows. -/
theorem began_three {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {id : U32}
    {tcpKey udpKey : Std.Array U8 32#usize} {f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} (o : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort) :
    Nonempty (Began 3#usize sources ports ipv4Ids id tcpKey serverPort clientPort f.server f.client f.iface1 o.ssConnect) := by
  obtain ⟨row, tcpNew⟩ := f.tcpNew
  have quiet := bare_ip_loopback_configured_interface_quiet _ _ _ _ _ _ f.ifaceNew f.ifaceSetIpAddrs f.deviceMtu f.mediumIp
    f.sources4 f.stackSizes f.v4Head f.v4Len loopback_zero_instant_ms
  exact began_of_runs f.waiting rfl (fun _ _ => room_of_closed f.closedRecvBuf f.closedSendBuf f.closedEarly (by
    rw [f.tcpRowsEq]; exact fun _ here => (List.mem_cons.mp here).elim _root_.id fun here => (List.mem_pair.mp here).elim _root_.id _root_.id)) f.ifaceNew f.ifaceSetIpAddrs tcpNew f.tcpMtu f.udpNew f.sockNew f.addServer f.addClient
    o.listenCall o.connectCall quiet
    (connected_synced quiet.1 f.deviceMtu o.hostDeviceMtu o.hostDeferredMask o.tcpDueAt o.tcpInput o.tcpTouched
      o.configGenEq (by rw [o.udpEq]; exact f.udpSendErr) (by rw [o.udpEq]; exact f.udpDeferredAt)
      (by rw [o.udpEq]; exact f.udpRowsEq))
    (by rw [f.tcpHostEq]; exact f.tcpDeferredMask) (by rw [f.tcpHostEq]; exact f.tcpReportsOwed) f.host_start.2
    o.hostReportsOwed o.configGenEq o.tcpNow o.hostMicros

#print axioms began_two
#print axioms began_three

end StackGlue.Poll.TcpLoopback
