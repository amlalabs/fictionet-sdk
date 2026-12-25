import StackProofs.Top.Glue.PollPublicTcpLifecycleClosedCore
import StackProofs.Top.Glue.PollPublicTcpLifecycleServer

/-! # Closed standard-arena README-server TCP lifecycle headlines

Packages the explicit 10-step successful execution receipts of the README
server TCP lifecycle (`add_tcp` -> `listen` -> `poll` -> nonempty `recv_slice`
-> nonempty `send_inplace` -> `poll` -> `close` -> `remove_tcp` -> `add_tcp`
reuse -> final `poll`) in `ReadmeServerLifecycleTrace`, and proves the full
four-layer `AdmittedClosedEmptySixFitOutcome` at standard arenas
`(7172#usize, 6000#usize)` across both borrowed `&mut [T]` and owned `Vec<T>`
storage and all three driver contracts (`native_tx`, `LoopbackStorageSpec`,
`FixedLoopbackStorageSpec`), with zero protocol or storage-law premises. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

section ClosedReadmeServerAndMatrix

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- Explicit successful execution receipts for the 10-step README-server TCP
lifecycle (`add_tcp` -> `listen` -> `poll` -> nonempty `recv_slice` -> nonempty
`send_inplace` -> `poll` -> `close` -> `remove_tcp` -> `add_tcp` reuse ->
final `poll`). -/
structure ReadmeServerLifecycleTrace
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (start out : State) where
  st1 : State
  st2 : State
  st3 : State
  st4 : State
  st5 : State
  st6 : State
  st7 : State
  st8 : State
  st9 : State
  h₁ : sockets.TcpHandle
  h₂ : sockets.TcpHandle
  ep : sockets.ListenEndpoint
  t1 : time.Instant
  t2 : time.Instant
  t3 : time.Instant
  ans1 : iface.PollResult
  ans2 : iface.PollResult
  ans3 : iface.PollResult
  rxBuf : Slice U8
  rxBuf' : Slice U8
  rxCount : Usize
  txFirst : Slice U8
  txPayload : Slice U8
  txBack : core.result.Result (Slice U8) sockets.tcp.SendError → TcpSocks
  tsListen : TcpSocks
  tsRecv : TcpSocks
  tsSend : TcpSocks
  tsClose : TcpSocks
  -- Step 1: `add_tcp`
  hAdd1 : sockets.SocketSet.add_tcp tcp udp start.sockets = ok (.Ok h₁, st1.sockets)
  hSt1 : st1.ifaceState = start.ifaceState ∧ st1.dev = start.dev
  -- Step 2: `listen`
  hListen : sockets.tcp_calls.TcpSockets.listen tcp st1.sockets.tcp h₁ ep = ok (.Ok (), tsListen)
  hSt2 : st2 = { st1 with sockets := { st1.sockets with tcp := tsListen } }
  -- Step 3: first `poll`
  hPoll1 : iface.InterfaceOf.poll driver tcp udp st2.ifaceState t1 st2.dev st2.sockets =
    ok (ans1, st3.toTuple)
  -- Step 4: nonempty `recv_slice`
  hRxPos : 0 < rxCount.val
  hRxClk : ∀ at_ row,
    layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      st3.sockets.tcp.host.rows at_ = ok (some row) →
    (tcpCallClock st3.sockets.tcp).val ≤ row.now.val
  hRecv : sockets.tcp_data.TcpSockets.recv_slice tcp st3.sockets.tcp h₁ rxBuf =
    ok (.Ok rxCount, tsRecv, rxBuf')
  hSt4 : st4 = { st3 with sockets := { st3.sockets with tcp := tsRecv } }
  -- Step 5: nonempty `send_room` + `send_written`
  hTxPos : 0 < txPayload.val.length
  hTxFits : txPayload.val.length ≤ txFirst.val.length
  hSendRoom : sockets.tcp_data.TcpSockets.send_room tcp st4.sockets.tcp h₁ =
    ok (.Ok txFirst, txBack)
  hSendWritten : sockets.tcp_data.TcpSockets.send_written tcp
    (txBack (.Ok (TcpProtoSpec.HostCalls.writtenOver txFirst txPayload.val)))
    h₁ (Slice.len txPayload) = ok (.Ok (), tsSend)
  hSt5 : st5 = { st4 with sockets := { st4.sockets with tcp := tsSend } }
  -- Step 6: second `poll`
  hPoll2 : iface.InterfaceOf.poll driver tcp udp st5.ifaceState t2 st5.dev st5.sockets =
    ok (ans2, st6.toTuple)
  -- Step 7: `close`
  hClose : sockets.tcp_calls.TcpSockets.close tcp st6.sockets.tcp h₁ = ok (.Ok (), tsClose)
  hSt7 : st7 = { st6 with sockets := { st6.sockets with tcp := tsClose } }
  -- Step 8: `remove_tcp`
  hRemove : sockets.SocketSet.remove_tcp tcp udp st7.sockets h₁ = ok (.Ok (), st8.sockets)
  hSt8 : st8.ifaceState = st7.ifaceState ∧ st8.dev = st7.dev
  -- Step 9: `add_tcp` reuse
  hAdd2 : sockets.SocketSet.add_tcp tcp udp st8.sockets = ok (.Ok h₂, st9.sockets)
  hSt9 : st9.ifaceState = st8.ifaceState ∧ st9.dev = st8.dev
  -- Step 10: final `poll`
  hPoll3 : iface.InterfaceOf.poll driver tcp udp st9.ifaceState t3 st9.dev st9.sockets =
    ok (ans3, out.toTuple)

/-- Assemble steps 1–9 of a `ReadmeServerLifecycleTrace` into a
`PublicTcpSixFitSequence`. -/
theorem ReadmeServerLifecycleTrace.toPrefixSequence
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State} {deviceMtu : U32}
    (tr : ReadmeServerLifecycleTrace driver tcp udp start out) :
    PublicTcpSixFitSequence driver tcp udp deviceMtu start tr.st9 :=
  .cons (.add_tcp (.Ok tr.h₁) tr.hAdd1 tr.hSt1.1 tr.hSt1.2) <|
  .cons (.listen tr.h₁ tr.ep (.Ok ()) tr.tsListen tr.hListen
    (by rw [tr.hSt2]) (by rw [tr.hSt2]) (by rw [tr.hSt2])) <|
  .cons (.poll tr.t1 tr.ans1 tr.hPoll1) <|
  .cons (.recv_slice tr.h₁ tr.rxBuf tr.rxBuf' (.Ok tr.rxCount) tr.tsRecv
    (fun at_ row hR _ _ _ => tr.hRxClk at_ row hR) tr.hRecv
    (by rw [tr.hSt4]) (by rw [tr.hSt4]) (by rw [tr.hSt4])) <|
  .cons (.send_inplace tr.h₁ tr.txFirst tr.txPayload tr.txBack (.Ok ()) tr.tsSend
    tr.hTxPos tr.hTxFits tr.hSendRoom tr.hSendWritten rfl
    (by rw [tr.hSt5]) (by rw [tr.hSt5]) (by rw [tr.hSt5])) <|
  .cons (.poll tr.t2 tr.ans2 tr.hPoll2) <|
  .cons (.close tr.h₁ (.Ok ()) tr.tsClose tr.hClose
    (by rw [tr.hSt7]) (by rw [tr.hSt7]) (by rw [tr.hSt7])) <|
  .cons (.remove_tcp tr.h₁ (.Ok ()) tr.hRemove tr.hSt8.1 tr.hSt8.2) <|
  .cons (.add_tcp (.Ok tr.h₂) tr.hAdd2 tr.hSt9.1 tr.hSt9.2) <|
  .nil tr.st9

end ClosedReadmeServerAndMatrix

/-! ### Closed standard-arena (`7172#usize, 6000#usize`) README-server headlines -/

section ClosedReadmeServerStandardArenas

variable {D : Type} {driver : device.Device D}

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

/-- Closed borrowed `&mut [T]` README-server TCP lifecycle headline at standard
arenas `(7172#usize, 6000#usize)` for any native-TX driver (`device_ip_mtu ≤ 1500`),
with zero IP arrival, UDP sync, `SixFitBounds`, empty-route, clock, or
storage-law premises. -/
theorem closed_readme_server_tcp_lifecycle_borrowed_standard_arenas
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R0 MB0 D}
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (tr : ReadmeServerLifecycleTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ out) :
    s.cx.device_ip_mtu.val ≤ 1500 ∧ 0 < tr.rxCount.val ∧ 0 < tr.txPayload.val.length ∧
      AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
        (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
        (PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          tr.st9 out tr.t3 tr.ans3 ∧
          GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            tr.st9 out tr.t3) :=
  ⟨standard_arena_interface_new_mtu_le ifaceNew, tr.hRxPos, tr.hTxPos,
    closed_full_range_tcp_lifecycle_borrowed_native_tx boot ifaceNew startTcp installed onDevice
      startUdp sockNew tr.toPrefixSequence tr.hPoll3⟩

/-- Closed borrowed `&mut [T]` README-server TCP lifecycle headline for
`LoopbackStorageSpec`. -/
theorem closed_readme_server_tcp_lifecycle_borrowed_loopback
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R0 MB0 D}
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (tr : ReadmeServerLifecycleTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ out) :
    s.cx.device_ip_mtu.val ≤ 1500 ∧ 0 < tr.rxCount.val ∧ 0 < tr.txPayload.val.length ∧
      AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
        (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
        (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          tr.st9 out tr.t3 tr.ans3 ∧
          PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            tr.st9 out tr.t3) :=
  ⟨standard_arena_interface_new_mtu_le ifaceNew, tr.hRxPos, tr.hTxPos,
    closed_full_range_tcp_lifecycle_borrowed_loopback boot loopback ifaceNew startTcp installed
      onDevice startUdp sockNew tr.toPrefixSequence tr.hPoll3⟩

/-- Closed borrowed `&mut [T]` README-server TCP lifecycle headline for
`FixedLoopbackStorageSpec`. -/
theorem closed_readme_server_tcp_lifecycle_borrowed_fixed_loopback
    (boot : fictionet_layer_udp.Bootstrap) {slotMtu : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R0 MB0 D}
    (fixedLoopback : FixedLoopbackStorageSpec driver slotMtu)
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (tr : ReadmeServerLifecycleTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ out) :
    s.cx.device_ip_mtu.val ≤ 1500 ∧ 0 < tr.rxCount.val ∧ 0 < tr.txPayload.val.length ∧
      AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
        (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
        (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          tr.st9 out tr.t3 tr.ans3 ∧
          PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            tr.st9 out tr.t3) :=
  ⟨standard_arena_interface_new_mtu_le ifaceNew, tr.hRxPos, tr.hTxPos,
    closed_full_range_tcp_lifecycle_borrowed_fixed_loopback boot fixedLoopback ifaceNew startTcp
      installed onDevice startUdp sockNew tr.toPrefixSequence tr.hPoll3⟩

/-- Closed owned `Vec<T>` README-server TCP lifecycle headline at standard
arenas `(7172#usize, 6000#usize)` for any native-TX driver (`device_ip_mtu ≤ 1500`),
with zero IP arrival, UDP sync, `SixFitBounds`, empty-route, clock, or
storage-law premises. -/
theorem closed_readme_server_tcp_lifecycle_vec_standard_arenas
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R0 MB0 D}
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (tr : ReadmeServerLifecycleTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ out) :
    s.cx.device_ip_mtu.val ≤ 1500 ∧ 0 < tr.rxCount.val ∧ 0 < tr.txPayload.val.length ∧
      AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
        (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
        (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          tr.st9 out tr.t3 tr.ans3 ∧
          GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            tr.st9 out tr.t3) :=
  ⟨standard_arena_interface_new_mtu_le ifaceNew, tr.hRxPos, tr.hTxPos,
    closed_full_range_tcp_lifecycle_vec_native_tx boot ifaceNew startTcp installed onDevice
      startUdp sockNew tr.toPrefixSequence tr.hPoll3⟩

/-- Closed owned `Vec<T>` README-server TCP lifecycle headline for
`LoopbackStorageSpec`. -/
theorem closed_readme_server_tcp_lifecycle_vec_loopback
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R0 MB0 D}
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (tr : ReadmeServerLifecycleTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ out) :
    s.cx.device_ip_mtu.val ≤ 1500 ∧ 0 < tr.rxCount.val ∧ 0 < tr.txPayload.val.length ∧
      AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
        (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
        (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          tr.st9 out tr.t3 tr.ans3 ∧
          PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            tr.st9 out tr.t3) :=
  ⟨standard_arena_interface_new_mtu_le ifaceNew, tr.hRxPos, tr.hTxPos,
    closed_full_range_tcp_lifecycle_vec_loopback boot loopback ifaceNew startTcp installed
      onDevice startUdp sockNew tr.toPrefixSequence tr.hPoll3⟩

/-- Closed owned `Vec<T>` README-server TCP lifecycle headline for
`FixedLoopbackStorageSpec`. -/
theorem closed_readme_server_tcp_lifecycle_vec_fixed_loopback
    (boot : fictionet_layer_udp.Bootstrap) {slotMtu : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R0 MB0 D}
    (fixedLoopback : FixedLoopbackStorageSpec driver slotMtu)
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (tr : ReadmeServerLifecycleTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ out) :
    s.cx.device_ip_mtu.val ≤ 1500 ∧ 0 < tr.rxCount.val ∧ 0 < tr.txPayload.val.length ∧
      AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
        (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
        (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          tr.st9 out tr.t3 tr.ans3 ∧
          PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            tr.st9 out tr.t3) :=
  ⟨standard_arena_interface_new_mtu_le ifaceNew, tr.hRxPos, tr.hTxPos,
    closed_full_range_tcp_lifecycle_vec_fixed_loopback boot fixedLoopback ifaceNew startTcp
      installed onDevice startUdp sockNew tr.toPrefixSequence tr.hPoll3⟩

end ClosedReadmeServerStandardArenas

#print axioms closed_readme_server_tcp_lifecycle_borrowed_standard_arenas
#print axioms closed_readme_server_tcp_lifecycle_borrowed_loopback
#print axioms closed_readme_server_tcp_lifecycle_borrowed_fixed_loopback
#print axioms closed_readme_server_tcp_lifecycle_vec_standard_arenas
#print axioms closed_readme_server_tcp_lifecycle_vec_loopback
#print axioms closed_readme_server_tcp_lifecycle_vec_fixed_loopback

end StackGlue.Poll
