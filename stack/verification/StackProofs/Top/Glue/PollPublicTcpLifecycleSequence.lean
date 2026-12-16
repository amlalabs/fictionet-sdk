import StackProofs.Top.Glue.PollPublicTcpLifecycleOpenOps
import StackProofs.Top.Glue.PollPublicTcpLifecycleIoOps
import StackProofs.Top.Glue.PollPublicTcpLifecycleSliceOps
import StackProofs.Top.Glue.PollNativeEmptyRoutesInductive

/-! # Interleaved public TCP socket lifecycle and poll sequences

Extends `EmptyRoutePublicSequence` with every public TCP socket lifecycle
operation on `SocketSet` and `TcpSockets`:
- `SocketSet.add_tcp`, `SocketSet.remove_tcp`, `SocketSet.release_tcp`
- `TcpSockets.listen`, `TcpSockets.connect`, `TcpSockets.set_options`
- `TcpSockets.send_room` + `TcpSockets.send_written`, `TcpSockets.consume`
- `TcpSockets.send_slice`, `TcpSockets.recv_slice`
- `TcpSockets.close`, `TcpSockets.abort`

Proves that arbitrary interleaved sequences starting from `InterfaceOf.new`
and `SocketSet.new` preserve `AdmittedNativeEmptyRoutesStagedLive`,
`EmptyContextRoutes`, `RelatedByRows`, and `PollReach`, and recover the full
four-layer `AdmittedNativeEmptyRoutesOutcome` on every subsequent
`InterfaceOf.poll`, across all three supported media and both standard
storage backends (`&mut [T]` slices and owned `Vec<T>`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section PublicTcpLifecycleSequences

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "SeqBundle" devMtu:max init:max =>
  AdmittedClockJoinedBundle R MB tcp udp
    (tcpHostApiWithSettleOn TcpMem devMtu)
    (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ init
local notation "initialSix" => RfcFormIpReading.ipSixOf 0#u128 []

/-- One public step in an interleaved sequence of empty-route configuration,
public TCP socket lifecycle calls, and public `InterfaceOf.poll` calls. -/
inductive PublicTcpLifecycleStep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) :
    State → State → Prop where
  | configure {before after : State} (addressing : iface.Addressing) (applied : Bool)
      (empty : applied = true → EmptyRouting addressing.routing)
      (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (applied, after.ifaceState))
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
      PublicTcpLifecycleStep driver tcp udp deviceMtu before after
  | poll {before after : State} (timestamp : time.Instant) (answer : iface.PollResult)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple)) :
      PublicTcpLifecycleStep driver tcp udp deviceMtu before after
  | add_tcp {before after : State}
      (res : core.result.Result sockets.TcpHandle sockets.Full)
      (ran : sockets.SocketSet.add_tcp tcp udp before.sockets = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicTcpLifecycleStep driver tcp udp deviceMtu before after
  | listen {before after : State} (h : sockets.TcpHandle) (ep : sockets.ListenEndpoint)
      (res : core.result.Result Unit sockets.tcp.ListenError) (ts' : TcpSocks)
      (ran : sockets.tcp_calls.TcpSockets.listen tcp before.sockets.tcp h ep = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicTcpLifecycleStep driver tcp udp deviceMtu before after
  | connect {before after : State} (h : sockets.TcpHandle) (remote : sockets.Endpoint)
      (ep : sockets.ListenEndpoint) (res : core.result.Result Unit sockets.tcp.ConnectError)
      (ts' : TcpSocks) (cx' : iface.context.Context)
      (v6Adm : ∀ a, remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device deviceMtu)
      (ran : sockets.tcp_calls.TcpSockets.connect tcp before.sockets.tcp h before.ifaceState.cx remote ep =
        ok (res, ts', cx'))
      (ifaceEq : after.ifaceState = { before.ifaceState with cx := cx' })
      (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicTcpLifecycleStep driver tcp udp deviceMtu before after
  | set_options {before after : State} (h : sockets.TcpHandle) (opts : sockets.tcp.TcpOptions)
      (res : core.result.Result Unit sockets.tcp.OptionsError) (ts' : TcpSocks)
      (ran : sockets.tcp.TcpSockets.set_options tcp before.sockets.tcp h opts = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicTcpLifecycleStep driver tcp udp deviceMtu before after
  | send_inplace {before after : State} (h : sockets.TcpHandle) (first payload : Slice U8)
      (back : core.result.Result (Slice U8) sockets.tcp.SendError → TcpSocks)
      (res : core.result.Result Unit sockets.tcp.SendError) (ts' : TcpSocks)
      (hNonempty : 0 < payload.val.length) (hFits : payload.val.length ≤ first.val.length)
      (hRoom : sockets.tcp_data.TcpSockets.send_room tcp before.sockets.tcp h = ok (.Ok first, back))
      (hWritten : sockets.tcp_data.TcpSockets.send_written tcp
        (back (.Ok (TcpProtoSpec.HostCalls.writtenOver first payload.val)))
        h (Slice.len payload) = ok (res, ts'))
      (hSent : res = .Ok ())
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicTcpLifecycleStep driver tcp udp deviceMtu before after
  | consume {before after : State} (h : sockets.TcpHandle) (n : Usize)
      (res : core.result.Result Unit sockets.tcp.RecvError) (ts' : TcpSocks)
      (ran : sockets.tcp_data.TcpSockets.consume tcp before.sockets.tcp h n = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicTcpLifecycleStep driver tcp udp deviceMtu before after
  | send_slice {before after : State} (h : sockets.TcpHandle) (data : Slice U8)
      (res : core.result.Result Usize sockets.tcp.SendError) (ts' : TcpSocks)
      (hRowPos : ∀ at_ row,
        layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
          before.sockets.tcp.host.rows at_ = ok (some row) →
        ∀ n, res = .Ok n → 0 < n.val →
          row.orphaned = false ∧ before.sockets.tcp.host.clock.val ≤ row.now.val)
      (ran : sockets.tcp_data.TcpSockets.send_slice tcp before.sockets.tcp h data = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicTcpLifecycleStep driver tcp udp deviceMtu before after
  | recv_slice {before after : State} (h : sockets.TcpHandle) (out out' : Slice U8)
      (res : core.result.Result Usize sockets.tcp.RecvError) (ts' : TcpSocks)
      (hRowPos : ∀ at_ row,
        layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
          before.sockets.tcp.host.rows at_ = ok (some row) →
        ∀ n, res = .Ok n → 0 < n.val → before.sockets.tcp.host.clock.val ≤ row.now.val)
      (ran : sockets.tcp_data.TcpSockets.recv_slice tcp before.sockets.tcp h out = ok (res, ts', out'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicTcpLifecycleStep driver tcp udp deviceMtu before after
  | close {before after : State} (h : sockets.TcpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle) (ts' : TcpSocks)
      (ran : sockets.tcp_calls.TcpSockets.close tcp before.sockets.tcp h = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicTcpLifecycleStep driver tcp udp deviceMtu before after
  | abort {before after : State} (h : sockets.TcpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle) (ts' : TcpSocks)
      (ran : sockets.tcp_calls.TcpSockets.abort tcp before.sockets.tcp h = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicTcpLifecycleStep driver tcp udp deviceMtu before after
  | remove_tcp {before after : State} (h : sockets.TcpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle)
      (ran : sockets.SocketSet.remove_tcp tcp udp before.sockets h = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicTcpLifecycleStep driver tcp udp deviceMtu before after
  | release_tcp {before after : State} (h : sockets.TcpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle)
      (ran : sockets.SocketSet.release_tcp tcp udp before.sockets h = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicTcpLifecycleStep driver tcp udp deviceMtu before after

/-- Finite interleaved sequence of empty-route configuration, public TCP
socket lifecycle operations, and public `InterfaceOf.poll` calls. -/
inductive PublicTcpLifecycleSequence
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) :
    State → State → Prop where
  | nil (s : State) : PublicTcpLifecycleSequence driver tcp udp deviceMtu s s
  | cons {s₁ s₂ s₃ : State}
      (step : PublicTcpLifecycleStep driver tcp udp deviceMtu s₁ s₂)
      (rest : PublicTcpLifecycleSequence driver tcp udp deviceMtu s₂ s₃) :
      PublicTcpLifecycleSequence driver tcp udp deviceMtu s₁ s₃

theorem PublicTcpLifecycleSequence.append {deviceMtu : U32} {s₁ s₂ s₃ : State}
    (p : PublicTcpLifecycleSequence driver tcp udp deviceMtu s₁ s₂)
    (q : PublicTcpLifecycleSequence driver tcp udp deviceMtu s₂ s₃) :
    PublicTcpLifecycleSequence driver tcp udp deviceMtu s₁ s₃ := by
  induction p with
  | nil _ => exact q
  | cons step _ ih => exact .cons step (ih q)

theorem PublicTcpLifecycleSequence.of_empty_route {deviceMtu : U32} {s₁ s₂ : State}
    (seq : EmptyRoutePublicSequence driver tcp udp s₁ s₂) :
    PublicTcpLifecycleSequence driver tcp udp deviceMtu s₁ s₂ := by
  induction seq with
  | nil s => exact .nil s
  | cons step _ ih =>
    cases step with
    | configure addressing applied empty ran devEq sockEq =>
      exact .cons (.configure addressing applied empty ran devEq sockEq) ih
    | poll timestamp answer ran =>
      exact .cons (.poll timestamp answer ran) ih

private theorem staged_outer_tcp_live
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : SeqBundle deviceMtu bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {stack : Stack R MB} {j : Layers}
    (st : AdmittedStagedOuter bundle linkLaws stack j) :
    ∃ g₃ h₃, Rel₃ j.upper.first g₃ h₃ := by
  rcases st with outer | ⟨_, _, staged⟩
  · obtain ⟨_, _, _, _, ⟨_, _, ⟨g₃, liveTcp⟩, _, _⟩, _⟩ := outer
    exact ⟨g₃, _, liveTcp⟩
  · obtain ⟨_, _, _, _, ⟨_, _, ⟨g₃, liveTcp⟩, _, _⟩, _⟩ := staged
    exact ⟨g₃, _, liveTcp⟩

private theorem open_resolution_rows_ringWf
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {t : fictionet_layer_tcp.Tcp TM B G C O} {g₃ h₃}
    (rel : TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey deviceMtu t g₃ h₃)
    {at_ : Usize} {row : fictionet_layer_tcp.conn.Conn B G}
    (hRow : layer.Rows.row TcpRows t.rows at_ = ok (some row)) :
    TcpLayerTopInv.RingWf (TcpLayerTopInv.bufLaw tcpLaws) row.send_buffer ∧
      TcpLayerTopInv.RingWf (TcpLayerTopInv.bufLaw tcpLaws) row.recv_buffer := by
  obtain ⟨_, _, top, _, _, _, _⟩ := rel
  obtain ⟨_, _, hRowsPlus, _, _⟩ := top.witness
  obtain ⟨n, hCnt, _⟩ := hRowsPlus.1.count_ok
  have hLt : at_.val < n.val := by
    by_contra hGe
    have hNone := tcpLaws.rows.2.2.1 t.rows n at_ hCnt (by omega)
    rw [hRow] at hNone
    cases Library.ok_inj hNone
  have hSlot : TcpLayerTopInv.SlotSome TcpMem t at_ row := ⟨n, hCnt, hLt, hRow⟩
  have hWf := hRowsPlus.1.slot_wf at_ row hSlot
  exact ⟨hWf.send_ring, hWf.recv_ring⟩

/-- Arbitrary interleaved sequences of empty-route `InterfaceOf.configure`,
public TCP socket lifecycle calls, and public `InterfaceOf.poll` calls
starting from `InterfaceOf.new` and `SocketSet.new` preserve
`AdmittedNativeEmptyRoutesStagedLive`, `EmptyContextRoutes`, `RelatedByRows`,
`PollReach`, and live `Rel₂ final.lower.upper`. -/
theorem admitted_empty_routes_tcp_lifecycle_sequence
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State} {bundleInitial : Layers}
    {bundle : SeqBundle s.cx.device_ip_mtu bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (seq : PublicTcpLifecycleSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ out) :
    ∃ controlOut final,
      dev' = dev ∧
      EmptyContextRoutes out.ifaceState.cx ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws)
        (joinedView s ss initControl) out.ifaceState out.sockets controlOut final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      ∃ g₂ h₂, Rel₂ final.lower.upper g₂ h₂ := by
  have hSock := initial_sockets_of_new tcpRows udpRows startTcp installed onDevice startUdp sockNew
  have hReady : PrefixUdp.socketReady udp ss := ⟨hSock.udpCount, hSock.udpNoNamed⟩
  obtain ⟨hDevEq, _, hInitLive, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws)
    tcpRows udpRows ifaceNew startTcp installed onDevice startUdp sockNew
    ⟨admittedNativePollReady_of_new ifaceNew hReady, rfl,
      emptyContextRoutes_of_iface_new ifaceNew, Or.inl seed.outerInv⟩
  let receipts := AdmittedPollStepReceipts.of_empty_routes_staged
    (driver := trimmedDriver driver) (bundle := bundle) (initial := joinedView s ss initControl)
    laws tcpRows udpRows entries copyValid sizeBound ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  have hRun : ∀ {a b : State} {ctrl : Control} {j : Layers},
      PublicTcpLifecycleSequence driver tcp udp s.cx.device_ip_mtu a b →
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws)
        (joinedView s ss initControl) a.ifaceState a.sockets ctrl j →
      ∃ ctrlOut fin,
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
          (AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws)
          (joinedView s ss initControl) b.ifaceState b.sockets ctrlOut fin := by
    intro a b ctrl j hSeq
    induction hSeq generalizing ctrl j with
    | nil _ => exact fun hInv => ⟨ctrl, j, hInv⟩
    | @cons s₁ s₂ s₃ step _ ih =>
      intro hInv
      cases step with
      | configure addressing applied empty ran devEq sockEq =>
        obtain ⟨jMid, hMid, _⟩ := emptyRoutes_iface_configure_step laws hInv copyValid empty ran
        exact ih (sockEq ▸ hMid)
      | poll timestamp answer ran =>
        have hTrim := poll_trimmed_of_native (start := s₁) (out := s₂) ran
        obtain ⟨ctrlMid, jMid, _, _, hMid, _, _, _⟩ :=
          admitted_public_poll_step_of_receipts (deviceMtu := s.cx.device_ip_mtu) tcpRows
            (fun r => with_addressed_config_api r false)
            receipts hInv hTrim
        exact ih hMid
      | add_tcp res ran ifaceEq devEq =>
        have hMid := public_tcp_add_preserves_live (bundle := bundle) hInv ran
        exact ih (ifaceEq ▸ hMid)
      | listen h ep res ts' ran ifaceEq devEq sockEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_listen_preserves_live (bundle := bundle) tcpRows hInv ran
        exact ih (ifaceEq ▸ sockEq ▸ hMid)
      | connect h remote ep res ts' cx' v6Adm ran ifaceEq devEq sockEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_connect_preserves_live (bundle := bundle) tcpRows
          (laws.fixedTcp rfl) v6Adm hInv ran
        exact ih (ifaceEq ▸ sockEq ▸ hMid)
      | set_options h opts res ts' ran ifaceEq devEq sockEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_set_options_preserves_live (bundle := bundle) tcpRows hInv ran
        exact ih (ifaceEq ▸ sockEq ▸ hMid)
      | send_inplace h first payload back res ts' hNonempty hFits hRoom hWritten hSent ifaceEq devEq sockEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_send_inplace_preserves_live (bundle := bundle) tcpRows
          tcpEntriesLaw hNonempty hFits hInv hRoom hWritten hSent
        exact ih (ifaceEq ▸ sockEq ▸ hMid)
      | consume h n res ts' ran ifaceEq devEq sockEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_consume_preserves_live (bundle := bundle) tcpRows hInv ran
        exact ih (ifaceEq ▸ sockEq ▸ hMid)
      | send_slice h data res ts' hRowPos ran ifaceEq devEq sockEq =>
        obtain ⟨g₃, h₃, hTcpLive⟩ := staged_outer_tcp_live hInv.startLive.2.2.2
        have hRowReady : ∀ at_ row,
            layer.Rows.row TcpRows s₁.sockets.tcp.host.rows at_ = ok (some row) →
            TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
            (∀ n, res = .Ok n → 0 < n.val →
              row.orphaned = false ∧ s₁.sockets.tcp.host.clock.val ≤ row.now.val) := by
          intro at_ row hRow
          have hRowJ : layer.Rows.row TcpRows j.upper.first.rows at_ = ok (some row) :=
            (hInv.related.1.2 at_).symm.trans hRow
          exact ⟨(tcpRingWf hTcpLive hRowJ).1, hRowPos at_ row hRow⟩
        obtain ⟨jMid, hMid⟩ := public_tcp_send_slice_preserves_live (bundle := bundle) tcpRows
          tcpBufLw tcpBufInj hInv hRowReady ran
        exact ih (ifaceEq ▸ sockEq ▸ hMid)
      | recv_slice h out out' res ts' hRowPos ran ifaceEq devEq sockEq =>
        obtain ⟨g₃, h₃, hTcpLive⟩ := staged_outer_tcp_live hInv.startLive.2.2.2
        have hRowReady : ∀ at_ row,
            layer.Rows.row TcpRows s₁.sockets.tcp.host.rows at_ = ok (some row) →
            TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer ∧
            (∀ n, res = .Ok n → 0 < n.val → s₁.sockets.tcp.host.clock.val ≤ row.now.val) := by
          intro at_ row hRow
          have hRowJ : layer.Rows.row TcpRows j.upper.first.rows at_ = ok (some row) :=
            (hInv.related.1.2 at_).symm.trans hRow
          exact ⟨(tcpRingWf hTcpLive hRowJ).2, hRowPos at_ row hRow⟩
        obtain ⟨jMid, hMid⟩ := public_tcp_recv_slice_preserves_live (bundle := bundle) tcpRows
          tcpBufLw hInv hRowReady ran
        exact ih (ifaceEq ▸ sockEq ▸ hMid)
      | close h res ts' ran ifaceEq devEq sockEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_close_preserves_live (bundle := bundle) tcpRows hInv ran
        exact ih (ifaceEq ▸ sockEq ▸ hMid)
      | abort h res ts' ran ifaceEq devEq sockEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_abort_preserves_live (bundle := bundle) tcpRows hInv ran
        exact ih (ifaceEq ▸ sockEq ▸ hMid)
      | remove_tcp h res ran ifaceEq devEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_remove_preserves_live (bundle := bundle) tcpRows hInv ran
        exact ih (ifaceEq ▸ hMid)
      | release_tcp h res ran ifaceEq devEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_release_preserves_live (bundle := bundle) tcpRows hInv ran
        exact ih (ifaceEq ▸ hMid)
  obtain ⟨controlOut, final, hFinal⟩ := hRun seq hInitLive
  have hIpEq : final.lower.upper = out.ifaceState.stack.ip := by rw [hFinal.related.2]; rfl
  obtain ⟨g₂, h₂, hIpLive⟩ := emptyRoutes_staged_outer_ip_live hFinal.startLive.2.2.2 hIpEq
  exact ⟨controlOut, final, hDevEq, hFinal.startLive.2.2.1, hFinal, hFinal.related, hFinal.prior,
    g₂, h₂, hIpEq.symm ▸ hIpLive⟩

/-- An arbitrary `PublicTcpLifecycleSequence` followed by a public
`InterfaceOf.poll` recovers full `AdmittedLayerStatesLive`,
`Machines.Calls.Joined`, `JoinedPairRecorded`, poll observation, and
`EmptyContextRoutes`. -/
theorem admitted_empty_routes_tcp_lifecycle_then_poll
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State} {answer : iface.PollResult}
    {bundleInitial : Layers} {bundle : SeqBundle s.cx.device_ip_mtu bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (prefixSeq : PublicTcpLifecycleSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
      EmptyContextRoutes out.ifaceState.cx ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧ Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨_, _, devEq, _, hMidInv, _, _, _⟩ :=
    admitted_empty_routes_tcp_lifecycle_sequence tcpRows udpRows tcpEntriesLaw tcpBufLw tcpBufInj
      tcpRingWf ifaceNew startTcp installed onDevice startUdp sockNew laws entries copyValid
      sizeBound ipHeaderBound linkMediumStable ipPayloadFits bareIpMtus ethCoherent seed prefixSeq
  let receipts := AdmittedPollStepReceipts.of_empty_routes_staged
    (driver := trimmedDriver driver) (bundle := bundle) (initial := joinedView s ss initControl)
    laws tcpRows udpRows entries copyValid sizeBound ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  have hTrim := poll_trimmed_of_native (start := mid) (out := out) returned
  obtain ⟨controlOut, final, _, _, hOutInv, _, _, hFinalLayers⟩ :=
    admitted_public_poll_step_of_receipts (deviceMtu := s.cx.device_ip_mtu) tcpRows
      (fun r => with_addressed_config_api r false)
      receipts hMidInv hTrim
  exact ⟨controlOut, final, devEq, public_grant_poll_step_observation_iff.1 returned,
    hOutInv.startLive.2.2.1, hOutInv.related, hOutInv.prior, hFinalLayers,
    hFinalLayers.unpacked⟩

/-- Full-range (`68..65535`) four-layer theorem for an arbitrary interleaved
`PublicTcpLifecycleSequence` followed by a public `InterfaceOf.poll`, across
all three supported media. Discharges `EmptyContextRoutes`, `RingWf`, and
`fixedTcp` inductively while keeping native arrival (`arriveOfStart`) and
retained UDP compatibility (`retainedExclusion`) visibly explicit. -/
theorem inductive_empty_routes_tcp_lifecycle_then_poll
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (udpLaws : UdpStorageLaws UdpMem)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeEmptyRoutesArriveClause R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel UdpMem c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (prefixSeq : PublicTcpLifecycleSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
        GrantPollStepTrace driver tcp udp mid out timestamp) := by
  obtain ⟨linkCfg, freshLink, linkPack, linkMtu, linkEq, _, linkForm, linkRel, linkAdvance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have udpEq := (socket_set_new_fields sockNew).udpLayerEq
  subst udpState
  obtain ⟨udpCfgLive, udpCount, udpPack, udpFacts, udpForm, udpRel⟩ :=
    udpConfiguredBundlePack_of_new udpLaws startUdp
  obtain ⟨mtu, loopback, ifaceMtu, _, _, _, _, initMtu, ipStart, _⟩ :=
    ipNativeEmptyRoutesRel_start_of_iface_new driver address linkSources ports dev dev' now s ifaceNew
  let ipCfg := initStackIpConfig mtu loopback
  let ipCtor : Whole.State → Prop := fun q =>
    q = IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) initialSix
  have ipSpec := ipNativeEmptyRoutesRel_admittedClockSpec ipCfg [] [] [] initialSix ipCtor
    (arriveOfStart ipCfg ipCtor ipStart)
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance ipSpec ipStart ipNativeEmptyRoutesBoundaryWitness
      (by
        intro _ _ _ _ _ _ _ _ rel handed endpoint
        exact IpNativeEmptyRoutesRel.v6_transport_from_below rel handed endpoint)
      udpPack
  have batch : EmptyRouteConfigBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
      (IpNativeEmptyRoutesRel ipCfg [] [] [] initialSix ipCtor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle TcpMem tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄ StackUdpSourcesValid :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEmptyRoutesRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigureEmpty := ipNativeEmptyRoutesRel_configure_empty
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := by
        rw [udpRel]
        exact stagedUdpSyncBatchStep_of_evolvedUdp_survivors udpLaws udpAddresses udpFacts
          ((nativeUdpSyncSurvivorsCompatible_iff_retainedExclusion udpLaws).2
            (retainedExclusion _ _ _ udpFacts (udpRel ▸ udpPack.start₄)))
      fixedTcp := by
        intro _ _ _ _ related
        obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  obtain ⟨controlOut, final, devEq, obs, hEmptyCtx, rows, reach, live, hist⟩ :=
    admitted_empty_routes_tcp_lifecycle_then_poll (bundle := bundle)
      tcpLaws.rows udpLaws.rows tcpEntriesLaw (TcpLayerTopInv.bufLaw tcpLaws) tcpBufInj
      (fun rel hRow => open_resolution_rows_ringWf rel hRow)
      ifaceNew startTcp installed onDevice startUdp sockNew batch entries
      IpNativeEmptyRoutesRel.stack_copied_udpSourcesValid header_plus_ip_max_le_usize_max
      configured_ipHeaderBound
      (fun before after => (media after).1.trans (media before).1.symm)
      (fun live => (IpNativeEmptyRoutesRel.egressMtu live).payload)
      (by
        intro link ip l₁ h₁ l₂ h₂ bare linkLive ipLive
        have nativeBare : s.stack.link.medium = .Ip := (media linkLive).1.symm.trans bare
        have related : configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium link l₁ h₁ :=
          linkRel ▸ linkLive
        rw [nativeBare] at related
        obtain ⟨_, linkDevice, linkNd⟩ := BareIpConfigRel.configured_link_mtus linkMtu related
        have cfgMtu := (IpNativeEmptyRoutesRel.egressMtu ipStart).device.symm.trans initMtu.device
        have same := (IpNativeEmptyRoutesRel.egressMtu ipLive).device.trans cfgMtu
        rw [linkDevice, linkNd, same]
        exact ⟨ifaceMtu, ifaceMtu⟩)
      (fun ethernet related => (media related).2 ethernet) seed prefixSeq returned
  have hHist := hist
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hIpEmptyRel, _⟩ := hist
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, _, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, devEq,
    ⟨obs, obs.toGrantPollStepTrace⟩, hEmptyCtx, hIpEmptyRel.empty, rows, reach, live, hHist⟩

end PublicTcpLifecycleSequences

#print axioms PublicTcpLifecycleSequence.append
#print axioms PublicTcpLifecycleSequence.of_empty_route
#print axioms admitted_empty_routes_tcp_lifecycle_sequence
#print axioms admitted_empty_routes_tcp_lifecycle_then_poll
#print axioms inductive_empty_routes_tcp_lifecycle_then_poll

end StackGlue.Poll
