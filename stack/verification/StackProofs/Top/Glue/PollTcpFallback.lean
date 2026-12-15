import StackProofs.Top.Glue.PollTcpFallbackPrep
import StackProofs.Top.Glue.PollTcpReadyLive
import StackProofs.Top.Glue.PollTcpRetryLive

/-! All eight active and idle TCP fallback outcomes on UDP's turn (`turn = .Second`)
parameterized uniformly over `TcpFallbackPrep` (covering `exact` and
`afterLowerIdle` cursors, skipped UDP and actual idle `udp_turn`, bare IP and
Ethernet, `Sent`, `Full`, `Nothing`, and all five internal `Retry` causes)
lifted to `TurnStepJoinedByRows` on the actual joined TCP row table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)
open fictionet_layer_link (Link HEADER MIN_FRAME)
open StackDriven.Prepare (chainPrepare ifacePrepare ipLayer ipTakes networkTakes)
open StackEffect.Tx (ipMem linkMem)
open StackGlue (tcpLayer udpLayer)
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "TcpTakes" =>
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple Tcp

private def fallbackExactPoint (point : Point) : Point :=
  { point with joined := joinedView point.concrete.ifaceState point.concrete.sockets point.control }

/-- Bare-IP ready TCP fallback (`Sent` and `Full` TX denial) on UDP's turn. -/
theorem tcp_bare_ready_fallback
    {before : Point} {nativeStart out : State} {went : iface.Went}
    {networkPending : layer.Pending (Frame U32)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {nextTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {ipCfg e4 e6 g4 g6 q} {ip : StackDriven.IpState R MB}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (tcpSpec : MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel (fun request n => n = request.payload.val) ipSizedDown
      ipWait ipArrival)
    (tcpLive : tcpRel nativeStart.sockets.tcp.host tcpLogs tcpHistory)
    (ipLive : ipRel nativeStart.ifaceState.stack.ip ipLogs ipHistory)
    (rowsLaw : RowsLawful rowOps)
    (prep : TcpFallbackPrep tcp udp before nativeStart networkPending idleUdp)
    (medium : nativeStart.ifaceState.stack.link.medium = .Ip)
    (tcpReady : (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
      nativeStart.ifaceState.stack.last_now = ok (some offer, nextTcp))
    (carried : Link.supports_family linkMem nativeStart.ifaceState.stack.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Now header, ip))
    (own : StackDriven.Own (⟨nativeStart.ifaceState.stack,
      ⟨nativeStart.sockets.tcp.host, nativeStart.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (ipInv : IpLayerSend.IpInv (ipMem R MB) ipCfg e4 e6 g4 g6 nativeStart.ifaceState.stack.ip q)
    (bound : ipBound + tcpBound ≤ Usize.max) (maxPayload : tcpBound ≤ 65535)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit before.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.tcp_step true driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  obtain ⟨control, joined, frames, step⟩ := tcp_bare_ready_live (start := fallbackExactPoint before)
    (idleUdp := idleUdp) tcpSpec ipSpec tcpLive ipLive rfl prep.turnEq prep.clockEq prep.deviceEq
    prep.facadeEq (fun _ => prep.udpIdle)
    (by rw [prep.udpFirst]; exact prep.udpWrite) prep.tcpSame medium prep.quiet
    tcpReady carried ipReady own ipInv bound maxPayload deviceSize returned
  obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact rowsLaw prep.beforeRelated step
  exact ⟨control, joined', frames, replayed⟩

/-- Ethernet ready TCP fallback (`Sent` and `Full` TX denial) on UDP's turn. -/
theorem tcp_ethernet_ready_fallback
    {before : Point} {nativeStart out : State} {went : iface.Went}
    {networkPending : layer.Pending (Frame U32)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {nextTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {ip : StackDriven.IpState R MB} {link : StackDriven.LinkState}
    {mac : Std.Array U8 6#usize}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (tcpSpec : MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel (fun request n => n = request.payload.val) ipSizedDown
      ipWait ipArrival)
    (tcpLive : tcpRel nativeStart.sockets.tcp.host tcpLogs tcpHistory)
    (ipLive : ipRel nativeStart.ifaceState.stack.ip ipLogs ipHistory)
    (coherent : LinkLayerArp.LinkCoherent nativeStart.ifaceState.stack.link)
    (rowsLaw : RowsLawful rowOps)
    (prep : TcpFallbackPrep tcp udp before nativeStart networkPending idleUdp)
    (medium : nativeStart.ifaceState.stack.link.medium = .Ethernet)
    (tcpReady : (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
      nativeStart.ifaceState.stack.last_now = ok (some offer, nextTcp))
    (carried : Link.supports_family linkMem nativeStart.ifaceState.stack.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Now header, ip))
    (linkReady : Link.prepare_header linkMem nativeStart.ifaceState.stack.link header.requested =
      ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, link))
    (bound : HEADER.val + ipBound + tcpBound ≤ Usize.max) (maxPayload : tcpBound ≤ 65535)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit before.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.tcp_step false driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  obtain ⟨control, joined, frames, step⟩ := tcp_ethernet_ready_live (start := fallbackExactPoint before)
    (idleUdp := idleUdp) tcpSpec ipSpec tcpLive ipLive coherent rfl prep.turnEq prep.clockEq prep.deviceEq
    prep.facadeEq (fun _ => prep.udpIdle)
    (by rw [prep.udpFirst]; exact prep.udpWrite) prep.tcpSame medium prep.quiet
    tcpReady carried ipReady linkReady bound maxPayload deviceSize returned
  obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact rowsLaw prep.beforeRelated step
  exact ⟨control, joined', frames, replayed⟩

/-- IP refusal (`Retry`) on TCP fallback (bare IP and Ethernet). -/
theorem tcp_ip_refused_fallback (isIp : Bool)
    {before : Point} {nativeStart out : State} {went : iface.Went}
    {networkPending : layer.Pending (Frame U32)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offered : fictionet_layer_tcp.Tcp TM B G C O}
    {offer : layer.Header (IpSend U32 Unit)} {why : SendRefusal}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    (tcpSpec : MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (tcpLive : tcpRel nativeStart.sockets.tcp.host tcpLogs tcpHistory)
    (rowsLaw : RowsLawful rowOps)
    (prep : TcpFallbackPrep tcp udp before nativeStart networkPending idleUdp)
    (tcpReady : (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered))
    (refused : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Never why, nativeStart.ifaceState.stack.ip))
    (lower : (networkTakes R MB).LayerInst.prepare
      ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩
      nativeStart.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  obtain ⟨control, joined, frames, step⟩ := tcp_ip_refused_live (start := fallbackExactPoint before)
    isIp (idleUdp := idleUdp) tcpSpec tcpLive rfl prep.turnEq prep.clockEq prep.deviceEq
    (fun _ => prep.udpIdle) (by rw [prep.udpFirst]; exact prep.udpWrite) prep.tcpSame prep.quiet
    tcpReady refused lower returned
  obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact rowsLaw prep.beforeRelated step
  exact ⟨control, joined', frames, replayed⟩

/-- IP wait (`Retry`) on TCP fallback (bare IP and Ethernet). -/
theorem tcp_ip_wait_fallback (isIp : Bool)
    {before : Point} {nativeStart out : State} {went : iface.Went}
    {networkPending : layer.Pending (Frame U32)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offered : fictionet_layer_tcp.Tcp TM B G C O}
    {offer : layer.Header (IpSend U32 Unit)} {waitingIp : StackDriven.IpState R MB}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (ipLive : ipRel nativeStart.ifaceState.stack.ip ipLogs ipHistory)
    (tcpSpec : MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (tcpLive : tcpRel nativeStart.sockets.tcp.host tcpLogs tcpHistory)
    (rowsLaw : RowsLawful rowOps)
    (prep : TcpFallbackPrep tcp udp before nativeStart networkPending idleUdp)
    (tcpReady : (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered))
    (waiting : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Later, nativeStart.ifaceState.stack.ip))
    (want : (ipLayer R MB).want nativeStart.ifaceState.stack.ip nativeStart.ifaceState.stack.last_now
      offer.requested = ok waitingIp)
    (noResolution : (networkTakes R MB).LayerInst.resolving_v6
      ⟨nativeStart.ifaceState.stack.link, waitingIp, networkPending⟩ offer.requested =
        ok (none, ⟨nativeStart.ifaceState.stack.link, waitingIp, networkPending⟩))
    (lower : (networkTakes R MB).LayerInst.prepare
      ⟨nativeStart.ifaceState.stack.link, waitingIp, networkPending⟩
      nativeStart.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  obtain ⟨control, joined, frames, step⟩ := tcp_ip_wait_live (start := fallbackExactPoint before)
    isIp (idleUdp := idleUdp) ipSpec ipLive tcpSpec tcpLive rfl prep.turnEq prep.clockEq prep.deviceEq
    (fun _ => prep.udpIdle) (by rw [prep.udpFirst]; exact prep.udpWrite) prep.tcpSame prep.quiet
    tcpReady waiting want noResolution lower returned
  obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact rowsLaw prep.beforeRelated step
  exact ⟨control, joined', frames, replayed⟩

/-- Link-disabled (`v6DisabledHop`) `Retry` on TCP fallback (bare IP and Ethernet). -/
theorem tcp_link_disabled_fallback (isIp : Bool)
    {before : Point} {nativeStart out : State} {went : iface.Went}
    {networkPending : layer.Pending (Frame U32)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offered : fictionet_layer_tcp.Tcp TM B G C O}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    (tcpSpec : MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (tcpLive : tcpRel nativeStart.sockets.tcp.host tcpLogs tcpHistory)
    (rowsLaw : RowsLawful rowOps)
    (prep : TcpFallbackPrep tcp udp before nativeStart networkPending idleUdp)
    (tcpReady : (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered))
    (ipReady : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Now header, nativeStart.ifaceState.stack.ip))
    (destination : LinkEffect.v6DisabledHop nativeStart.ifaceState.stack.link offer.requested.destination)
    (nextHop : LinkEffect.v6DisabledHop nativeStart.ifaceState.stack.link header.requested.next_hop)
    (headerBound : header.len.val ≤ U32.max)
    (lower : (networkTakes R MB).LayerInst.prepare
      ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩
      nativeStart.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  obtain ⟨control, joined, frames, step⟩ := tcp_link_disabled_live (start := fallbackExactPoint before)
    isIp (idleUdp := idleUdp) tcpSpec tcpLive rfl prep.turnEq prep.clockEq prep.deviceEq
    (fun _ => prep.udpIdle) (by rw [prep.udpFirst]; exact prep.udpWrite) prep.tcpSame prep.quiet
    tcpReady ipReady destination nextHop headerBound lower returned
  obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact rowsLaw prep.beforeRelated step
  exact ⟨control, joined', frames, replayed⟩

/-- Ethernet Link refusal (`Retry`) on TCP fallback. -/
theorem tcp_ethernet_link_refused_fallback
    {before : Point} {nativeStart out : State} {went : iface.Went}
    {networkPending : layer.Pending (Frame U32)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offered : fictionet_layer_tcp.Tcp TM B G C O}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {why : SendRefusal} {link : StackDriven.LinkState}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (ipLive : ipRel nativeStart.ifaceState.stack.ip ipLogs ipHistory)
    (tcpSpec : MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (tcpLive : tcpRel nativeStart.sockets.tcp.host tcpLogs tcpHistory)
    (rowsLaw : RowsLawful rowOps)
    (prep : TcpFallbackPrep tcp udp before nativeStart networkPending idleUdp)
    (tcpReady : (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered))
    (carried : Link.supports_family linkMem nativeStart.ifaceState.stack.link offer.requested.destination = ok true)
    (ready : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Now header, nativeStart.ifaceState.stack.ip))
    (refused : Link.prepare_header linkMem nativeStart.ifaceState.stack.link header.requested =
      ok (.Never why, link))
    (sizeBound : ipBound ≤ U32.max)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨link, nativeStart.ifaceState.stack.ip, networkPending⟩
      nativeStart.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.tcp_step false driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  obtain ⟨control, joined, frames, step⟩ := tcp_ethernet_link_refused_live (start := fallbackExactPoint before)
    (idleUdp := idleUdp) ipSpec ipLive tcpSpec tcpLive rfl prep.turnEq prep.clockEq prep.deviceEq
    (fun _ => prep.udpIdle) (by rw [prep.udpFirst]; exact prep.udpWrite) prep.tcpSame prep.quiet
    tcpReady carried ready refused sizeBound lower returned
  obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact rowsLaw prep.beforeRelated step
  exact ⟨control, joined', frames, replayed⟩

/-- Ethernet Link wait (`Retry`) on TCP fallback, carrying exact `resolving_v6`,
`waiting_for_v6`, and `sync_link_due` writebacks. -/
theorem tcp_ethernet_link_wait_fallback
    {before : Point} {nativeStart out : State} {went : iface.Went}
    {networkPending : layer.Pending (Frame U32)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offered : fictionet_layer_tcp.Tcp TM B G C O}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {link : StackDriven.LinkState}
    {finalNetwork : Network R MB} {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    (rowsLaw : RowsLawful rowOps)
    (prep : TcpFallbackPrep tcp udp before nativeStart networkPending idleUdp)
    (tcpReady : (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
      nativeStart.ifaceState.stack.last_now = ok (some offer, offered))
    (carried : Link.supports_family linkMem nativeStart.ifaceState.stack.link offer.requested.destination = ok true)
    (ready : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Now header, nativeStart.ifaceState.stack.ip))
    (unresolved : Link.prepare_header linkMem nativeStart.ifaceState.stack.link header.requested =
      ok (.Later, link))
    (lower : (networkTakes R MB).LayerInst.prepare
      ⟨out.ifaceState.stack.link, out.ifaceState.stack.ip, networkPending⟩
      nativeStart.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork))
    (returned : iface.egress.InterfaceOf.tcp_step false driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  obtain ⟨control, joined, frames, step⟩ := tcp_ethernet_link_wait_live (start := fallbackExactPoint before)
    (idleUdp := idleUdp) rfl prep.turnEq prep.clockEq prep.deviceEq
    (fun _ => prep.udpIdle) (by rw [prep.udpFirst]; exact prep.udpWrite) prep.tcpSame prep.quiet
    tcpReady carried ready unresolved lower returned
  obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact rowsLaw prep.beforeRelated step
  exact ⟨control, joined', frames, replayed⟩

/-- Idle TCP fallback (`Went.Nothing`): both transports and the lower chain
are quiet, completing a single full joined quiet prepare (`nothingJoined`) with
exact lower, idle-UDP, and idle-TCP writebacks and `PollReach` advancement. -/
theorem tcp_nothing_fallback (isIp : Bool)
    {before : Point} {nativeStart out : State} {went : iface.Went}
    {networkPending : layer.Pending (Frame U32)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {nextTcp : fictionet_layer_tcp.Tcp TM B G C O}
    (rowsLaw : RowsLawful rowOps)
    (prep : TcpFallbackPrep tcp udp before nativeStart networkPending idleUdp)
    (tcpIdle : (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
      nativeStart.ifaceState.stack.last_now = ok (none, nextTcp))
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    let control' : Control :=
      { before.control with networkPending := networkPending, transportPending := .Nothing }
    ∃ joined,
      went = .Nothing ∧
      ifacePrepare Tcp Udp R MB before.joined before.concrete.ifaceState.stack.last_now =
        ok (none, joined) ∧
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went []
        out.ifaceState out.dev out.sockets control' joined := by
  intro control'
  have ran := tcp_step_nothing_eq driver tcp udp isIp nativeStart.ifaceState nativeStart.sockets
    now nativeStart.dev nextTcp tcpIdle
  rcases out with ⟨sOut, devOut, setOut⟩
  have eq := Library.ok_inj (ran.symm.trans returned)
  simp only [EgressState.toTuple, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  have lowerIdle : chainPrepare R MB before.joined.lower before.concrete.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩) := by
    have hLower : before.joined.lower =
        (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower := by
      rw [prep.beforeRelated.2]; rfl
    rw [hLower, ← prep.clockEq]
    exact prep.quiet
  have tcpIdleBefore : (tcpLayer Tcp).prepare before.concrete.sockets.tcp.host
      before.concrete.ifaceState.stack.last_now = ok (none, nextTcp) := by
    simpa only [prep.tcpSame, prep.clockEq] using tcpIdle
  have udpIdleBefore : (udpLayer Udp).prepare before.concrete.sockets.udp.udp
      before.concrete.ifaceState.stack.last_now = ok (none, idleUdp) := by
    simpa only [prep.clockEq] using prep.udpIdle
  let afterPt : Point :=
    ⟨⟨nativeStart.ifaceState, nativeStart.dev,
      { nativeStart.sockets with tcp := { nativeStart.sockets.tcp with host := nextTcp } }⟩,
     control', before.joined⟩
  obtain ⟨joined, hPrep, hPostRel⟩ := egress_complete_idle_pair (after := afterPt) rowsLaw
    prep.beforeRelated lowerIdle prep.turnEq tcpIdleBefore
    (by change (udpLayer Udp).prepare before.concrete.sockets.udp.udp
          before.concrete.ifaceState.stack.last_now = ok (none, nativeStart.sockets.udp.udp)
        rw [prep.udpWrite]; exact udpIdleBefore)
  refine ⟨joined, rfl, hPrep, ?_⟩
  rw [prep.deviceEq]
  exact .nothingJoined prep.beforeRelated hPrep hPostRel rfl

end StackGlue.Poll
