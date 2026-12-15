import StackProofs.Top.Glue.PollLiveEgress
import StackProofs.Top.Glue.PollTransportRows
import StackProofs.Top.Glue.PollTcpReadyLive

/-! The first TCP offer can use the quiet lower prepare already performed by
the fused scheduler. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (chainPrepare ipLayer ipTakes)
open StackEffect.Tx (ipMem linkMem)
open fictionet_layer_link (Link HEADER MIN_FRAME)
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

private def exactPoint (point : Point) : Point :=
  { point with joined := joinedView point.concrete.ifaceState point.concrete.sockets point.control }

private theorem idle_lower_receipts {before ready : Point}
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (lower : LowerCall driver now Tcp Udp before .Nothing none ready) :
    ready.concrete.ifaceState.stack.turn = before.concrete.ifaceState.stack.turn ∧
    ready.concrete.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now ∧
    ready.concrete.dev = before.concrete.dev ∧
    chainPrepare R MB (exactPoint before).joined.lower ready.concrete.ifaceState.stack.last_now =
      ok (none, ⟨ready.concrete.ifaceState.stack.link, ready.concrete.ifaceState.stack.ip,
        ready.control.networkPending⟩) := by
  have clock := lower.idle_keeps_last_now
  cases lower with
  | idle _ prepared upper _ device =>
    have projected := congrArg (fun joined : Layers => joined.lower) beforeRelated.2
    have beforeLower : before.joined.lower = (exactPoint before).joined.lower := projected
    have readyLower : ready.joined.lower = ⟨ready.concrete.ifaceState.stack.link,
        ready.concrete.ifaceState.stack.ip, ready.control.networkPending⟩ :=
      congrArg (fun joined : Layers => joined.lower) readyRelated.2
    have beforeTurn : before.joined.upper.turn = before.concrete.ifaceState.stack.turn :=
      congrArg (fun joined : Layers => joined.upper.turn) beforeRelated.2
    have readyTurn : ready.joined.upper.turn = ready.concrete.ifaceState.stack.turn :=
      congrArg (fun joined : Layers => joined.upper.turn) readyRelated.2
    have turn := readyTurn.symm.trans ((congrArg (fun pair => pair.turn) upper).trans beforeTurn)
    rw [beforeLower, readyLower, ← clock] at prepared
    exact ⟨turn, clock, device, prepared⟩

/-- A ready bare IP TCP step on TCP's turn consumes the earlier
idle lower prepare and replays on the actual joined row table. -/
theorem tcp_bare_ready_after_idle_lower
    {before ready : Point} {out : State} {went : iface.Went}
    {nextTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {ipCfg e4 e6 g4 g6 q} {ip : StackDriven.IpState R MB}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Machines.Calls.Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (tcpSpec : Machines.Calls.MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (ipSpec : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel (fun request n => n = request.payload.val) ipSizedDown
      ipWait ipArrival)
    (tcpLive : tcpRel ready.concrete.sockets.tcp.host tcpLogs tcpHistory)
    (ipLive : ipRel ready.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (rowsLaw : RowsLawful rowOps)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (lower : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (ifaceEq : ready.concrete.ifaceState =
      { before.concrete.ifaceState with stack := ready.concrete.ifaceState.stack })
    (tcpFirst : ready.concrete.ifaceState.stack.turn = .First)
    (medium : ready.concrete.ifaceState.stack.link.medium = .Ip)
    (tcpReady : (tcpLayer Tcp).prepare ready.concrete.sockets.tcp.host
      ready.concrete.ifaceState.stack.last_now = ok (some offer, nextTcp))
    (carried : Link.supports_family linkMem ready.concrete.ifaceState.stack.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header ready.concrete.ifaceState.stack.ip offer.requested =
      ok (.Now header, ip))
    (own : StackDriven.Own (⟨ready.concrete.ifaceState.stack,
      ⟨ready.concrete.sockets.tcp.host, ready.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (ipInv : IpLayerSend.IpInv (ipMem R MB) ipCfg e4 e6 g4 g6 ready.concrete.ifaceState.stack.ip q)
    (bound : ipBound + tcpBound ≤ Usize.max) (maxPayload : tcpBound ≤ 65535)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit before.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.tcp_step true driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  obtain ⟨turn, clock, device, prepared⟩ := idle_lower_receipts beforeRelated readyRelated lower
  have udpSecond (second : ready.concrete.ifaceState.stack.turn = .Second) : False := by
    rw [tcpFirst] at second
    cases second
  obtain ⟨control, joined, frames, step⟩ := tcp_bare_ready_live (start := exactPoint before)
    (idleUdp := before.concrete.sockets.udp.udp) tcpSpec ipSpec tcpLive ipLive rfl turn clock device
    ifaceEq (fun second => (udpSecond second).elim)
    (by rw [tcpFirst, socketsEq]; rfl) (congrArg (fun ss => ss.tcp.host) socketsEq)
    medium prepared tcpReady carried ipReady own ipInv bound maxPayload deviceSize returned
  obtain ⟨written, replayed, _⟩ := step.replayRows rowsLaw beforeRelated.1
  have same : withTcpRows (exactPoint before).joined before.joined.upper.first.rows = before.joined := beforeRelated.2.symm
  rw [same] at replayed
  exact ⟨control, withTcpRows joined written, frames, replayed⟩

#print axioms tcp_bare_ready_after_idle_lower

/-- A ready Ethernet TCP step on TCP's turn consumes the earlier
idle lower prepare and replays on the actual joined row table. -/
theorem tcp_ethernet_ready_after_idle_lower
    {before ready : Point} {out : State} {went : iface.Went}
    {nextTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {ip : StackDriven.IpState R MB} {link : StackDriven.LinkState}
    {mac : Std.Array U8 6#usize}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Machines.Calls.Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (tcpSpec : Machines.Calls.MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (ipSpec : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel (fun request n => n = request.payload.val) ipSizedDown
      ipWait ipArrival)
    (tcpLive : tcpRel ready.concrete.sockets.tcp.host tcpLogs tcpHistory)
    (ipLive : ipRel ready.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (coherent : LinkLayerArp.LinkCoherent ready.concrete.ifaceState.stack.link)
    (rowsLaw : RowsLawful rowOps)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (lower : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (ifaceEq : ready.concrete.ifaceState =
      { before.concrete.ifaceState with stack := ready.concrete.ifaceState.stack })
    (tcpFirst : ready.concrete.ifaceState.stack.turn = .First)
    (medium : ready.concrete.ifaceState.stack.link.medium = .Ethernet)
    (tcpReady : (tcpLayer Tcp).prepare ready.concrete.sockets.tcp.host
      ready.concrete.ifaceState.stack.last_now = ok (some offer, nextTcp))
    (carried : Link.supports_family linkMem ready.concrete.ifaceState.stack.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header ready.concrete.ifaceState.stack.ip offer.requested =
      ok (.Now header, ip))
    (linkReady : Link.prepare_header linkMem ready.concrete.ifaceState.stack.link header.requested =
      ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, link))
    (bound : HEADER.val + ipBound + tcpBound ≤ Usize.max) (maxPayload : tcpBound ≤ 65535)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit before.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.tcp_step false driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  obtain ⟨turn, clock, device, prepared⟩ := idle_lower_receipts beforeRelated readyRelated lower
  have udpSecond (second : ready.concrete.ifaceState.stack.turn = .Second) : False := by
    rw [tcpFirst] at second
    cases second
  obtain ⟨control, joined, frames, step⟩ := tcp_ethernet_ready_live (start := exactPoint before)
    (idleUdp := before.concrete.sockets.udp.udp) tcpSpec ipSpec tcpLive ipLive coherent rfl turn clock device
    ifaceEq (fun second => (udpSecond second).elim)
    (by rw [tcpFirst, socketsEq]; rfl) (congrArg (fun ss => ss.tcp.host) socketsEq)
    medium prepared tcpReady carried ipReady linkReady bound maxPayload deviceSize returned
  obtain ⟨written, replayed, _⟩ := step.replayRows rowsLaw beforeRelated.1
  have same : withTcpRows (exactPoint before).joined before.joined.upper.first.rows = before.joined := beforeRelated.2.symm
  rw [same] at replayed
  exact ⟨control, withTcpRows joined written, frames, replayed⟩

#print axioms tcp_ethernet_ready_after_idle_lower

end StackGlue.Poll
