import StackProofs.Top.Glue.PollLiveEgress
import StackProofs.Top.Glue.PollTransportRows
import StackProofs.Top.Glue.PollUdpReadyLive

/-! The first UDP offer can use the quiet lower prepare already performed by
the fused scheduler. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open fictionet_layer_link
open StackDriven.Prepare (chainPrepare ipLayer ipTakes)
open StackEffect.Tx (ipMem linkMem)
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

/-- A ready bare IP UDP offer on UDP's turn consumes the idle lower
prepare from the reachable point and writes back the true joined state.
The frame and device writeback come from the actual native UDP step. -/
theorem udp_bare_ready_after_idle_lower
    {before ready : Point} {out : State} {went : iface.Went}
    {nextUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {ipCfg e4 e6 g4 g6 q} {ip : StackDriven.IpState R MB}
    {UEv UF UU UW UN UQ UA : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) UQ UA}
    {udpRfc : Machines.Rfc UEv UF UU UW UN}
    {udpReading udpBound udpBack udpBackUp udpRel udpSized udpWait udpArrival udpLogs udpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (udpSpec : MeetsRfc (StackDriven.udpTakes Udp) udpApi udpRfc
      udpReading udpBound udpBack udpBackUp udpRel udpSized (fun request n => n = request.payload.val)
      udpWait udpArrival)
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel (fun request n => n = request.payload.val) ipSizedDown
      ipWait ipArrival)
    (rowsLaw : RowsLawful rowOps)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (lower : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (ifaceEq : ready.concrete.ifaceState =
      { before.concrete.ifaceState with stack := ready.concrete.ifaceState.stack })
    (udpFirst : ready.concrete.ifaceState.stack.turn = .Second)
    (udpLive : udpRel ready.concrete.sockets.udp.udp udpLogs udpHistory)
    (ipLive : ipRel ready.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (medium : ready.concrete.ifaceState.stack.link.medium = .Ip)
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare ready.concrete.sockets.udp.udp
      ready.concrete.ifaceState.stack.last_now = ok (some offer, nextUdp))
    (carried : fictionet_layer_link.Link.supports_family linkMem ready.concrete.ifaceState.stack.link
      offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header ready.concrete.ifaceState.stack.ip offer.requested =
      ok (.Now header, ip))
    (own : StackDriven.Own (⟨ready.concrete.ifaceState.stack,
      ⟨ready.concrete.sockets.tcp.host, ready.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (ipInv : IpLayerSend.IpInv (ipMem R MB) ipCfg e4 e6 g4 g6 ready.concrete.ifaceState.stack.ip q)
    (bound : ipBound + udpBound ≤ Usize.max)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit before.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.udp_step true driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  have clock := lower.idle_keeps_last_now
  cases lower with
  | idle _ prepared upper _ device =>
    let view : Point := ⟨before.concrete, before.control,
      joinedView before.concrete.ifaceState before.concrete.sockets before.control⟩
    have projected := congrArg (fun joined : Layers => joined.lower) beforeRelated.2
    have beforeLower : before.joined.lower = view.joined.lower := projected
    have readyLower : ready.joined.lower = ⟨ready.concrete.ifaceState.stack.link,
        ready.concrete.ifaceState.stack.ip, ready.control.networkPending⟩ :=
      congrArg (fun joined : Layers => joined.lower) readyRelated.2
    have beforeTurn : before.joined.upper.turn = before.concrete.ifaceState.stack.turn :=
      congrArg (fun joined : Layers => joined.upper.turn) beforeRelated.2
    have readyTurn : ready.joined.upper.turn = ready.concrete.ifaceState.stack.turn :=
      congrArg (fun joined : Layers => joined.upper.turn) readyRelated.2
    have turn := readyTurn.symm.trans ((congrArg (fun pair => pair.turn) upper).trans beforeTurn)
    rw [beforeLower, readyLower, ← clock] at prepared
    have tcpFirst (first : ready.concrete.ifaceState.stack.turn = .First) : False := by
      rw [udpFirst] at first
      cases first
    obtain ⟨control, joined, frames, step⟩ := udp_bare_ready_live (start := view)
      (idleTcp := before.concrete.sockets.tcp.host) udpSpec ipSpec udpLive ipLive rfl turn clock device
      ifaceEq (fun first => (tcpFirst first).elim)
      (by rw [udpFirst, socketsEq]; rfl) (congrArg (fun ss => ss.udp.udp) socketsEq)
      medium prepared udpReady carried ipReady own ipInv bound deviceSize returned
    obtain ⟨written, replayed, _⟩ := step.replayRows rowsLaw beforeRelated.1
    have same : withTcpRows view.joined before.joined.upper.first.rows = before.joined := beforeRelated.2.symm
    rw [same] at replayed
    exact ⟨control, withTcpRows joined written, frames, replayed⟩

#print axioms udp_bare_ready_after_idle_lower

/-- A ready Ethernet UDP offer on UDP's turn uses the preceding idle
lower prepare and preserves the joined TCP row table. -/
theorem udp_ethernet_ready_after_idle_lower
    {before ready : Point} {out : State} {went : iface.Went}
    {nextUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {ip : StackDriven.IpState R MB} {link : StackDriven.LinkState}
    {mac : Std.Array U8 6#usize}
    {UEv UF UU UW UN UQ UA : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) UQ UA}
    {udpRfc : Machines.Rfc UEv UF UU UW UN}
    {udpReading udpBound udpBack udpBackUp udpRel udpSized udpWait udpArrival udpLogs udpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (udpSpec : MeetsRfc (StackDriven.udpTakes Udp) udpApi udpRfc
      udpReading udpBound udpBack udpBackUp udpRel udpSized (fun request n => n = request.payload.val)
      udpWait udpArrival)
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel (fun request n => n = request.payload.val) ipSizedDown
      ipWait ipArrival)
    (rowsLaw : RowsLawful rowOps)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (lower : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (ifaceEq : ready.concrete.ifaceState =
      { before.concrete.ifaceState with stack := ready.concrete.ifaceState.stack })
    (udpFirst : ready.concrete.ifaceState.stack.turn = .Second)
    (udpLive : udpRel ready.concrete.sockets.udp.udp udpLogs udpHistory)
    (ipLive : ipRel ready.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (coherent : LinkLayerArp.LinkCoherent ready.concrete.ifaceState.stack.link)
    (medium : ready.concrete.ifaceState.stack.link.medium = .Ethernet)
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare ready.concrete.sockets.udp.udp
      ready.concrete.ifaceState.stack.last_now = ok (some offer, nextUdp))
    (ipReady : (ipLayer R MB).header ready.concrete.ifaceState.stack.ip offer.requested =
      ok (.Now header, ip))
    (linkReady : Link.prepare_header linkMem ready.concrete.ifaceState.stack.link header.requested =
      ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, link))
    (bound : HEADER.val + ipBound + udpBound ≤ Usize.max)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit before.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.udp_step false driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  have clock := lower.idle_keeps_last_now
  cases lower with
  | idle _ prepared upper _ device =>
    let view : Point := ⟨before.concrete, before.control,
      joinedView before.concrete.ifaceState before.concrete.sockets before.control⟩
    have projected := congrArg (fun joined : Layers => joined.lower) beforeRelated.2
    have beforeLower : before.joined.lower = view.joined.lower := projected
    have readyLower : ready.joined.lower = ⟨ready.concrete.ifaceState.stack.link,
        ready.concrete.ifaceState.stack.ip, ready.control.networkPending⟩ :=
      congrArg (fun joined : Layers => joined.lower) readyRelated.2
    have beforeTurn : before.joined.upper.turn = before.concrete.ifaceState.stack.turn :=
      congrArg (fun joined : Layers => joined.upper.turn) beforeRelated.2
    have readyTurn : ready.joined.upper.turn = ready.concrete.ifaceState.stack.turn :=
      congrArg (fun joined : Layers => joined.upper.turn) readyRelated.2
    have turn := readyTurn.symm.trans ((congrArg (fun pair => pair.turn) upper).trans beforeTurn)
    rw [beforeLower, readyLower, ← clock] at prepared
    have tcpFirst (first : ready.concrete.ifaceState.stack.turn = .First) : False := by
      rw [udpFirst] at first
      cases first
    obtain ⟨control, joined, frames, step⟩ := udp_ethernet_ready_live (start := view)
      (idleTcp := before.concrete.sockets.tcp.host) udpSpec ipSpec udpLive ipLive coherent rfl turn clock device
      ifaceEq (fun first => (tcpFirst first).elim)
      (by rw [udpFirst, socketsEq]; rfl) (congrArg (fun ss => ss.udp.udp) socketsEq)
      medium prepared udpReady ipReady linkReady bound deviceSize returned
    obtain ⟨written, replayed, _⟩ := step.replayRows rowsLaw beforeRelated.1
    have same : withTcpRows view.joined before.joined.upper.first.rows = before.joined := beforeRelated.2.symm
    rw [same] at replayed
    exact ⟨control, withTcpRows joined written, frames, replayed⟩

#print axioms udp_ethernet_ready_after_idle_lower

/-- UDP's bare IP fallback consumes the earlier idle lower prepare and
the TCP prepare that enabled the native fallback. -/
theorem udp_bare_ready_after_idle_tcp
    {before ready : Point} {out : State} {went : iface.Went}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    {nextUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {ipCfg e4 e6 g4 g6 q} {ip : StackDriven.IpState R MB}
    {UEv UF UU UW UN UQ UA : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) UQ UA}
    {udpRfc : Machines.Rfc UEv UF UU UW UN}
    {udpReading udpBound udpBack udpBackUp udpRel udpSized udpWait udpArrival udpLogs udpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (udpSpec : MeetsRfc (StackDriven.udpTakes Udp) udpApi udpRfc
      udpReading udpBound udpBack udpBackUp udpRel udpSized (fun request n => n = request.payload.val)
      udpWait udpArrival)
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel (fun request n => n = request.payload.val) ipSizedDown
      ipWait ipArrival)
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
    (tcpIdle : (StackGlue.tcpLayer Tcp).prepare ready.concrete.sockets.tcp.host
      ready.concrete.ifaceState.stack.last_now = ok (none, idleTcp))
    (done : sockets.tcp.TcpSockets.egress_done tcp { ready.concrete.sockets.tcp with host := idleTcp }
      false = ok tcpDone)
    (udpLive : udpRel ready.concrete.sockets.udp.udp udpLogs udpHistory)
    (ipLive : ipRel ready.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (medium : ready.concrete.ifaceState.stack.link.medium = .Ip)
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare ready.concrete.sockets.udp.udp
      ready.concrete.ifaceState.stack.last_now = ok (some offer, nextUdp))
    (carried : fictionet_layer_link.Link.supports_family linkMem ready.concrete.ifaceState.stack.link
      offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header ready.concrete.ifaceState.stack.ip offer.requested =
      ok (.Now header, ip))
    (own : StackDriven.Own (⟨ready.concrete.ifaceState.stack,
      ⟨tcpDone.host, ready.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (ipInv : IpLayerSend.IpInv (ipMem R MB) ipCfg e4 e6 g4 g6 ready.concrete.ifaceState.stack.ip q)
    (bound : ipBound + udpBound ≤ Usize.max)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit before.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.udp_step true driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev { ready.concrete.sockets with tcp := tcpDone } = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  have clock := lower.idle_keeps_last_now
  cases lower with
  | idle _ prepared upper _ device =>
    let view : Point := ⟨before.concrete, before.control,
      joinedView before.concrete.ifaceState before.concrete.sockets before.control⟩
    have projected := congrArg (fun joined : Layers => joined.lower) beforeRelated.2
    have beforeLower : before.joined.lower = view.joined.lower := projected
    have readyLower : ready.joined.lower = ⟨ready.concrete.ifaceState.stack.link,
        ready.concrete.ifaceState.stack.ip, ready.control.networkPending⟩ :=
      congrArg (fun joined : Layers => joined.lower) readyRelated.2
    have beforeTurn : before.joined.upper.turn = before.concrete.ifaceState.stack.turn :=
      congrArg (fun joined : Layers => joined.upper.turn) beforeRelated.2
    have readyTurn : ready.joined.upper.turn = ready.concrete.ifaceState.stack.turn :=
      congrArg (fun joined : Layers => joined.upper.turn) readyRelated.2
    have turn := readyTurn.symm.trans ((congrArg (fun pair => pair.turn) upper).trans beforeTurn)
    rw [beforeLower, readyLower, ← clock] at prepared
    let nativeReady : State := { ready.concrete with sockets := { ready.concrete.sockets with tcp := tcpDone } }
    let tcpWritten := { ready.concrete.sockets with tcp := { ready.concrete.sockets.tcp with host := idleTcp } }
    have keeps : tcpDone.host = idleTcp :=
      (egress_done_frame tcp ready.concrete.ifaceState tcpWritten ready.control
        (joinedView ready.concrete.ifaceState tcpWritten ready.control) false tcpDone rfl done).1
    have preparedTcp : (StackGlue.tcpLayer Tcp).prepare before.concrete.sockets.tcp.host
        ready.concrete.ifaceState.stack.last_now = ok (none, idleTcp) := by
      simpa only [socketsEq] using tcpIdle
    obtain ⟨control, joined, frames, step⟩ := udp_bare_ready_live (start := view) (nativeStart := nativeReady)
      (idleTcp := idleTcp) udpSpec ipSpec udpLive ipLive rfl turn clock device
      ifaceEq (fun _ => preparedTcp)
      (by change tcpDone.host = _; rw [keeps, tcpFirst]; rfl) (congrArg (fun ss => ss.udp.udp) socketsEq)
      medium prepared udpReady carried ipReady own ipInv bound deviceSize returned
    obtain ⟨written, replayed, _⟩ := step.replayRows rowsLaw beforeRelated.1
    have same : withTcpRows view.joined before.joined.upper.first.rows = before.joined := beforeRelated.2.symm
    rw [same] at replayed
    exact ⟨control, withTcpRows joined written, frames, replayed⟩

#print axioms udp_bare_ready_after_idle_tcp

/-- UDP's Ethernet fallback consumes the earlier idle lower prepare and
the TCP prepare that enabled the native fallback. -/
theorem udp_ethernet_ready_after_idle_tcp
    {before ready : Point} {out : State} {went : iface.Went}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    {nextUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {ip : StackDriven.IpState R MB} {link : StackDriven.LinkState}
    {mac : Std.Array U8 6#usize}
    {UEv UF UU UW UN UQ UA : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) UQ UA}
    {udpRfc : Machines.Rfc UEv UF UU UW UN}
    {udpReading udpBound udpBack udpBackUp udpRel udpSized udpWait udpArrival udpLogs udpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (udpSpec : MeetsRfc (StackDriven.udpTakes Udp) udpApi udpRfc
      udpReading udpBound udpBack udpBackUp udpRel udpSized (fun request n => n = request.payload.val)
      udpWait udpArrival)
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel (fun request n => n = request.payload.val) ipSizedDown
      ipWait ipArrival)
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
    (tcpIdle : (StackGlue.tcpLayer Tcp).prepare ready.concrete.sockets.tcp.host
      ready.concrete.ifaceState.stack.last_now = ok (none, idleTcp))
    (done : sockets.tcp.TcpSockets.egress_done tcp { ready.concrete.sockets.tcp with host := idleTcp }
      false = ok tcpDone)
    (udpLive : udpRel ready.concrete.sockets.udp.udp udpLogs udpHistory)
    (ipLive : ipRel ready.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (coherent : LinkLayerArp.LinkCoherent ready.concrete.ifaceState.stack.link)
    (medium : ready.concrete.ifaceState.stack.link.medium = .Ethernet)
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare ready.concrete.sockets.udp.udp
      ready.concrete.ifaceState.stack.last_now = ok (some offer, nextUdp))
    (ipReady : (ipLayer R MB).header ready.concrete.ifaceState.stack.ip offer.requested =
      ok (.Now header, ip))
    (linkReady : Link.prepare_header linkMem ready.concrete.ifaceState.stack.link header.requested =
      ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, link))
    (bound : HEADER.val + ipBound + udpBound ≤ Usize.max)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit before.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.udp_step false driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev { ready.concrete.sockets with tcp := tcpDone } = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  have clock := lower.idle_keeps_last_now
  cases lower with
  | idle _ prepared upper _ device =>
    let view : Point := ⟨before.concrete, before.control,
      joinedView before.concrete.ifaceState before.concrete.sockets before.control⟩
    have projected := congrArg (fun joined : Layers => joined.lower) beforeRelated.2
    have beforeLower : before.joined.lower = view.joined.lower := projected
    have readyLower : ready.joined.lower = ⟨ready.concrete.ifaceState.stack.link,
        ready.concrete.ifaceState.stack.ip, ready.control.networkPending⟩ :=
      congrArg (fun joined : Layers => joined.lower) readyRelated.2
    have beforeTurn : before.joined.upper.turn = before.concrete.ifaceState.stack.turn :=
      congrArg (fun joined : Layers => joined.upper.turn) beforeRelated.2
    have readyTurn : ready.joined.upper.turn = ready.concrete.ifaceState.stack.turn :=
      congrArg (fun joined : Layers => joined.upper.turn) readyRelated.2
    have turn := readyTurn.symm.trans ((congrArg (fun pair => pair.turn) upper).trans beforeTurn)
    rw [beforeLower, readyLower, ← clock] at prepared
    let nativeReady : State := { ready.concrete with sockets := { ready.concrete.sockets with tcp := tcpDone } }
    let tcpWritten := { ready.concrete.sockets with tcp := { ready.concrete.sockets.tcp with host := idleTcp } }
    have keeps : tcpDone.host = idleTcp :=
      (egress_done_frame tcp ready.concrete.ifaceState tcpWritten ready.control
        (joinedView ready.concrete.ifaceState tcpWritten ready.control) false tcpDone rfl done).1
    have preparedTcp : (StackGlue.tcpLayer Tcp).prepare before.concrete.sockets.tcp.host
        ready.concrete.ifaceState.stack.last_now = ok (none, idleTcp) := by
      simpa only [socketsEq] using tcpIdle
    obtain ⟨control, joined, frames, step⟩ := udp_ethernet_ready_live (start := view) (nativeStart := nativeReady)
      (idleTcp := idleTcp) udpSpec ipSpec udpLive ipLive coherent rfl turn clock device
      ifaceEq (fun _ => preparedTcp)
      (by change tcpDone.host = _; rw [keeps, tcpFirst]; rfl) (congrArg (fun ss => ss.udp.udp) socketsEq)
      medium prepared udpReady ipReady linkReady bound deviceSize returned
    obtain ⟨written, replayed, _⟩ := step.replayRows rowsLaw beforeRelated.1
    have same : withTcpRows view.joined before.joined.upper.first.rows = before.joined := beforeRelated.2.symm
    rw [same] at replayed
    exact ⟨control, withTcpRows joined written, frames, replayed⟩

#print axioms udp_ethernet_ready_after_idle_tcp

end StackGlue.Poll
