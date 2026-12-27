import StackProofs.Top.Glue.PollStateInvariant
import StackProofs.Top.Glue.PollEntryAddressedConfig
import StackProofs.Top.Glue.PollEgressFrame
import StackProofs.Top.Glue.PollClosingSweep
import TcpLayer.Top.Join.ResolutionSettleMeets
import TcpLayer.Top.Join.ReportPullReadback
import LayerJoin.ChainIdle
import UdpLayer.Top.Join.ReportPullForm
import StackProofs.Lemmas.HeadlineBridges
import StackProofs.Lemmas.IpToldRecorded
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollFixedDeviceContext

/-! Base assembly (`InterfaceOf::new` + `SocketSet::new`), single-poll
preservation of all 7 poll-entry premises (using strictly `RowsLawful`, zero
`closingRelated` and zero storage extensionality), and multi-poll induction
over arbitrary finite sequences of `InterfaceOf::poll` calls. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage StackHeadlineJoin StackIpTold StackIpLessons

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "udpRowOps" => udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "ipMem" => StackEffect.Tx.ipMem R MB

/-! ## Section 1: Base assembly from `InterfaceOf::new` and `SocketSet::new` -/

/-- Construct `PollLiveState`, `PollLiveStateByRows`, and all concrete
interface/socket entry invariants directly from `InterfaceOf::new` and
`SocketSet::new` (covering both Ethernet and bare-IP media, using only
`RowsLawful`). -/
theorem pollLiveState_of_new
    {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    (hTRows : RowsLawful rowOps) (hURows : RowsLawful udpRowOps)
    (hIfaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpLayer))
    (hSockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok ss))
    (hLive : live s ss initControl (joinedView s ss initControl)) :
    let initial := joinedView s ss initControl
    dev' = dev ∧
    PollLiveState tcp udp api live initial s ss initControl initial ∧
    PollLiveStateByRows tcp udp api live initial s ss initControl initial ∧
    PollSocketEntryInvariants tcp udp ss ∧
    InitialIfaceFacts driver address linkSources ipv4Ids dev now s dev' ∧
    InitialSocketsFacts tcp udp tcpHost udpLayer ss := by
  intro initial
  have hI := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s hIfaceNew
  have hS := initial_sockets_of_new hTRows hURows startTcp installed onDevice startUdp hSockNew
  have hEntry := hS.toPollSocketEntryInvariants
  have hRelReach := initial_related_and_reach (tcp := tcp) (udp := udp) api s ss initControl
  have hState : PollLiveState tcp udp api live initial s ss initControl initial :=
    PollLiveState.of_initial hRelReach.1 hI.ifaceInvariants hS.quiet hLive
  exact ⟨hI.devEq, hState, hState.toByRows, hEntry, hI, hS⟩

/-- Specialization of `pollLiveState_of_new` directly to `PrefixLive`
(`PollEntryLive.lean`), discharging all 5 concrete/scheduler fields of
`PrefixLive` automatically from `InterfaceOf::new` and `SocketSet::new`. -/
theorem pollLiveState_prefixLive_of_new
    {Q A : Type} {api : Api Layers Q A} {layers : Layers → Prop}
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    (hTRows : RowsLawful rowOps) (hURows : RowsLawful udpRowOps)
    (hIfaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpLayer))
    (hSockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok ss))
    (hLayers : layers (joinedView s ss initControl)) :
    let initial := joinedView s ss initControl
    dev' = dev ∧
    PollLiveState tcp udp api (PrefixLive tcp udp layers) initial s ss initControl initial ∧
    PollLiveStateByRows tcp udp api (PollPrefixLiveByRows tcp udp layers) initial s ss initControl initial := by
  intro initial
  have hSock := pollSocketEntryInvariants_of_new hTRows hURows startTcp installed onDevice startUdp hSockNew
  have hPref : PrefixLive tcp udp layers s ss initControl initial :=
    PollPrefixLive.of_socketEntry rfl hLayers hSock
  obtain ⟨hDev, hState, hByRows, _, _, _⟩ :=
    pollLiveState_of_new (api := api) (live := PrefixLive tcp udp layers)
      hTRows hURows hIfaceNew startTcp installed onDevice startUdp hSockNew hPref
  exact ⟨hDev, hState, hByRows.map_live PollPrefixLive.toByRows⟩

/-! ## Section 2: Single-poll step preservation -/

/-- The exact ordered RX and TX device observations of one completed
`InterfaceOf::poll` call. -/
def PollStepTrace
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (start out : State) (timestamp : time.Instant) : Prop :=
  ∃ (input : Input) (rx : List (Slice U8)) (tx : List (FrameOp D)),
    pollBeforeEgress driver tcp udp start timestamp = ok input ∧
    RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
    input.received = !rx.isEmpty ∧
    TxDeviceTrace driver input.now input.state.dev tx out.dev

/-- Receipts for the native prefix and the complete egress loop. -/
structure PollEgressReceiptsOf
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers)
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop) where
  egressLive : State → time.Instant → Input → Point → Prop
  egressPrefixLive : State → time.Instant → Input → Point → Prop := egressLive
  prefixByRows : ∀ {start : State} {timestamp : time.Instant} {control : Control} {joined : Layers} {input : Input},
    PollLiveStateByRows tcp udp api live initial
      start.ifaceState start.sockets control joined →
    pollBeforeEgress driver tcp udp start timestamp = ok input →
    ∃ controlEntry joinedEntry,
      PollReach tcp udp api initial joinedEntry ∧
      RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        input.state.ifaceState input.state.sockets controlEntry joinedEntry ∧
      PollIfaceInvariants input.state.ifaceState ∧
      egressPrefixLive start timestamp input ⟨input.state, controlEntry, joinedEntry⟩ ∧
      input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none
  egressHistory : ∀ {start out : State} {timestamp : time.Instant} {input : Input}
    {control controlEntry : Control} {joined joinedEntry : Layers} {changed : Bool},
    PollLiveStateByRows tcp udp api live initial start.ifaceState start.sockets control joined →
    pollBeforeEgress driver tcp udp start timestamp = ok input →
    PollReach tcp udp api initial joinedEntry →
    RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      input.state.ifaceState input.state.sockets controlEntry joinedEntry →
    egressPrefixLive start timestamp input ⟨input.state, controlEntry, joinedEntry⟩ →
    EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state out input.received changed →
    ∃ final ops, final.concrete = out ∧ PollReach tcp udp api initial final.joined ∧
      TxDeviceTrace driver input.now input.state.dev ops out.dev ∧
      (RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        final.concrete.ifaceState final.concrete.sockets final.control final.joined ∧
        egressLive start timestamp input final)
  egressTooBigQuiet : ∀ {start : State} {timestamp : time.Instant} {input : Input}
    {mid : Point} {changed : Bool},
    EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid.concrete input.received changed →
    input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none →
    egressLive start timestamp input mid →
    mid.concrete.sockets.tcp.host.too_big = none ∧ mid.concrete.sockets.udp.udp.too_big = none
/-- Egress receipts with a closure law for the replayed closing bookkeeping. -/
structure PollStepReceiptsOf
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers)
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop)
    extends PollEgressReceiptsOf driver tcp udp api initial live where
  liveAfterClosing : ∀ {start out : State} {timestamp : time.Instant} {input : Input}
    {mid : Point} {swept : Bool} {control : Control} {joined final : Layers},
    live start.ifaceState start.sockets control joined →
    out.ifaceState.cx = start.ifaceState.cx →
    egressLive start timestamp input mid →
    RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      mid.concrete.ifaceState mid.concrete.sockets mid.control mid.joined →
    PollReach tcp udp api initial final →
    RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      out.ifaceState out.sockets mid.control final →
    ClosingSweepBookkeeping tcp mid.concrete.sockets swept out.sockets →
    mid.concrete.ifaceState = out.ifaceState → mid.concrete.dev = out.dev →
    live out.ifaceState out.sockets mid.control final

def WithPollContext (allowTcp : Bool) (context live : Prop) : Prop :=
  if allowTcp then live else live ∧ context

namespace WithPollContext

theorem ready {allowTcp : Bool} {context live : Prop} : WithPollContext allowTcp context live → live := by
  cases allowTcp
  · exact And.left
  · exact id

theorem context {allowTcp : Bool} {context live : Prop} :
    WithPollContext allowTcp context live → (allowTcp = false → context) := by
  rintro kept rfl
  exact kept.2

theorem intro_parts {allowTcp : Bool} {context live : Prop} :
    live → (allowTcp = false → context) → WithPollContext allowTcp context live := by
  cases allowTcp
  · exact fun kept fromContext => ⟨kept, fromContext rfl⟩
  · exact fun kept _ => kept

end WithPollContext

/-- The restricted configured history carries the constructor MTU across poll rounds. -/
abbrev ConfiguredPollLive
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (deviceMtu : U32) (allowTcp : Bool)
    (networkLive : Stack R MB → Network R MB → Prop)
    (s : iface.InterfaceOf R MB) (ss : Sockets) (_ : Control) (joined : Layers) : Prop :=
  WithPollContext allowTcp (s.cx.device_ip_mtu = deviceMtu)
    (PrefixUdp.socketReady udp ss ∧ networkLive s.stack joined.lower)

/-! ## Section 3: Multi-poll sequence induction from construction -/

/-- A finite sequence of successful `InterfaceOf::poll` calls threading
`EgressState` (`ifaceState`, `dev`, `sockets`). -/
inductive PollSequence
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → List (time.Instant × iface.PollResult) → State → Prop where
  | nil (s : State) : PollSequence driver tcp udp s [] s
  | cons {s mid out : State} {ts : time.Instant} {ans : iface.PollResult}
      {rest : List (time.Instant × iface.PollResult)}
      (step : iface.InterfaceOf.poll driver tcp udp s.ifaceState ts s.dev s.sockets =
        ok (ans, mid.toTuple))
      (tail : PollSequence driver tcp udp mid rest out) :
      PollSequence driver tcp udp s ((ts, ans) :: rest) out

/-- Thread the constructor's context through every successful native poll. -/
theorem poll_sequence_keeps_context {before after : State} {calls : List (time.Instant × iface.PollResult)}
    (run : PollSequence driver tcp udp before calls after) :
    after.ifaceState.cx = before.ifaceState.cx := by
  induction run with
  | nil => rfl
  | cons step _ ih => exact ih.trans (public_poll_keeps_context step)

#print axioms poll_sequence_keeps_context

/-- Complete per-poll ordered RX/TX device traces paired with a `PollSequence`. -/
inductive PollSequenceTraces
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → List (time.Instant × iface.PollResult) → State → Prop where
  | nil (s : State) : PollSequenceTraces driver tcp udp s [] s
  | cons {s mid out : State} {ts : time.Instant} {ans : iface.PollResult}
      {rest : List (time.Instant × iface.PollResult)}
      (trace : PollStepTrace driver tcp udp s mid ts)
      (tail : PollSequenceTraces driver tcp udp mid rest out) :
      PollSequenceTraces driver tcp udp s ((ts, ans) :: rest) out

/-- Accumulate the actual RX/TX traces from successive native poll steps and
derive the result from the live state at the end of the sequence. -/
theorem poll_sequence_step_induction_of_local
    {Q A : Type} {api : Api Layers Q A}
    {initial joined : Layers} {start out : State} {control : Control}
    {calls : List (time.Instant × iface.PollResult)}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {rfc : Layers → Prop}
    (step : ∀ {s next : State} {control : Control} {joined : Layers}
      {timestamp : time.Instant} {answer : iface.PollResult},
      PollLiveStateByRows tcp udp api live initial s.ifaceState s.sockets control joined →
      iface.InterfaceOf.poll driver tcp udp s.ifaceState timestamp s.dev s.sockets = ok (answer, next.toTuple) →
      ∃ control' joined',
        PollStepTrace driver tcp udp s next timestamp ∧
        PollLiveStateByRows tcp udp api live initial next.ifaceState next.sockets control' joined')
    (headline : ∀ {s : State} {control final},
      PollLiveStateByRows tcp udp api live initial s.ifaceState s.sockets control final → rfc final)
    (seq : PollSequence driver tcp udp start calls out)
    (stateInv : PollLiveStateByRows tcp udp api live initial
      start.ifaceState start.sockets control joined) :
    ∃ controlOut final,
      PollSequenceTraces driver tcp udp start calls out ∧
      PollLiveStateByRows tcp udp api live initial
        out.ifaceState out.sockets controlOut final ∧
      rfc final := by
  induction seq generalizing control joined with
  | nil s =>
    exact ⟨control, joined, .nil s, stateInv, headline (s := s) stateInv⟩
  | cons returned _ ih =>
    obtain ⟨controlMid, joinedMid, trace, midLive⟩ := step stateInv returned
    obtain ⟨controlOut, final, tail, outLive, result⟩ := ih midLive
    exact ⟨controlOut, final, .cons trace tail, outLive, result⟩

#print axioms pollLiveState_of_new
#print axioms pollLiveState_prefixLive_of_new

#print axioms poll_sequence_step_induction_of_local

end StackGlue.Poll
