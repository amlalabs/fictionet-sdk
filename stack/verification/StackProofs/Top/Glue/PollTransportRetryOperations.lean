import StackProofs.Top.Glue.PollTcpRetryOperations
import StackProofs.Top.Glue.PollUdpRetryOperations
import StackProofs.Top.Glue.PollTurnLending

/-! Unified native TCP and UDP `.Retry` branch receipts across Bare IP and
Ethernet, joined `networkTakes` adapters on arbitrary `netPending`, and the
explicit interface with the single following native `lower_step` and existing
`RetryHandoff`.

Every native receipt, framing theorem, joined `networkTakes` adapter, and
direct `lower_step` / `RetryHandoff` interface in Sections 1-4 is independent
of any extra lower prepare or global quiet premise. Section 5 provides the
optional caller-supplied adapter into `TurnStepJoined.retry` and `RetryHandoff`
only when a caller externally supplies the quiet pre-prepare and post-write
lower prepare that `TransportStep.retry` requires. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)
open fictionet_layer_link (HEADER)
open Machines Machines.Calls
open StackDriven.Prepare (ipLayer ipTakes linkTakes networkTakes)
open StackGlue (tcpLayer udpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr

/-! ## Section 1: Unified native `.Retry` operation receipts and framing -/

/-- Unified exhaustive native `.Retry` operation receipt covering both TCP
(`InterfaceOf.tcp_step`) and UDP (`InterfaceOf.udp_step`) across Bare IP
(`isIp = true`) and Ethernet (`isIp = false`), with zero extra lower prepare or
global quiet premise. -/
inductive TransportRetryOps
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    Bool → iface.InterfaceOf R MB → iface.InterfaceOf R MB → time.Instant → D → D →
    Sockets → Sockets → Prop
  | tcp {isIp : Bool} {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
      {set set' : Sockets}
      (ops : TcpRetryOps driver tcp udp isIp s s' ts dev dev' set set') :
      TransportRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | udp {isIp : Bool} {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
      {set set' : Sockets}
      (ops : UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set') :
      TransportRetryOps driver tcp udp isIp s s' ts dev dev' set set'

/-- Extract a unified `TransportRetryOps` receipt from any native TCP or UDP
`.Retry` step on Bare IP or Ethernet, with no extra lower prepare or quiet
premise. -/
theorem transport_step_retry_operations
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Sockets}
    (step :
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
        ok (.Retry, s', dev', set') ∨
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
        ok (.Retry, s', dev', set')) :
    TransportRetryOps driver tcp udp isIp s s' ts dev dev' set set' :=
  match step with
  | .inl hTcp => .tcp (tcp_step_retry_operations hTcp)
  | .inr hUdp => .udp (udp_step_retry_operations isIp driver tcp udp hUdp)

/-- Unified native framing, clock preservation, device-invariance, offer
witness, and unconditional `LowerStackReady` preservation across any native TCP
or UDP `.Retry` on Bare IP or Ethernet. -/
theorem transport_step_retry_frame_and_readiness
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Sockets}
    (step :
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
        ok (.Retry, s', dev', set') ∨
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
        ok (.Retry, s', dev', set')) :
    TransportRetryNetworkWrite s.stack s'.stack ∧
    dev' = dev ∧
    TxDeviceTrace driver ts dev [] dev' ∧
    s' = { s with stack := s'.stack } ∧
    s'.now = s.now ∧
    s'.stack.last_now = s.stack.last_now ∧
    (LowerStackReady s.stack → LowerStackReady s'.stack) ∧
    ((s'.stack.turn = .Second ∧
        set' = { set with tcp := { set.tcp with host := set'.tcp.host } } ∧
        ∃ unit offered,
          (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host
            s.stack.last_now = ok (some unit, offered)) ∨
     (s'.stack.turn = .First ∧
        set' = { set with udp := { set.udp with udp := set'.udp.udp } } ∧
        ∃ unit offered,
          (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp
            s.stack.last_now = ok (some unit, offered))) := by
  cases step with
  | inl hTcp =>
    obtain ⟨hWrite, hDev, hTx, hIface, hNow, hClock, hTurn, hSet, hReady, hOffer⟩ :=
      tcp_step_retry_frame_and_handoff_state hTcp
    exact ⟨hWrite, hDev, hTx, hIface, hNow, hClock, hReady, .inl ⟨hTurn, hSet, hOffer⟩⟩
  | inr hUdp =>
    obtain ⟨hWrite, hDev, hTx, hIface, hNow, hClock, hTurn, _, hSet, hReady, hOffer⟩ :=
      udp_step_retry_frame_and_handoff_state isIp driver tcp udp hUdp
    exact ⟨hWrite, hDev, hTx, hIface, hNow, hClock, hReady, .inr ⟨hTurn, hSet, hOffer⟩⟩

/-! ## Section 2: Unified joined `networkTakes` operations on arbitrary `netPending` -/

/-- Unified joined `networkTakes` retry receipt across TCP and UDP on arbitrary
`netPending` (zero lower prepare or global quiet premise). -/
inductive TransportRetryNetworkOps
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s s' : iface.InterfaceOf R MB) (set set' : Sockets)
    (netPending : layer.Pending (Frame U32)) : Prop
  | tcp (ops : TcpRetryNetworkOps tcp s s' set set' netPending) :
      TransportRetryNetworkOps tcp udp s s' set set' netPending
  | udp (ops : UdpRetryNetworkOps udp s s' set set' netPending) :
      TransportRetryNetworkOps tcp udp s s' set set' netPending

/-- Map any unified `TransportRetryOps` (TCP or UDP, Bare IP or Ethernet) to
its joined `(networkTakes R MB).LayerInst.{header,want,resolving_v6}` receipt on
`⟨s.stack.link, s.stack.ip, netPending⟩` for arbitrary `netPending`, without any
extra lower prepare or global quiet premise. -/
theorem transport_retry_network_operations
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Sockets}
    (ops : TransportRetryOps driver tcp udp isIp s s' ts dev dev' set set')
    (netPending : layer.Pending (Frame U32))
    (ipHeaderBound : isIp = false → ∀ req (hdr : layer.Header (Frame U32)),
      (ipLayer R MB).header s.stack.ip req = ok (.Now hdr, s.stack.ip) → hdr.len.val ≤ U32.max) :
    TransportRetryNetworkOps tcp udp s s' set set' netPending :=
  match ops with
  | .tcp hTcp => .tcp (tcp_retry_network_operations hTcp netPending ipHeaderBound)
  | .udp hUdp => .udp (udp_retry_network_operations hUdp netPending ipHeaderBound)

/-! ## Section 3: Network history transport across native `.Retry` -/

/-- Transport the Link/IP `ChainInv` across any native TCP or UDP `.Retry` on
either medium for arbitrary `pendingBefore`/`pendingAfter`, reusing
`TransportRetryNetworkWrite.keeps_network_history` with no extra lower prepare
or global quiet premise. -/
theorem transport_step_retry_keeps_network_history
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {LQ LA IQ IA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {linkBound ipBound linkBack ipBack pairBack linkInv ipInv
      ipSized linkSized wireSized linkInside ipInside}
    {linkArrival ipArrival : _ → Prop}
    (linkLaws : Lawful linkTakes linkApi linkBound linkBack ipBack linkInv linkSized wireSized
      (fun _ => True) linkInside linkArrival)
    (ipLaws : Lawful (ipTakes R MB) ipApi ipBound ipBack pairBack ipInv ipSized linkSized
      (fun _ => True) ipInside ipArrival)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Sockets}
    {pendingBefore pendingAfter : layer.Pending (Frame U32)} {history : _}
    (step :
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
        ok (.Retry, s', dev', set') ∨
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
        ok (.Retry, s', dev', set'))
    (live : ChainInv linkTakes (ipTakes R MB) linkInv ipInv
      ⟨s.stack.link, s.stack.ip, pendingBefore⟩ history) :
    ChainInv linkTakes (ipTakes R MB) linkInv ipInv
      ⟨s'.stack.link, s'.stack.ip, pendingAfter⟩ history :=
  match step with
  | .inl hTcp => tcp_step_retry_keeps_network_history linkLaws ipLaws hTcp live
  | .inr hUdp => udp_step_retry_keeps_network_history linkLaws ipLaws hUdp live

/-! ## Section 4: Single following `lower_step` and existing `RetryHandoff` interfaces -/

private theorem lowerCall_tx_trace
    {driver : device.Device D} {now : time.Instant}
    {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
    {udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {before after : Point} {went : iface.Went} {frame : Option (Slice U8)}
    (call : LowerCall driver now tcp udp before went frame after) :
    ∃ ops,
      TxDeviceTrace driver now before.concrete.dev ops after.concrete.dev ∧
      ops.map FrameOp.bytes = frame.toList := by
  cases call with
  | idle _ _ _ _ hDev =>
    rw [hDev]
    exact ⟨[], .nil _, rfl⟩
  | denied _ _ _ _ hTx hNoBuf hBack =>
    rw [hBack]
    exact ⟨[], .denied hTx hNoBuf (.nil _), rfl⟩
  | sent _ _ _ _ hTx hGrant _ hSend =>
    exact ⟨[⟨_, _, _, _, _⟩], .sent hTx hGrant hSend (.nil _), rfl⟩

/-- Direct interface between a native TCP or UDP `.Retry` and the single
immediately following `InterfaceOf.lower_step`, requiring neither a
`RetryHandoff` nor any extra lower prepare or global quiet premise. Automatically
transports `LowerStackReady` and `ChainInv` across the retry write and replays
the single following `lower_step` via `lower_step_replay_of_network_history`. -/
theorem transport_retry_prepares_following_lower_step
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
    {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
    {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
    {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
    {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
    {sz₁ : Frame U32 → Nat → Prop} {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
    {bk₂ : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {sz₂ : IpSend U32 Unit → Nat → Prop} {al₂ : Bool}
    {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
    {initial : Layers}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {ready mid : Point} {isIp : Bool} {answer : iface.Went} {stack : Stack R MB} {dev : D}
    {history : _}
    (network : ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ log, Rel₁ s log h) (fun s h => ∃ log, Rel₂ s log h)
      ready.joined.lower history)
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      ready.concrete.ifaceState ready.concrete.sockets ready.control ready.joined)
    (midRelated : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      mid.concrete.ifaceState mid.concrete.sockets mid.control mid.joined)
    (retry :
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.concrete.ifaceState now
        ready.concrete.dev ready.concrete.sockets = ok (.Retry, mid.concrete.toTuple) ∨
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.concrete.ifaceState now
        ready.concrete.dev ready.concrete.sockets = ok (.Retry, mid.concrete.toTuple))
    (readyOk : LowerStackReady ready.concrete.ifaceState.stack)
    (sizeBound : HEADER.val + b₂ ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver ready.concrete.dev now)
    (lower : iface.egress.InterfaceOf.lower_step driver mid.concrete.ifaceState.stack now
      mid.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output ops history',
      let next : Point := ⟨{ mid.concrete with
        ifaceState := { mid.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerStackReady mid.concrete.ifaceState.stack ∧
      LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst mid answer output next ∧
      RelatedByRows
        tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      ChainInv linkTakes (ipTakes R MB)
        (fun s h => ∃ log, Rel₁ s log h) (fun s h => ∃ log, Rel₂ s log h)
        next.joined.lower history' ∧
      TxDeviceTrace driver now ready.concrete.dev ops next.concrete.dev ∧
      ops.map FrameOp.bytes = output.toList := by
  have hFrame := transport_step_retry_frame_and_readiness retry
  have hDevEq : mid.concrete.dev = ready.concrete.dev := hFrame.2.1
  have hMidReady : LowerStackReady mid.concrete.ifaceState.stack :=
    hFrame.2.2.2.2.2.2.1 readyOk
  have hReadyLower : ready.joined.lower =
      ⟨ready.concrete.ifaceState.stack.link, ready.concrete.ifaceState.stack.ip,
        ready.control.networkPending⟩ :=
    congrArg (fun s : Layers => s.lower) related.2
  have hMidLower : mid.joined.lower =
      ⟨mid.concrete.ifaceState.stack.link, mid.concrete.ifaceState.stack.ip,
        mid.control.networkPending⟩ :=
    congrArg (fun s : Layers => s.lower) midRelated.2
  rw [hReadyLower] at network
  have hMidNet := transport_step_retry_keeps_network_history
    (pendingAfter := mid.control.networkPending) bundle.m₁.lawful bundle.m₂.lawful retry network
  rw [← hMidLower] at hMidNet
  obtain ⟨control, joined, output, hCall, hRel, history', hNextNet⟩ :=
    lower_step_replay_of_network_history (bundle := bundle) hMidNet midRelated hMidReady
      sizeBound (hDevEq.symm ▸ deviceExact) lower
  obtain ⟨ops, hTx, hBytes⟩ := lowerCall_tx_trace hCall
  exact ⟨control, joined, output, ops, history', hMidReady, hCall, hRel, hNextNet,
    hDevEq ▸ hTx, hBytes⟩

/-- Unified interface between a native TCP or UDP `.Retry`, an existing
`RetryHandoff`, and the single immediately following `InterfaceOf.lower_step`,
discharging `LowerStackReady mid` automatically and reusing
`lower_step_replay_after_transport_retry` without running or assuming a second
lower prepare. -/
theorem transport_retry_following_lower_step_with_handoff
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A}
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
    {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
    {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
    {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
    {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
    {sz₁ : Frame U32 → Nat → Prop} {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
    {bk₂ : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {sz₂ : IpSend U32 Unit → Nat → Prop} {al₂ : Bool}
    {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
    {initial : Layers}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {ready preRetry mid : Point} {isIp : Bool} {answer : iface.Went} {stack : Stack R MB} {dev : D}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (live : LayerStatesLive bundle ready.joined)
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      ready.concrete.ifaceState ready.concrete.sockets ready.control ready.joined)
    (midRelated : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      mid.concrete.ifaceState mid.concrete.sockets mid.control mid.joined)
    (reach : PollReach tcp udp api initial preRetry.joined)
    (handoff : RetryHandoff driver now tcp udp api initial preRetry mid)
    (retry :
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.concrete.ifaceState now
        ready.concrete.dev ready.concrete.sockets = ok (.Retry, mid.concrete.toTuple) ∨
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.concrete.ifaceState now
        ready.concrete.dev ready.concrete.sockets = ok (.Retry, mid.concrete.toTuple))
    (readyOk : LowerStackReady ready.concrete.ifaceState.stack)
    (sizeBound : HEADER.val + b₂ ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver ready.concrete.dev now)
    (lower : iface.egress.InterfaceOf.lower_step driver mid.concrete.ifaceState.stack now
      mid.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output ops,
      let next : Point := ⟨{ mid.concrete with
        ifaceState := { mid.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst mid answer output next ∧
      RelatedByRows
        tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      PollReach tcp udp api initial next.joined ∧
      LayerStatesLive bundle next.joined ∧
      TxDeviceTrace driver now ready.concrete.dev ops next.concrete.dev ∧
      ops.map FrameOp.bytes = output.toList :=
  match retry with
  | .inl hTcp =>
    tcp_step_retry_following_lower_step_handoff extract live related midRelated reach handoff
      hTcp readyOk sizeBound deviceExact lower
  | .inr hUdp =>
    udp_step_retry_following_lower_step_handoff extract live related midRelated reach handoff
      hUdp readyOk sizeBound deviceExact lower

/-! ## Section 5: Optional caller-supplied external-prepare adapter into `RetryHandoff` -/

/-- Optional adapter constructing `TurnStepJoined.retry` and `RetryHandoff` from
a joined `TransportRetryNetworkOps` receipt ONLY when a caller externally
supplies the quiet pre-prepare and post-write lower prepare required by
`TransportStep.retry`. Neither external prepare is part of the native receipts
in Sections 1-4. -/
theorem transport_retry_to_handoff_of_external_prepares
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {s s' : iface.InterfaceOf R MB} {dev : D}
    {set set' : Sockets}
    {control : Control} {joined : Layers}
    {netPending : layer.Pending (Frame U32)}
    {lowerOffer : Option (layer.Header fictionet_interface_frames.Device)}
    {finalNetwork : Network R MB}
    (related : Related s set control joined)
    (netOps : TransportRetryNetworkOps tcp udp s s' set set' netPending)
    (ifaceFrame : s' = { s with stack := { s.stack with
      link := s'.stack.link, ip := s'.stack.ip, link_due := s'.stack.link_due, turn := s'.stack.turn } })
    (turnFlip : s.stack.turn ≠ s'.stack.turn)
    (quiet : (networkTakes R MB).LayerInst.prepare
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now =
      ok (none, ⟨s.stack.link, s.stack.ip, netPending⟩))
    (lowerPrep : (networkTakes R MB).LayerInst.prepare
      ⟨s'.stack.link, s'.stack.ip, netPending⟩ s.stack.last_now =
      ok (lowerOffer, finalNetwork)) :
    let control' : Control := { control with networkPending := netPending, transportPending := .Nothing }
    let prePt : Point := ⟨⟨s, dev, set⟩, control, joined⟩
    let midPt : Point := ⟨⟨s', dev, set'⟩, control', joinedView s' set' control'⟩
    TurnStepJoined driver tcp udp now s dev set control joined
      .Retry [] s' dev set' control' (joinedView s' set' control') ∧
    RetryHandoff driver now tcp udp api initial prePt midPt := by
  dsimp only
  have hClock : s'.stack.last_now = s.stack.last_now := by rw [ifaceFrame]
  have hStep : TurnStepJoined driver tcp udp now s dev set control joined
      .Retry [] s' dev set'
      { control with networkPending := netPending, transportPending := .Nothing }
      (joinedView s' set' { control with networkPending := netPending, transportPending := .Nothing }) := by
    cases netOps with
    | tcp hTcp =>
      cases hTcp with
      | @deferred _ _ _ afterTcp _ hPrep hHdr hWant hRes hRec hDefer hTurn hSet =>
        have hTurnFirst : s.stack.turn = .First := by
          cases hT : s.stack.turn with
          | First => rfl
          | Second => exact (turnFlip (hT.trans hTurn.symm)).elim
        have hStep0 := turn_step_retry_tcp_wait driver tcp udp now dev s set control joined
          _ _ afterTcp set.udp.udp _ ⟨s.stack.link, s.stack.ip, netPending⟩
          ⟨s.stack.link, s.stack.ip, netPending⟩ ⟨s'.stack.link, s'.stack.ip, netPending⟩
          finalNetwork lowerOffer s'.stack.link_due _ related hPrep
          (fun h => by rw [hTurnFirst] at h; cases h) quiet hHdr hWant hRes hRec hDefer lowerPrep
        have hSetEq : ({ set with
            tcp := { set.tcp with host := afterTcp },
            udp := { set.udp with udp := udp_after_preference s.stack.turn set.udp.udp set.udp.udp } } :
            Sockets) = set' := by
          rw [hTurnFirst, udp_after_preference, hSet]
        have hSEq : ({ s with stack := { s.stack with
            link := s'.stack.link, ip := s'.stack.ip, link_due := s'.stack.link_due, turn := .Second } } :
            iface.InterfaceOf R MB) = s' := by
          rw [← hTurn]; exact ifaceFrame.symm
        simpa only [hSEq, hSetEq] using hStep0
      | @refused _ _ afterTcp _ hPrep hHdr hUnsent hLink hIp hTurn hSet =>
        have hTurnFirst : s.stack.turn = .First := by
          cases hT : s.stack.turn with
          | First => rfl
          | Second => exact (turnFlip (hT.trans hTurn.symm)).elim
        have hLower' : (networkTakes R MB).LayerInst.prepare
            ⟨s.stack.link, s.stack.ip, netPending⟩ s.stack.last_now = ok (lowerOffer, finalNetwork) := by
          rwa [hLink, hIp] at lowerPrep
        have hStep0 := turn_step_retry_tcp_refused driver tcp udp now dev s set control joined
          _ afterTcp set.udp.udp _ _ ⟨s.stack.link, s.stack.ip, netPending⟩
          ⟨s.stack.link, s.stack.ip, netPending⟩ finalNetwork lowerOffer s'.stack.link_due related
          hPrep (fun h => by rw [hTurnFirst] at h; cases h) quiet hHdr hUnsent hLower'
        have hSetEq : ({ set with
            tcp := { set.tcp with host := afterTcp },
            udp := { set.udp with udp := udp_after_preference s.stack.turn set.udp.udp set.udp.udp } } :
            Sockets) = set' := by
          rw [hTurnFirst, udp_after_preference, hSet]
        have hSEq : ({ s with stack := { s.stack with
            link := s.stack.link, ip := s.stack.ip, link_due := s'.stack.link_due, turn := .Second } } :
            iface.InterfaceOf R MB) = s' := by
          rw [← hLink, ← hIp, ← hTurn]; exact ifaceFrame.symm
        simpa only [hSEq, hSetEq] using hStep0
    | udp hUdp =>
      cases hUdp with
      | @deferred _ _ _ afterUdp _ hPrep hHdr hWant hRes hRec hDefer hTurn hSet =>
        have hTurnSecond : s.stack.turn = .Second := by
          cases hT : s.stack.turn with
          | First => exact (turnFlip (hT.trans hTurn.symm)).elim
          | Second => rfl
        have hStep0 := turn_step_retry_udp_wait driver tcp udp now dev s set control joined
          set.tcp.host _ _ afterUdp _ ⟨s.stack.link, s.stack.ip, netPending⟩
          ⟨s.stack.link, s.stack.ip, netPending⟩ ⟨s'.stack.link, s'.stack.ip, netPending⟩
          finalNetwork lowerOffer s'.stack.link_due _ related hPrep
          (fun h => by rw [hTurnSecond] at h; cases h) quiet hHdr hWant hRes hRec hDefer lowerPrep
        have hSetEq : ({ set with
            tcp := { set.tcp with host := tcp_after_preference s.stack.turn set.tcp.host set.tcp.host },
            udp := { set.udp with udp := afterUdp } } : Sockets) = set' := by
          rw [hTurnSecond, tcp_after_preference, hSet]
        have hSEq : ({ s with stack := { s.stack with
            link := s'.stack.link, ip := s'.stack.ip, link_due := s'.stack.link_due, turn := .First } } :
            iface.InterfaceOf R MB) = s' := by
          rw [← hTurn]; exact ifaceFrame.symm
        simpa only [hSEq, hSetEq] using hStep0
      | @refused _ _ afterUdp _ hPrep hHdr hUnsent hLink hIp hTurn hSet =>
        have hTurnSecond : s.stack.turn = .Second := by
          cases hT : s.stack.turn with
          | First => exact (turnFlip (hT.trans hTurn.symm)).elim
          | Second => rfl
        have hLower' : (networkTakes R MB).LayerInst.prepare
            ⟨s.stack.link, s.stack.ip, netPending⟩ s.stack.last_now = ok (lowerOffer, finalNetwork) := by
          rwa [hLink, hIp] at lowerPrep
        have hStep0 := turn_step_retry_udp_refused driver tcp udp now dev s set control joined
          set.tcp.host _ afterUdp _ _ ⟨s.stack.link, s.stack.ip, netPending⟩
          ⟨s.stack.link, s.stack.ip, netPending⟩ finalNetwork lowerOffer s'.stack.link_due related
          hPrep (fun h => by rw [hTurnSecond] at h; cases h) quiet hHdr hUnsent hLower'
        have hSetEq : ({ set with
            tcp := { set.tcp with host := tcp_after_preference s.stack.turn set.tcp.host set.tcp.host },
            udp := { set.udp with udp := afterUdp } } : Sockets) = set' := by
          rw [hTurnSecond, tcp_after_preference, hSet]
        have hSEq : ({ s with stack := { s.stack with
            link := s.stack.link, ip := s.stack.ip, link_due := s'.stack.link_due, turn := .First } } :
            iface.InterfaceOf R MB) = s' := by
          rw [← hLink, ← hIp, ← hTurn]; exact ifaceFrame.symm
        simpa only [hSEq, hSetEq] using hStep0
  exact ⟨hStep, retryHandoff_of_turnStepJoined hStep.byRows hClock⟩

#print axioms transport_step_retry_operations
#print axioms transport_step_retry_frame_and_readiness
#print axioms transport_retry_network_operations
#print axioms transport_step_retry_keeps_network_history
#print axioms transport_retry_prepares_following_lower_step
#print axioms transport_retry_following_lower_step_with_handoff
#print axioms transport_retry_to_handoff_of_external_prepares

end StackGlue.Poll
