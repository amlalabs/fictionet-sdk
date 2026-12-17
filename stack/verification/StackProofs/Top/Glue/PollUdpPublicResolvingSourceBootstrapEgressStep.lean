import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressPrepare
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressLeft
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressLower

/-! # One native UDP egress step on a table that holds datagrams queued from 0.0.0.0

On Ethernet and on bare IP. Link, IP and the device are those of lane 171's
`PublicSourceSentReturn` and `PublicSourceRetryReturn`; the UDP side is the table of
records. No history of the other datagrams is asked for. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
variable {driver : device.Device D} {now : time.Instant} {isIp : Bool}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32} {pack : LinkBundlePack linkBase mtu E}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop} {n : Usize}

/-- A step that sent the datagram `wire`. -/
structure BootstrapUdpSentReturn (driver : device.Device D) (now : time.Instant) (isIp : Bool)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (pack : LinkBundlePack linkBase mtu E)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : Whole.Six) (ctor : Whole.State → Prop) (n : Usize) (entries : List BootstrapUdpTracked)
    (ll : List E) (lh : List PollLinkEv) (il : List IpNativeRoutedEv) (ih : List IpEv) (start final : State)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (ready : fictionet_layer_udp.Udp UM U P Rows Addr) (wire : Slice U8)
    (header : layer.Header (fictionet_interface_packets.Frame U32)) (packet : Slice U8)
    (linkEvents : List E) (linkCrossed : List PollLinkEv) (event age : IpNativeRoutedEv)
    (write : DeviceTransmitFrame D) : Prop where
  media : UdpPublicSentMedia driver udp start.ifaceState final.ifaceState now start.dev final.dev start.sockets
    final.sockets isIp unit ready wire header packet linkCrossed write
  below : UdpPublicSentLower driver now isIp pack ipCfg e4 g4 g6 six ctor start.ifaceState.stack
    final.ifaceState.stack start.dev final.dev ll lh il ih unit wire header packet linkEvents linkCrossed event age
    write
  interface : final.ifaceState = { start.ifaceState with stack := final.ifaceState.stack }
  sockets : final.sockets = { start.sockets with
    udp := { start.sockets.udp with udp := final.sockets.udp.udp } }
  taken : BootstrapUdpTaken (udpMemOf udp) entries start.sockets.udp.udp ready unit
  emitted : ∃ d addrs, SameIp unit.requested.source unit.requested.destination addrs ∧
    UdpHeadEmitted (udpMemOf udp) ready final.sockets.udp.udp d addrs wire ∧
    ∀ t, BootstrapUdpPrepared (udpMemOf udp) entries start.sockets.udp.udp ready unit t → d = t.datagram
  table : BootstrapUdpTable (udpMemOf udp) n final.sockets.udp.udp (bootstrapUdpPopped ready.chosen entries)
  plain : UdpTxPlain (udpMemOf udp) final.sockets.udp.udp

theorem bootstrapUdp_step_sent_of_run (storage : UdpStorageLaws (udpMemOf udp))
    {start : State} {ifaceOut : iface.InterfaceOf R MB} {devOut : D} {setOut : Sockets}
    {entries : List BootstrapUdpTracked} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv}
    {ih : List IpEv}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Sent, ifaceOut, devOut, setOut))
    (lower : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor start.ifaceState.stack ll lh il ih)
    (lowerReady : LowerStackReady start.ifaceState.stack)
    (cache : IpLast6FreshAtPollClock start.ifaceState.stack)
    (station : isIp = false → start.ifaceState.stack.link.medium = .Ethernet ∧
      LinkLayerArp.LinkCoherent start.ifaceState.stack.link)
    (table : BootstrapUdpTable (udpMemOf udp) n start.sockets.udp.udp entries)
    (plain : UdpTxPlain (udpMemOf udp) start.sockets.udp.udp) :
    ∃ unit ready wire header packet linkEvents linkCrossed event age write,
      BootstrapUdpSentReturn driver now isIp udp pack ipCfg e4 g4 g6 six ctor n entries ll lh il ih start
        ⟨ifaceOut, devOut, setOut⟩ unit ready wire header packet linkEvents linkCrossed event age write := by
  obtain ⟨unit, ready, wire, out, media, prepare, size, emit⟩ := udp_step_sent_calls step
  obtain ⟨⟨_, prepared⟩, taken, table₁, plain₁, _⟩ := bootstrapUdp_prepare_some storage table plain prepare
  obtain ⟨⟨d, addrs, sameIp, emitted, own⟩, table', plain'⟩ :=
    bootstrapUdp_emit (entries := entries) (u := start.sockets.udp.udp) storage table₁ plain₁ prepared.ready size emit
  have final := (udp_step_keeps_ready isIp driver tcp udp step lowerReady).1
  obtain ⟨header, packet, linkEvents, linkCrossed, event, age, write, native, below⟩ :=
    media.public_lower prepared.payload lower cache lowerReady final station
  obtain ⟨interface, sockets⟩ : ifaceOut = { start.ifaceState with stack := ifaceOut.stack } ∧
      setOut = { start.sockets with udp := { start.sockets.udp with udp := setOut.udp.udp } } := by
    cases media with
    | bareIp ran => exact ⟨by rw [ran.interface], ran.sockets⟩
    | ethernet ran => exact ⟨ran.interface, ran.sockets⟩
  exact ⟨unit, ready, wire, header, packet, linkEvents, linkCrossed, event, age, write, {
    media := native, below, interface, sockets, taken, emitted := ⟨d, addrs, sameIp, emitted, own⟩
    table := table', plain := plain' }⟩

/-- The records after `answer` for the row chosen by `ready`. -/
def bootstrapUdpRetried (entries : List BootstrapUdpTracked) (i : Usize) :
    TransportRetryAnswer → List BootstrapUdpTracked
  | .later _ => entries
  | .never _ => bootstrapUdpPopped i entries

/-- A step that answered `.Retry`: IP or Link has to wait, or refused the SEND. -/
structure BootstrapUdpRetryReturn (driver : device.Device D) (now : time.Instant) (isIp : Bool)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (pack : LinkBundlePack linkBase mtu E)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : Whole.Six) (ctor : Whole.State → Prop) (n : Usize) (entries : List BootstrapUdpTracked)
    (ll : List E) (lh : List PollLinkEv) (il : List IpNativeRoutedEv) (ih : List IpEv) (start final : State)
    (ready : fictionet_layer_udp.Udp UM U P Rows Addr)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) (answer : TransportRetryAnswer)
    (linkEvents : List E) (linkCrossed : List PollLinkEv) (ipEvents : List IpNativeRoutedEv)
    (ipCrossed : List IpEv) : Prop where
  calls : UdpRetryCalls (udpMemOf udp) start.ifaceState.stack.last_now start.sockets.udp.udp ready
    final.sockets.udp.udp unit answer
  crossed : TransportRetryCrossed isIp start.ifaceState.stack final.ifaceState.stack unit.requested answer
    linkCrossed ipCrossed
  lower : ColdWildcardLowerReturn pack ipCfg e4 g4 g6 six ctor
    { start.ifaceState.stack with turn := .First } final.ifaceState.stack ll lh il ih
    linkEvents linkCrossed ipEvents ipCrossed
  cache : IpLast6FreshAtPollClock final.ifaceState.stack
  interface : final.ifaceState = { start.ifaceState with stack := final.ifaceState.stack }
  device : final.dev = start.dev ∧ LinkDeviceTransmitTrace driver now start.dev final.dev linkCrossed []
  sockets : final.sockets = { start.sockets with
    udp := { start.sockets.udp with udp := final.sockets.udp.udp } }
  taken : BootstrapUdpTaken (udpMemOf udp) entries start.sockets.udp.udp ready unit
  rows : UdpHeadRetried (udpMemOf udp) ready final.sockets.udp.udp answer
  /-- A datagram from 0.0.0.0 goes to IPv4, so it never starts a lookup. -/
  noLookup : ∀ t, BootstrapUdpPrepared (udpMemOf udp) entries start.sockets.udp.udp ready unit t →
    ∀ hop, answer ≠ .later (some hop)
  table : BootstrapUdpTable (udpMemOf udp) n final.sockets.udp.udp
    (bootstrapUdpRetried entries ready.chosen answer)
  plain : UdpTxPlain (udpMemOf udp) final.sockets.udp.udp
  /-- The report the next `pull` hands up, or none. -/
  owed : final.sockets.udp.udp.send_error = answer.owes

theorem bootstrapUdp_step_retry_of_run (storage : UdpStorageLaws (udpMemOf udp))
    {start : State} {ifaceOut : iface.InterfaceOf R MB} {devOut : D} {setOut : Sockets}
    {entries : List BootstrapUdpTracked} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv}
    {ih : List IpEv}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Retry, ifaceOut, devOut, setOut))
    (lower : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor start.ifaceState.stack ll lh il ih)
    (lowerReady : LowerStackReady start.ifaceState.stack)
    (cache : IpLast6FreshAtPollClock start.ifaceState.stack)
    (table : BootstrapUdpTable (udpMemOf udp) n start.sockets.udp.udp entries)
    (plain : UdpTxPlain (udpMemOf udp) start.sockets.udp.udp) :
    ∃ ready unit answer linkEvents linkCrossed ipEvents ipCrossed,
      BootstrapUdpRetryReturn driver now isIp udp pack ipCfg e4 g4 g6 six ctor n entries ll lh il ih start
        ⟨ifaceOut, devOut, setOut⟩ ready unit answer linkEvents linkCrossed ipEvents ipCrossed := by
  obtain ⟨unit, ready, answer, linkCrossed, ipCrossed, calls, crossed⟩ := udp_step_retry_crossed_of_run step
  obtain ⟨_, deviceKept, _, interface, _, _, turn, _, sockets, keepsReady, _⟩ :=
    udp_step_retry_frame_and_handoff_state isIp driver tcp udp step
  obtain ⟨linkEvents, ipEvents, reached⟩ := crossed.lower_return lower cache (keepsReady lowerReady)
  rw [turn] at reached
  obtain ⟨_, _, _, _, fresh, _⟩ := crossed.keeps_native_cache
  obtain ⟨⟨_, prepared⟩, taken, table₁, plain₁, _⟩ := bootstrapUdp_prepare_some storage table plain calls.prepared
  have v6 := crossed.token_v6
  have free : ready.send_error = none := prepared.ready.ready.1
  obtain ⟨rows, table', plain', owed⟩ :
      UdpHeadRetried (udpMemOf udp) ready setOut.udp.udp answer ∧
        BootstrapUdpTable (udpMemOf udp) n setOut.udp.udp (bootstrapUdpRetried entries ready.chosen answer) ∧
        UdpTxPlain (udpMemOf udp) setOut.udp.udp ∧ setOut.udp.udp.send_error = answer.owes := by
    cases calls with
    | @later marked token _ recorded deferred =>
      obtain ⟨put, table', plain'⟩ := bootstrapUdp_deferred (token := token) storage table₁ plain₁ prepared.ready
        (fun hop is_ => v6 hop (by rw [is_])) recorded deferred
      have frame := put.frame
      unfold UdpPullFrame at frame
      exact ⟨put, table', plain', by rw [frame]; exact free⟩
    | never _ unsent =>
      obtain ⟨left, table', plain'⟩ := bootstrapUdp_unsent (now := start.ifaceState.stack.last_now) storage table₁ plain₁
        prepared.ready unsent
      exact ⟨left, table', plain', by rw [left.frame]; rfl⟩
  refine ⟨ready, unit, answer, linkEvents, linkCrossed, ipEvents, ipCrossed, {
    calls, crossed, lower := reached, cache := fresh cache, interface
    device := ⟨deviceKept, ?_, crossed.no_device_frames⟩, sockets, taken, rows
    noLookup := fun t is_ hop later => ?_, table := table', plain := plain', owed }⟩
  · rw [deviceKept]; exact .nil _
  · obtain ⟨address, family⟩ := v6 hop later
    rw [is_.destination] at family; cases family

/-- A step that asked IP for nothing. With `.Full` the device had no room: `prepare` took
the datagram, and it stays first on its row. -/
theorem bootstrapUdp_step_unsent_of_run (storage : UdpStorageLaws (udpMemOf udp))
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets} {went : iface.Went}
    {entries : List BootstrapUdpTracked} (kind : went = .Nothing ∨ went = .Full)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
    (table : BootstrapUdpTable (udpMemOf udp) n set.udp.udp entries)
    (plain : UdpTxPlain (udpMemOf udp) set.udp.udp) :
    UdpNoSendLower driver tcp udp isIp s s' now dev dev' set set' went ∧
      BootstrapUdpTable (udpMemOf udp) n set'.udp.udp entries ∧ UdpTxPlain (udpMemOf udp) set'.udp.udp ∧
      (went = .Full → ∃ unit, udpPrepare (udpMemOf udp) set.udp.udp s.stack.last_now = ok (some unit, set'.udp.udp) ∧
        BootstrapUdpTaken (udpMemOf udp) entries set.udp.udp set'.udp.udp unit) := by
  obtain ⟨calls, _, lower⟩ := udp_step_no_send_of_run (by rcases kind with rfl | rfl <;> simp) step
  refine ⟨lower, ?_⟩
  cases calls with
  | deferred | waits | refused => rcases kind with no | no <;> cases no
  | quiet prepare =>
    obtain ⟨table', plain', _⟩ := bootstrapUdp_prepare_none storage table plain prepare
    exact ⟨table', plain', fun no => by cases no⟩
  | full prepare =>
    obtain ⟨_, taken, table', plain', _⟩ := bootstrapUdp_prepare_some storage table plain prepare
    exact ⟨table', plain', fun _ => ⟨_, prepare, taken⟩⟩

end StackGlue.Poll
