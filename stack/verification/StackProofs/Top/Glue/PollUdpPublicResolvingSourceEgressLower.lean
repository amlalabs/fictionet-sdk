import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressSent
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressRetried
import StackProofs.Top.Glue.PollUdpPublicEgressSent
import StackProofs.Top.Glue.PollUdpPublicEgressRetry

/-! # One native UDP egress step with the layers below it, on both media

Link's, IP's and the device's histories at the interface and device one native
step returned, and the history of every public SEND at its sockets. The lower
results are those of `udp_step_sent_public_of_run` and
`udp_step_retry_public_of_run`, which read no UDP history. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The SEND `prepare` answers names the length of its datagram. -/
theorem UdpPreparedHead.payload {UM U P Rows Addr : Type}
    {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} {n : Usize}
    {s s1 s' : fictionet_layer_udp.Udp UM U P Rows Addr} {now : U64}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (prepared : UdpPreparedHead mem n s s1 s' now unit) : unit.requested.payload.val = unit.len.val := by
  obtain ⟨_, _, _, _, _, m, _, _, _, _, _, _, _, _, _, request, _⟩ := prepared.ready.ready
  have small := prepared.small
  unfold Udp.maxLength at small
  have exact_ : ∀ i, fictionet_interface_datagrams.length unit.len = ok i → i.val = unit.len.val := by
    intro i run
    unfold fictionet_interface_datagrams.length at run
    have top : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = 4294967295 := by
      rw [UScalar.cast_val_eq]
      have max : core.num.U32.MAX.val = 4294967295 := rfl
      rw [max, Nat.mod_eq_of_lt (by scalar_tac)]
    have fits : ¬ unit.len > UScalar.cast .Usize core.num.U32.MAX := by
      change ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < unit.len.val
      omega
    simp only [lift, Std.bind_ok, fits, ↓reduceIte] at run
    rw [← Library.ok_inj run, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change unit.len.val < 2 ^ 32; omega)
  unfold fictionet_layer_udp.send_of at request
  cases entry : m.entry with
  | Outbound _ _ _ _ _ | Datagram _ _ _ =>
    rw [entry] at request
    obtain ⟨i, length, request⟩ := Library.bind_ok_inv request
    rw [← Library.ok_inj request]; exact exact_ i length

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

variable {driver : device.Device D} {now : time.Instant} {isIp : Bool}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32} {pack : LinkBundlePack linkBase mtu E}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

theorem PublicSourceSent.length {tick : U64} {history : PublicSourceHistory} {set set' : Sockets}
    {ready : fictionet_layer_udp.Udp UM U P Rows Addr}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {wire : Slice U8}
    (sent : PublicSourceSent udp c₀ facts₀ n tick history set set' ready unit wire) :
    unit.requested.payload.val = unit.len.val := by
  cases sent with
  | entry taken _ _ _ => obtain ⟨_, native⟩ := taken.native; exact native.payload
  | ordinary taken _ _ _ => obtain ⟨_, native⟩ := taken.native; exact native.payload

/-- What the step `start → final` that sent left. `unit` is the SEND UDP
prepared, `wire` its datagram and `packet` the IP packet. -/
structure PublicSourceSentReturn (driver : device.Device D) (now : time.Instant) (isIp : Bool)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (pack : LinkBundlePack linkBase mtu E)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : Whole.Six) (ctor : Whole.State → Prop) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (history : PublicSourceHistory) (ll : List E) (lh : List PollLinkEv)
    (il : List IpNativeRoutedEv) (ih : List IpEv) (start final : State)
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
  sources : StackUdpSourcesValid final.ifaceState.stack
  interface : final.ifaceState = { start.ifaceState with stack := final.ifaceState.stack }
  /-- Only UDP's host was written. -/
  sockets : final.sockets = { start.sockets with
    udp := { start.sockets.udp with udp := final.sockets.udp.udp } }
  udpHistory : PublicSourceSent udp c₀ facts₀ n start.ifaceState.stack.last_now history start.sockets
    final.sockets ready unit wire

/-- Every native `udp_step` that sent, from a lower state at the poll clock. On
Ethernet the interface's own Link must be an Ethernet Link whose neighbour hint
matches its table. -/
theorem publicSource_udp_step_sent_of_run (storage : UdpStorageLaws (udpMemOf udp))
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start : State} {ifaceOut : iface.InterfaceOf R MB} {devOut : D} {setOut : Sockets}
    {history : PublicSourceHistory} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv}
    {ih : List IpEv}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Sent, ifaceOut, devOut, setOut))
    (lower : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor start.ifaceState.stack ll lh il ih)
    (lowerReady : LowerStackReady start.ifaceState.stack)
    (cache : IpLast6FreshAtPollClock start.ifaceState.stack)
    (sources : StackUdpSourcesValid start.ifaceState.stack)
    (station : isIp = false → start.ifaceState.stack.link.medium = .Ethernet ∧
      LinkLayerArp.LinkCoherent start.ifaceState.stack.link)
    (initial : history.OnRows udp c₀ facts₀ n start.sockets) :
    ∃ unit ready wire header packet linkEvents linkCrossed event age write,
      PublicSourceSentReturn driver now isIp udp pack ipCfg e4 g4 g6 six ctor c₀ facts₀ n history ll lh il ih
        start ⟨ifaceOut, devOut, setOut⟩ unit ready wire header packet linkEvents linkCrossed event age write := by
  obtain ⟨unit, ready, wire, media, sent⟩ := publicSource_sent_of_run storage sendFacts step initial
  have final := (udp_step_keeps_ready isIp driver tcp udp step lowerReady).1
  obtain ⟨header, packet, linkEvents, linkCrossed, event, age, write, native, below⟩ :=
    media.public_lower sent.length lower cache lowerReady final station
  obtain ⟨sourceFields, addressFields⟩ := udp_step_keeps_cache step
  obtain ⟨interface, sockets⟩ : ifaceOut = { start.ifaceState with stack := ifaceOut.stack } ∧
      setOut = { start.sockets with udp := { start.sockets.udp with udp := setOut.udp.udp } } := by
    cases media with
    | bareIp ran => exact ⟨by rw [ran.interface], ran.sockets⟩
    | ethernet ran => exact ⟨ran.interface, ran.sockets⟩
  exact ⟨unit, ready, wire, header, packet, linkEvents, linkCrossed, event, age, write, {
    media := native, below, sources := sources.of_cache_eq sourceFields addressFields, interface, sockets
    udpHistory := sent }⟩

/-- What the step `start → final` that answered `.Retry` left, before any pull.
`unit` is the SEND UDP prepared and `answer` what IP or Link said to it. -/
structure PublicSourceRetryReturn (driver : device.Device D) (now : time.Instant) (isIp : Bool)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (pack : LinkBundlePack linkBase mtu E)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : Whole.Six) (ctor : Whole.State → Prop) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (history : PublicSourceHistory) (ll : List E) (lh : List PollLinkEv)
    (il : List IpNativeRoutedEv) (ih : List IpEv) (start final : State)
    (ready : fictionet_layer_udp.Udp UM U P Rows Addr)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) (answer : TransportRetryAnswer)
    (linkEvents : List E) (linkCrossed : List PollLinkEv) (ipEvents : List IpNativeRoutedEv)
    (ipCrossed : List IpEv) : Prop where
  calls : UdpRetryCalls (udpMemOf udp) start.ifaceState.stack.last_now
    start.sockets.udp.udp ready final.sockets.udp.udp unit answer
  crossed : TransportRetryCrossed isIp start.ifaceState.stack final.ifaceState.stack unit.requested answer
    linkCrossed ipCrossed
  /-- Link's and IP's histories gained exactly what crossed, and the next lower
  step may start here. TCP has the next turn. -/
  lower : ColdWildcardLowerReturn pack ipCfg e4 g4 g6 six ctor
    { start.ifaceState.stack with turn := .First } final.ifaceState.stack ll lh il ih
    linkEvents linkCrossed ipEvents ipCrossed
  cache : IpLast6FreshAtPollClock final.ifaceState.stack
  sources : StackUdpSourcesValid final.ifaceState.stack
  interface : final.ifaceState = { start.ifaceState with stack := final.ifaceState.stack }
  /-- The device was not asked. -/
  device : final.dev = start.dev ∧ LinkDeviceTransmitTrace driver now start.dev final.dev linkCrossed []
  /-- Only UDP's host was written. -/
  sockets : final.sockets = { start.sockets with
    udp := { start.sockets.udp with udp := final.sockets.udp.udp } }
  udpHistory : PublicSourceRetried udp c₀ facts₀ n start.ifaceState.stack.last_now history start.sockets
    final.sockets ready unit answer
  /-- The SEND error the next pull finds: the reason of a refusal, or none. -/
  owed : final.sockets.udp.udp.send_error = answer.owes
  /-- With no error owed, the heads that decide whether that pull is quiet. -/
  heads : ∀ token, answer = .later token →
    (UdpHeadsStay (udpMemOf udp) n final.sockets.udp.udp ↔
      ∀ i m, i.val < n.val → i ≠ ready.chosen →
        fictionet_layer_udp.Udp.first (udpMemOf udp) start.sockets.udp.udp i = ok (some m) →
        UdpHeadStays (udpMemOf udp) start.sockets.udp.udp m)

/-- Every native `udp_step` that answered `.Retry`, from a lower state at the poll
clock. -/
theorem publicSource_udp_step_retry_of_run (storage : UdpStorageLaws (udpMemOf udp))
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start : State} {ifaceOut : iface.InterfaceOf R MB} {devOut : D} {setOut : Sockets}
    {history : PublicSourceHistory} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv}
    {ih : List IpEv}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Retry, ifaceOut, devOut, setOut))
    (lower : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor start.ifaceState.stack ll lh il ih)
    (lowerReady : LowerStackReady start.ifaceState.stack)
    (cache : IpLast6FreshAtPollClock start.ifaceState.stack)
    (sources : StackUdpSourcesValid start.ifaceState.stack)
    (initial : history.OnRows udp c₀ facts₀ n start.sockets) :
    ∃ ready unit answer linkEvents linkCrossed ipEvents ipCrossed,
      PublicSourceRetryReturn driver now isIp udp pack ipCfg e4 g4 g6 six ctor c₀ facts₀ n history ll lh il ih
        start ⟨ifaceOut, devOut, setOut⟩ ready unit answer linkEvents linkCrossed ipEvents ipCrossed := by
  obtain ⟨unit, ready, answer, linkCrossed, ipCrossed, calls, crossed⟩ := udp_step_retry_crossed_of_run step
  obtain ⟨_, deviceKept, _, interface, _, _, turn, _, sockets, keepsReady, _⟩ :=
    udp_step_retry_frame_and_handoff_state isIp driver tcp udp step
  obtain ⟨linkEvents, ipEvents, reached⟩ := crossed.lower_return lower cache (keepsReady lowerReady)
  rw [turn] at reached
  obtain ⟨_, _, _, _, fresh, _⟩ := crossed.keeps_native_cache
  obtain ⟨sourceFields, addressFields⟩ := udp_step_keeps_cache step
  obtain ⟨retried, owed⟩ := publicSource_retried_of_calls storage sendFacts calls crossed initial
  refine ⟨ready, unit, answer, linkEvents, linkCrossed, ipEvents, ipCrossed, {
    calls, crossed, lower := reached, cache := fresh cache
    sources := sources.of_cache_eq sourceFields addressFields
    interface, device := ⟨deviceKept, ?_, crossed.no_device_frames⟩
    sockets, udpHistory := retried, owed, heads := fun token later => ?_ }⟩
  · rw [deviceKept]; exact .nil _
  · subst later
    obtain ⟨_, _, _, st⟩ := initial
    exact (udp_retry_later_headsStay_iff (udpRowsOkOfLawful storage.rows) st.body.count calls).2

#print axioms publicSource_udp_step_sent_of_run
#print axioms publicSource_udp_step_retry_of_run

end StackGlue.Poll
