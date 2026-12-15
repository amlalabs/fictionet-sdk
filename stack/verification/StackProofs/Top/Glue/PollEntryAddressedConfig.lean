import StackProofs.Top.Glue.PollAddressedTransportReplay
import StackProofs.Top.Glue.PollEntryAcquireReplay
import StackProofs.Top.Glue.PollEntrySocketSyncReplay

/-! Entry replay under the same configuration and transport API as egress. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The native report, acquisition, socket sync and addressed transport calls. -/
abbrev openPollAddressedConfigApi
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) :=
  pollAddressedTransportApi (R := R) (MB := MB) tcp udp
    (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu))

theorem with_addressed_config_api {deviceMtu : U32} {before after : Layers}
    (run : PollReach tcp udp (openPollApi tcp udp deviceMtu) before after) :
    PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) before after :=
  with_addressed_transport_api run.withAcquireCalls.withSocketSyncCalls

/-- The entry report replay stays available after adding the native config calls. -/
theorem prefixReplay_with_addressed_config {initial : Layers} {deviceMtu : U32}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) :
    PrefixReplay tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial :=
  PrefixReplay.lift (fun {init} =>
    prefixReplay_with_addressed_pulls (initial := init) entries) with_addressed_config_api

/-- The exact acquisition and socket writes replay under the common poll API.
    A native route update supplies its own reached state. -/
theorem prefixOperations_of_addressed_config {initial : Layers} {deviceMtu : U32}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    (routes : ∀ (s : iface.InterfaceOf R MB) (s' : Stack R MB) (ss : Sockets)
      (control : Control) (joined : Layers),
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined →
      Related s ss control joined → live s ss control joined →
      Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
        s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, s') →
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
        (joinedView { s with changed := false, stack := s' } ss control) ∧
      s'.link.medium = s.stack.link.medium) :
    PrefixOperations tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial live where
  routesApplied := routes
  syncSocketsSlow _ _ _ _ _ prior related _ ran := by
    have reached := sync_sockets_slow_reaches_of_lift (deviceMtu := deviceMtu)
      (fun base => base.withAcquireCalls) Reach.start related ran
    exact prior.append (with_addressed_transport_api reached)
  setAcquiring4 _ _ _ _ _ _ prior related _ ran :=
    set_acquiring4_reaches_of_lift
      (fun step => with_addressed_transport_api step.withSocketSyncCalls) prior related ran

/-- A public poll can use the addressed API from the native entry through the closing sweep. -/
theorem public_poll_history_of_addressed_config
    {deviceMtu : U32} {initial joined : Layers} {rfc : Layers → Prop}
    {start out : State} {control : Control} {timestamp : time.Instant} {answer : iface.PollResult}
    (rows : RowsLawful TcpRows)
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop)
    (entry : PrefixConfigBridge tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial live)
    (inv : Input → Point → Prop)
    (entered : ∀ {input : Input} {control' : Control} {joined' : Layers},
      EgressEntryInv tcp udp live control input control' joined' →
      inv input ⟨input.state, control', joined'⟩)
    (egress : ∀ input tcpIdle, pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressQueueChoice tcp input.state input.udpEmpty tcpIdle →
      EgressHistorySpec driver input.now tcp udp input.isIp input.udpEmpty tcpIdle
        (openPollAddressedConfigApi tcp udp deviceMtu) initial (inv input))
    (related : Related start.ifaceState start.sockets control joined)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined)
    (lastNowLeMax : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clockMicros : facade.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (linkDue : start.ifaceState.stack.link_due.val =
      min start.ifaceState.stack.link.due.val start.ifaceState.stack.link.arp_due.val)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (startLive : live start.ifaceState start.sockets control joined)
    (closingRelated : ∀ (input : Input) (point : Point), inv input point →
      RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (headline : ∀ final, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial final →
      rfc final)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ input rx tx controlOut final,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
      input.received = !rx.isEmpty ∧
      TxDeviceTrace driver input.now input.state.dev tx out.dev ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧ rfc final := by
  refine public_poll_history_of_live_receipts live entry inv entered egress related prior lastNowLeMax
    clockMicros linkDue quiet startLive ?_ headline returned
  intro input point _ invariant reach sweep same
  obtain ⟨final, _, recordedSweep, kept, _⟩ := finish_egress_poll_reaches_with_lifted_calls rows
    with_addressed_config_api reach (closingRelated input point invariant) sweep same
  exact ⟨final, recordedSweep, kept⟩

#print axioms with_addressed_config_api
#print axioms prefixReplay_with_addressed_config
#print axioms prefixOperations_of_addressed_config
#print axioms public_poll_history_of_addressed_config

end StackGlue.Poll
