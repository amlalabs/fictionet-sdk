import StackProofs.Top.Glue.PollUdpColdWildcardPublicSequence
import StackProofs.Top.Glue.PollUdpColdWildcardManySync
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressPhases

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- The actual first public poll on the socket set returned by a finite
sequence of wildcard sends. The UDP sync and lower clock and route events
share the same reached interface. Its native continuation goes through
receive, pulls, egress, and the final public result on those very sockets. -/
theorem public_cold_udp_sends_first_poll
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    {start finish : State} {queued : UdpSocks}
    {calls : List (sockets.UdpHandle × Slice U8 × sockets.udp.UdpTo)}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    {ipLog : List IpNativeRoutedEv} {ipHistory : List IpLayerTop.IpEv}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (native : PublicColdUdpSendRun udp start.sockets.udp calls queued)
    (udpLive : RetainedUdpBundleRel (udpMemOf udp) c₀ facts₀ n start.sockets.udp.udp l h)
    (facts : LayerFactsOf c₀ facts₀)
    (cold : start.sockets.config_gen &&& ~~~9223372036854775808#u64 = 0#u64)
    (marked : StackConfigGenMarked start.ifaceState.stack.config_gen)
    (ip : IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor start.ifaceState.stack.ip ipLog ipHistory)
    (valid : StackUdpSourcesValid start.ifaceState.stack)
    (poll : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev
      { start.sockets with udp := queued } = ok (answer, finish.toTuple)) :
    let after := { start with sockets := { start.sockets with udp := queued } }
    ∃ observed eff timed cfg synced ipEvents pre post esPre esPost oldAddrs input mid changed swept,
      PublicColdUdpSendObservations udp start.sockets.udp calls queued observed ∧ observed.length = calls.length ∧
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) ∧
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg ∧
      IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor cfg.stack.ip (ipLog ++ ipEvents) ipHistory ∧
      iface.InterfaceOf.sync_sockets_slow tcp udp cfg (clockedSockets after.sockets timed.stack.last_now) = ok synced ∧
      ColdWildcardManySynced tcp udp cfg (clockedSockets after.sockets timed.stack.last_now) synced c₀ facts₀ n l h
        (observed.map fun item => ⟨item.1, item.2, .unchecked⟩) none
        (observed.map fun item => .enqueueUnchecked item.1 item.2) pre post esPre esPost oldAddrs ∧
      pollBeforeEgress driver tcp udp after timestamp = ok input ∧
      FirstSyncToEgress driver tcp udp cfg eff start.dev synced input ∧
      EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid input.received changed ∧
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, finish.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧
      mid.ifaceState = finish.ifaceState ∧ mid.dev = finish.dev := by
  intro after
  obtain ⟨observed, receipts, length, tracked⟩ := native.start_retained storage entries udpLive
  have count : (udpRowsOf udp).count after.sockets.udp.udp.rows = ok n := by
    obtain ⟨_, _, tracked⟩ := tracked
    exact tracked.body.count
  obtain ⟨eff, timed, cfg, synced, _, _, _, _, _, _, _, _, _, _, advance, routes, _,
    _, mismatch, needs, sync, _, _⟩ :=
    builder_first_poll_forces_sync_slow (ss := after.sockets) storage.rows cold marked count poll
  obtain ⟨sources, ipEvents, reached⟩ := ip.first_poll_sources valid advance routes
  have phases : ∀ tr ∈ observed.map (fun item => (⟨item.1, item.2, .unchecked⟩ : ColdWildcardTracked)),
      tr.phase = .unchecked ∨ tr.phase = .syncedHeld := by
    intro tr mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact Or.inl rfl
  obtain ⟨pre, post, esPre, esPost, oldAddrs, syncReceipt⟩ :=
    coldWildcardMany_sync_sockets_slow storage addresses facts.send_facts sources phases tracked sync
  obtain ⟨input, mid, changed, swept, actual, rest⟩ :=
    (public_poll_run_iff driver tcp udp after finish timestamp answer).mp poll
  have continuation :=
    pollBeforeEgress_after_first_sync driver tcp udp (start := after) advance routes mismatch needs sync actual
  exact ⟨observed, eff, timed, cfg, synced, ipEvents, pre, post, esPre, esPost, oldAddrs,
    input, mid, changed, swept, receipts, length, advance, routes, reached, sync, syncReceipt,
    actual, continuation, rest⟩

#print axioms public_cold_udp_sends_first_poll

end StackGlue.Poll
