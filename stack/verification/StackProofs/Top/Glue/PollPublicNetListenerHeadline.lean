import StackProofs.Top.Glue.PollPublicNetListenerEchoReuse
import StackProofs.Top.Glue.PollPublicTcpLifecycleClosed
import StackProofs.Top.Glue.PollPublicMixedLifecycle

/-! # Closed full-range (`68..65535`) and `1500`-byte standard owned `Net` listener handoff headlines

Wires the generated `accept` (`stack/src/sockets/listener.rs`), `NetListenerEchoReleaseReuseTrace`, and
`NetListenerMixedEchoReleaseReuseTrace` into the closed full-range four-layer
RFC headlines (`AdmittedClosedEmptySixFitOutcome` and
`AdmittedClosedMixedOutcome`) with zero protocol premises:
1. **Per-branch acceptance closure** (`closed_full_range_net_listener_accept_branch_{native_tx,exact_tx}`):
   lifts every run of the generated `accept` (each of its arms, `AcceptRun`) after
   any `PublicTcpSixFitSequence` prefix, preserving listener configuration
   `(local, options)` verbatim.
2. **Full echo + release + same-slot reuse closure**
   (`closed_full_range_net_listener_echo_release_reuse_{native_tx,exact_tx}` and
   `closed_full_range_net_listener_mixed_echo_release_reuse_{native_tx,exact_tx}`):
   simultaneously certifies:
   - exact echoed bytes `tr.hEcho.txSlice.val = tr.hEcho.rxBuf'.val.take tr.hEcho.rxCount.val`,
   - listener configuration preservation `(local, options)`,
   - immediate stale-handle rejection at release (`row_of = Err ()`, `status = Err ()`),
   - same-slot reuse freshness (`hReuse.row = hAccepted.row`, `hReuse.tag ≠ hAccepted.tag`,
     `hReuse ≠ hAccepted`, `row_of ... hReuse = Ok _`, and stale `hAccepted` still
     rejected by `row_of` and `status` after reuse), and
   - full four-layer configured RFC compliance (`AdmittedClosedEmptySixFitOutcome`
     or `AdmittedClosedMixedOutcome` with `UdpSocketTableInv`).
3. **Standard storage 18-combination matrices** (`&mut [T]` and `Vec<T>` × 3 media
   × 3 driver contracts) and **actual `1500`-byte standard owned constructor
   headlines** (`standard_owned_constructed_net_listener_echo_release_reuse_{eth_v6,bare_ip}`,
   zero constructor premises and zero protocol premises).

Note on Rust-wrapper boundary: `net/src/` is not Aeneas-translated into Lean;
every theorem below quantifies the actual translated `FictionetStack` calls
corresponding to `Net::listen_with`, the generated `accept` and `listen_fresh`,
`Net::tcp().recv/send/shutdown`, `Net::close`, and `Net::abort`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

section ClosedNetListenerHeadlines

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst

/-- Summary property witnessed on every completed
`NetListenerEchoReleaseReuseTrace` (TCP-only or mixed): preserves listener
configuration, exact echoed bytes, immediate stale-handle rejection on release,
and same-slot reuse freshness with post-reuse stale-handle rejection. -/
def NetListenerReuseReceipt
    (tcp : sockets.TcpMemory TM TE B G C O)
    (l0 l1 : sockets.listener.Listening) (stReleased stReused : State)
    (hAccepted hReuse : sockets.TcpHandle)
    (rxBuf' txSlice : Slice U8) (rxCount txCount : Usize) : Prop :=
  l1.«local» = l0.«local» ∧ l1.options = l0.options ∧
  0 < rxCount.val ∧ 0 < txCount.val ∧ txSlice.val = rxBuf'.val.take rxCount.val ∧
  sockets.tcp.TcpSockets.row_of tcp stReleased.sockets.tcp hAccepted = ok (.Err ()) ∧
  sockets.tcp.TcpSockets.status tcp stReleased.sockets.tcp hAccepted = ok (.Err ()) ∧
  hReuse.row = hAccepted.row ∧
  hReuse.tag ≠ hAccepted.tag ∧
  hReuse ≠ hAccepted ∧
  sockets.tcp.TcpSockets.row_of tcp stReused.sockets.tcp hReuse =
    ok (.Ok (UScalar.cast .Usize hReuse.row)) ∧
  sockets.tcp.TcpSockets.row_of tcp stReused.sockets.tcp hAccepted = ok (.Err ()) ∧
  sockets.tcp.TcpSockets.status tcp stReused.sockets.tcp hAccepted = ok (.Err ())

/-- Closed full-range (`68..65535`) per-arm `accept` headline
(native-TX driver): lifts any `PublicTcpSixFitSequence` prefix followed by any
run of the generated `accept` and a closing `InterfaceOf.poll` into
`AdmittedClosedEmptySixFitOutcome`, while preserving `(local, options)`. -/
theorem closed_full_range_net_listener_accept_branch_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {preAcc postAcc out : State}
    {l l' : sockets.listener.Listening}
    {accRes : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError}
    {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (udpLaws : UdpStorageLaws UdpMem)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (prefixSeq : PublicTcpSixFitSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ preAcc)
    (branch : sockets.listener.SocketSet.accept tcp udp preAcc.sockets l = ok (accRes, postAcc.sockets, l'))
    (same : postAcc.ifaceState = preAcc.ifaceState ∧ postAcc.dev = preAcc.dev)
    (returned : iface.InterfaceOf.poll driver tcp udp postAcc.ifaceState timestamp
      postAcc.dev postAcc.sockets = ok (answer, out.toTuple)) :
    l'.«local» = l.«local» ∧ l'.options = l.options ∧
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp postAcc out timestamp answer ∧
        GrantPollStepTrace driver tcp udp postAcc out timestamp) := by
  have ⟨hE, hO⟩ := accept_keeps_config branch
  have framed : preAcc.withSockets postAcc.sockets = postAcc := by
    obtain ⟨hIface, hDev⟩ := same
    cases preAcc; cases postAcc; simp_all
  have acceptSeq : PublicTcpSixFitSequence driver tcp udp s.cx.device_ip_mtu preAcc postAcc :=
    framed ▸ accept_tcpSixFit branch
  exact ⟨hE, hO, closed_full_range_tcp_lifecycle_then_poll_native_tx tcpLaws tcpEntriesLaw
    tcpBufInj udpLaws entries udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew
    (prefixSeq.append acceptSeq) returned⟩

/-- Closed full-range (`68..65535`) end-to-end TCP listener handoff → exact
echo → release → same-slot reuse headline (native-TX driver, zero protocol
premises). -/
theorem closed_full_range_net_listener_echo_release_reuse_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (udpLaws : UdpStorageLaws UdpMem)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (tr : NetListenerEchoReleaseReuseTrace driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ out) :
    NetListenerReuseReceipt tcp tr.listener0 tr.listener1 tr.stReleased tr.stReused
      tr.hAccepted tr.hReuse tr.hEcho.rxBuf' tr.hEcho.txSlice tr.hEcho.rxCount tr.hEcho.txCount ∧
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp tr.stPreFinal out tr.tFinal tr.ansFinal ∧
        GrantPollStepTrace driver tcp udp tr.stPreFinal out tr.tFinal) := by
  have ⟨hE, hO⟩ := accept_keeps_config tr.hAccept
  have ⟨hRelRow, hRelSt⟩ := tr.hRelease.invalidates_handle tcpEntriesLaw tr.hAccNz
  have ⟨hSameRow, hTagNe, hNe, hNewOk, hOldRowErr, hOldStErr⟩ :=
    tr.hReuseStep.fresh_and_stale_rejected tcpEntriesLaw
  exact ⟨⟨hE, hO, tr.hEcho.hRxPos, tr.hEcho.hTxPos, tr.hEcho.hEchoBytes,
    hRelRow, hRelSt, hSameRow, hTagNe, hNe, hNewOk, hOldRowErr, hOldStErr⟩,
    closed_full_range_tcp_lifecycle_then_poll_native_tx tcpLaws tcpEntriesLaw tcpBufInj
      udpLaws entries udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew
      tr.toPrefixSequence tr.hPollFinal⟩

/-- Closed full-range (`68..65535`) end-to-end TCP listener handoff → exact
echo → release → same-slot reuse headline (exact-TX driver: `LoopbackStorageSpec`
or `FixedLoopbackStorageSpec`). -/
theorem closed_full_range_net_listener_echo_release_reuse_exact_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (udpLaws : UdpStorageLaws UdpMem)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (tr : NetListenerEchoReleaseReuseTrace driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ out) :
    NetListenerReuseReceipt tcp tr.listener0 tr.listener1 tr.stReleased tr.stReused
      tr.hAccepted tr.hReuse tr.hEcho.rxBuf' tr.hEcho.txSlice tr.hEcho.rxCount tr.hEcho.txCount ∧
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollStepObservation driver tcp udp tr.stPreFinal out tr.tFinal tr.ansFinal ∧
        PollStepTrace driver tcp udp tr.stPreFinal out tr.tFinal) := by
  have ⟨hE, hO⟩ := accept_keeps_config tr.hAccept
  have ⟨hRelRow, hRelSt⟩ := tr.hRelease.invalidates_handle tcpEntriesLaw tr.hAccNz
  have ⟨hSameRow, hTagNe, hNe, hNewOk, hOldRowErr, hOldStErr⟩ :=
    tr.hReuseStep.fresh_and_stale_rejected tcpEntriesLaw
  exact ⟨⟨hE, hO, tr.hEcho.hRxPos, tr.hEcho.hTxPos, tr.hEcho.hEchoBytes,
    hRelRow, hRelSt, hSameRow, hTagNe, hNe, hNewOk, hOldRowErr, hOldStErr⟩,
    closed_full_range_tcp_lifecycle_then_poll_exact_tx tcpLaws tcpEntriesLaw tcpBufInj
      udpLaws entries udpAddresses exactTx ifaceNew startTcp installed onDevice startUdp sockNew
      tr.toPrefixSequence tr.hPollFinal⟩

/-- Closed full-range (`68..65535`) mixed TCP + UDP listener handoff → exact
echo → release → same-slot reuse headline (native-TX driver, allowing live UDP
rows `out.sockets.udp.count > 0` via `AdmittedClosedMixedOutcome`). -/
theorem closed_full_range_net_listener_mixed_echo_release_reuse_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (udpLaws : UdpStorageLaws UdpMem)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (tr : NetListenerMixedEchoReleaseReuseTrace driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ out) :
    NetListenerReuseReceipt tcp tr.listener0 tr.listener1 tr.stReleased tr.stReused
      tr.hAccepted tr.hReuse tr.hEcho.rxBuf' tr.hEcho.txSlice tr.hEcho.rxCount tr.hEcho.txCount ∧
    AdmittedClosedMixedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv udp sk.udp)
      (PublicGrantPollStepObservation driver tcp udp tr.stPreFinal out tr.tFinal tr.ansFinal ∧
        GrantPollStepTrace driver tcp udp tr.stPreFinal out tr.tFinal) := by
  have ⟨hE, hO⟩ := accept_keeps_config tr.hAccept
  have ⟨hRelRow, hRelSt⟩ := tr.hRelease.invalidates_handle tcpEntriesLaw tr.hAccNz
  have ⟨hSameRow, hTagNe, hNe, hNewOk, hOldRowErr, hOldStErr⟩ :=
    tr.hReuseStep.fresh_and_stale_rejected tcpEntriesLaw
  exact ⟨⟨hE, hO, tr.hEcho.hRxPos, tr.hEcho.hTxPos, tr.hEcho.hEchoBytes,
    hRelRow, hRelSt, hSameRow, hTagNe, hNe, hNewOk, hOldRowErr, hOldStErr⟩,
    closed_full_range_mixed_lifecycle_then_poll_native_tx tcpLaws tcpEntriesLaw tcpBufInj
      udpLaws entries udpAddresses ifaceNew startTcp installed onDevice startUdp sockNew
      tr.toPrefixSequence tr.hPollFinal⟩

end ClosedNetListenerHeadlines

/-! ### Actual `1500`-byte standard owned constructor and standard-storage headlines -/

section StandardOwnedAndStorageNetListener

variable {D : Type} {driver : device.Device D}

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

/-- Borrowed `&mut [T]` exact `State` equality when `listen_fresh` finds no free row
(a handover or an unarmed listener left without a row, using `borrowTcpEntries_sliceMutId`). -/
theorem borrowed_handoff_full_unarmed_state_eq
    (boot : fictionet_layer_udp.Bootstrap)
    {l : sockets.listener.Listening} {before after : AppBorrowState R0 MB0 D}
    {es : Slice sockets.TcpEntry}
    (hRef : borrowTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref
      before.sockets.tcp.entries = ok es)
    (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows borrowTcpSocketsMemory before.sockets.tcp = ok r →
      r.val ≤ U32.max)
    (hFull : sockets.listener.SocketSet.listen_fresh borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      before.sockets l.«local» l.options = ok (.Ok none, after.sockets))
    (same : after.ifaceState = before.ifaceState ∧ after.dev = before.dev) :
    after = before := by
  have hSocks := listen_fresh_full_eq borrowTcpEntriesLawful borrowTcpEntries_sliceMutId hRef hRowsLe hFull
  obtain ⟨hIface, hDev⟩ := same
  cases before; cases after; simp_all

/-- Owned `Vec<T>` exact `State` equality when `listen_fresh` finds no free row
(a handover or an unarmed listener left without a row, using `vecTcpEntries_sliceMutId`). -/
theorem vec_handoff_full_unarmed_state_eq
    (boot : fictionet_layer_udp.Bootstrap)
    {l : sockets.listener.Listening} {before after : AppVecState R0 MB0 D}
    {es : Slice sockets.TcpEntry}
    (hRef : vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref
      before.sockets.tcp.entries = ok es)
    (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows vecTcpSocketsMemory before.sockets.tcp = ok r →
      r.val ≤ U32.max)
    (hFull : sockets.listener.SocketSet.listen_fresh vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      before.sockets l.«local» l.options = ok (.Ok none, after.sockets))
    (same : after.ifaceState = before.ifaceState ∧ after.dev = before.dev) :
    after = before := by
  have hSocks := listen_fresh_full_eq vecTcpEntriesLawful vecTcpEntries_sliceMutId hRef hRowsLe hFull
  obtain ⟨hIface, hDev⟩ := same
  cases before; cases after; simp_all

/-- Actual `1500`-byte Ethernet (`1514`-byte frame) owned constructor + closed
`Net` listener handoff → exact echo → release → same-slot reuse headline: zero
constructor premises and zero protocol premises. -/
theorem standard_owned_constructed_net_listener_echo_release_reuse_eth_v6
    (driver : device.Device D) (dev : D) (loopback : Bool) (mac : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (now : time.Instant) (id : U32) (tcpKey udpKey : Std.Array U8 32#usize)
    (capabilities : driver.capabilities dev = ok ⟨.Ethernet, 1514#usize, loopback⟩)
    (valid : LinkEffect.isInvalidEthAddress .Ethernet mac = false) :
    ∃ (s : iface.InterfaceOf R0 MB0) (ss : AppVecSockets),
      iface.InterfaceOf.new R0 MB0 driver (some mac) sources ports ipv4Ids dev now = ok (some s, dev) ∧
      s.stack.link.medium = .Ethernet ∧
      s.cx.device_ip_mtu = 1500#u32 ∧
      StandardOwnedSocketStart id tcpKey udpKey s.cx.device_ip_mtu ss ∧
      ∀ {out : AppVecState R0 MB0 D}
        (tr : NetListenerEchoReleaseReuseTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          s.cx.device_ip_mtu ⟨s, dev, ss⟩ out),
        NetListenerReuseReceipt vecTcpSocketsMemory tr.listener0 tr.listener1 tr.stReleased
          tr.stReused tr.hAccepted tr.hReuse tr.hEcho.rxBuf' tr.hEcho.txSlice
          tr.hEcho.rxCount tr.hEcho.txCount ∧
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws TcpLayerTopStart.defaultConfig tcpKey none dev dev s ss out
          (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            tr.stPreFinal out tr.tFinal tr.ansFinal ∧
            GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
              tr.stPreFinal out tr.tFinal) := by
  obtain ⟨s, ss, made, hMed, mtu, ownedStart, hRun⟩ :=
    standard_owned_constructed_tcp_lifecycle_closed_eth_v6 driver dev loopback mac sources ports ipv4Ids
      now id tcpKey udpKey capabilities valid
  refine ⟨s, ss, made, hMed, mtu, ownedStart, fun tr => ?_⟩
  have ⟨hE, hO⟩ := accept_keeps_config tr.hAccept
  have ⟨hRelRow, hRelSt⟩ := tr.hRelease.invalidates_handle vecTcpEntriesLawful tr.hAccNz
  have ⟨hSameRow, hTagNe, hNe, hNewOk, hOldRowErr, hOldStErr⟩ :=
    tr.hReuseStep.fresh_and_stale_rejected vecTcpEntriesLawful
  exact ⟨⟨hE, hO, tr.hEcho.hRxPos, tr.hEcho.hTxPos, tr.hEcho.hEchoBytes,
    hRelRow, hRelSt, hSameRow, hTagNe, hNe, hNewOk, hOldRowErr, hOldStErr⟩,
    hRun tr.toPrefixSequence tr.hPollFinal⟩

/-- Actual `1500`-byte Bare IP owned constructor + closed `Net` listener handoff
→ exact echo → release → same-slot reuse headline: zero constructor premises
and zero protocol premises. -/
theorem standard_owned_constructed_net_listener_echo_release_reuse_bare_ip
    (driver : device.Device D) (dev : D) (loopback : Bool)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (now : time.Instant) (id : U32) (tcpKey udpKey : Std.Array U8 32#usize)
    (capabilities : driver.capabilities dev = ok ⟨.Ip, 1500#usize, loopback⟩) :
    ∃ (s : iface.InterfaceOf R0 MB0) (ss : AppVecSockets),
      iface.InterfaceOf.new R0 MB0 driver none sources ports ipv4Ids dev now = ok (some s, dev) ∧
      s.stack.link.medium = .Ip ∧
      s.cx.device_ip_mtu = 1500#u32 ∧
      StandardOwnedSocketStart id tcpKey udpKey s.cx.device_ip_mtu ss ∧
      ∀ {out : AppVecState R0 MB0 D}
        (tr : NetListenerEchoReleaseReuseTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          s.cx.device_ip_mtu ⟨s, dev, ss⟩ out),
        NetListenerReuseReceipt vecTcpSocketsMemory tr.listener0 tr.listener1 tr.stReleased
          tr.stReused tr.hAccepted tr.hReuse tr.hEcho.rxBuf' tr.hEcho.txSlice
          tr.hEcho.rxCount tr.hEcho.txCount ∧
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws TcpLayerTopStart.defaultConfig tcpKey none dev dev s ss out
          (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            tr.stPreFinal out tr.tFinal tr.ansFinal ∧
            GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
              tr.stPreFinal out tr.tFinal) := by
  obtain ⟨s, ss, made, hMed, mtu, ownedStart, hRun⟩ :=
    standard_owned_constructed_tcp_lifecycle_closed_bare_ip driver dev loopback sources ports ipv4Ids
      now id tcpKey udpKey capabilities
  refine ⟨s, ss, made, hMed, mtu, ownedStart, fun tr => ?_⟩
  have ⟨hE, hO⟩ := accept_keeps_config tr.hAccept
  have ⟨hRelRow, hRelSt⟩ := tr.hRelease.invalidates_handle vecTcpEntriesLawful tr.hAccNz
  have ⟨hSameRow, hTagNe, hNe, hNewOk, hOldRowErr, hOldStErr⟩ :=
    tr.hReuseStep.fresh_and_stale_rejected vecTcpEntriesLawful
  exact ⟨⟨hE, hO, tr.hEcho.hRxPos, tr.hEcho.hTxPos, tr.hEcho.hEchoBytes,
    hRelRow, hRelSt, hSameRow, hTagNe, hNe, hNewOk, hOldRowErr, hOldStErr⟩,
    hRun tr.toPrefixSequence tr.hPollFinal⟩

/-- Borrowed `&mut [T]` full-range (`68..1500` at standard arenas) closed `Net`
listener echo/release/reuse headline across all 3 media and all 3 driver
contracts (`native_tx`, `LoopbackStorageSpec`, `FixedLoopbackStorageSpec`). -/
theorem concrete_closed_net_listener_echo_reuse_borrowed_matrix
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R0 MB0 D}
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (tr : NetListenerEchoReleaseReuseTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ out) :
    NetListenerReuseReceipt borrowTcpSocketsMemory tr.listener0 tr.listener1 tr.stReleased
      tr.stReused tr.hAccepted tr.hReuse tr.hEcho.rxBuf' tr.hEcho.txSlice
      tr.hEcho.rxCount tr.hEcho.txCount ∧
    (s.stack.link.medium = .Ethernet → 1280 ≤ s.cx.device_ip_mtu.val →
      AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
        (PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          tr.stPreFinal out tr.tFinal tr.ansFinal ∧
          GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal tr.ansFinal ∧
            PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              tr.stPreFinal out tr.tFinal)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal tr.ansFinal ∧
            PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              tr.stPreFinal out tr.tFinal))) ∧
    (s.stack.link.medium = .Ethernet → s.cx.device_ip_mtu.val < 1280 →
      AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
        (PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          tr.stPreFinal out tr.tFinal tr.ansFinal ∧
          GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal tr.ansFinal ∧
            PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              tr.stPreFinal out tr.tFinal)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal tr.ansFinal ∧
            PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              tr.stPreFinal out tr.tFinal))) ∧
    (s.stack.link.medium = .Ip →
      AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
        (PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          tr.stPreFinal out tr.tFinal tr.ansFinal ∧
          GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal tr.ansFinal ∧
            PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              tr.stPreFinal out tr.tFinal)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal tr.ansFinal ∧
            PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              tr.stPreFinal out tr.tFinal))) := by
  have ⟨hE, hO⟩ := accept_keeps_config tr.hAccept
  have ⟨hRelRow, hRelSt⟩ := tr.hRelease.invalidates_handle borrowTcpEntriesLawful tr.hAccNz
  have ⟨hSameRow, hTagNe, hNe, hNewOk, hOldRowErr, hOldStErr⟩ :=
    tr.hReuseStep.fresh_and_stale_rejected borrowTcpEntriesLawful
  have hMat := concrete_closed_tcp_lifecycle_borrowed_matrix boot ifaceNew startTcp installed
    onDevice startUdp sockNew tr.toPrefixSequence tr.hPollFinal
  exact ⟨⟨hE, hO, tr.hEcho.hRxPos, tr.hEcho.hTxPos, tr.hEcho.hEchoBytes,
    hRelRow, hRelSt, hSameRow, hTagNe, hNe, hNewOk, hOldRowErr, hOldStErr⟩, hMat⟩

/-- Owned `Vec<T>` full-range (`68..1500` at standard arenas) closed `Net`
listener echo/release/reuse headline across all 3 media and all 3 driver
contracts (`native_tx`, `LoopbackStorageSpec`, `FixedLoopbackStorageSpec`). -/
theorem concrete_closed_net_listener_echo_reuse_vec_matrix
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R0 MB0 D}
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (tr : NetListenerEchoReleaseReuseTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ out) :
    NetListenerReuseReceipt vecTcpSocketsMemory tr.listener0 tr.listener1 tr.stReleased
      tr.stReused tr.hAccepted tr.hReuse tr.hEcho.rxBuf' tr.hEcho.txSlice
      tr.hEcho.rxCount tr.hEcho.txCount ∧
    (s.stack.link.medium = .Ethernet → 1280 ≤ s.cx.device_ip_mtu.val →
      AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
        (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          tr.stPreFinal out tr.tFinal tr.ansFinal ∧
          GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal tr.ansFinal ∧
            PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              tr.stPreFinal out tr.tFinal)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal tr.ansFinal ∧
            PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              tr.stPreFinal out tr.tFinal))) ∧
    (s.stack.link.medium = .Ethernet → s.cx.device_ip_mtu.val < 1280 →
      AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
        (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          tr.stPreFinal out tr.tFinal tr.ansFinal ∧
          GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal tr.ansFinal ∧
            PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              tr.stPreFinal out tr.tFinal)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal tr.ansFinal ∧
            PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              tr.stPreFinal out tr.tFinal))) ∧
    (s.stack.link.medium = .Ip →
      AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
        (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          tr.stPreFinal out tr.tFinal tr.ansFinal ∧
          GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal tr.ansFinal ∧
            PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              tr.stPreFinal out tr.tFinal)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            tr.stPreFinal out tr.tFinal tr.ansFinal ∧
            PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              tr.stPreFinal out tr.tFinal))) := by
  have ⟨hE, hO⟩ := accept_keeps_config tr.hAccept
  have ⟨hRelRow, hRelSt⟩ := tr.hRelease.invalidates_handle vecTcpEntriesLawful tr.hAccNz
  have ⟨hSameRow, hTagNe, hNe, hNewOk, hOldRowErr, hOldStErr⟩ :=
    tr.hReuseStep.fresh_and_stale_rejected vecTcpEntriesLawful
  have hMat := concrete_closed_tcp_lifecycle_vec_matrix boot ifaceNew startTcp installed
    onDevice startUdp sockNew tr.toPrefixSequence tr.hPollFinal
  exact ⟨⟨hE, hO, tr.hEcho.hRxPos, tr.hEcho.hTxPos, tr.hEcho.hEchoBytes,
    hRelRow, hRelSt, hSameRow, hTagNe, hNe, hNewOk, hOldRowErr, hOldStErr⟩, hMat⟩

end StandardOwnedAndStorageNetListener

#print axioms closed_full_range_net_listener_accept_branch_native_tx
#print axioms closed_full_range_net_listener_echo_release_reuse_native_tx
#print axioms closed_full_range_net_listener_echo_release_reuse_exact_tx
#print axioms closed_full_range_net_listener_mixed_echo_release_reuse_native_tx
#print axioms borrowed_handoff_full_unarmed_state_eq
#print axioms vec_handoff_full_unarmed_state_eq
#print axioms standard_owned_constructed_net_listener_echo_release_reuse_eth_v6
#print axioms standard_owned_constructed_net_listener_echo_release_reuse_bare_ip
#print axioms concrete_closed_net_listener_echo_reuse_borrowed_matrix
#print axioms concrete_closed_net_listener_echo_reuse_vec_matrix

end StackGlue.Poll
