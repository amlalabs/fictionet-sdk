import StackProofs.Top.Glue.PollPublicRoutedMixedRecorded
import StackProofs.Top.Glue.PollMultiPoll

/-! Recorded public call traces compose at a shared reached state. A trace
keeps every native call as data. Appending two traces keeps the middle state
(interface, device, sockets, clock and generation) and the joined layer
index there, and the ordered call records of the whole trace are those of
its two parts. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable (R MB) in
/-- One recorded native call with its own start and end states, its inputs,
its return and the native run that produced it. -/
inductive NativeCallRecord
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) : Type where
  | mixed {before after : State} (call : NativeRoutedMixedCall driver tcp udp deviceMtu before after)
  | tcpRead {at_ : State} (call : NativeTcpReadCall tcp at_.sockets.tcp)
  | setAddressing {before after : State} (addressing : iface.Addressing)
      (ran : iface.InterfaceOf.set_addressing before.ifaceState addressing = ok after.ifaceState)
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets)

/-- The ordered native calls of a recorded trace. -/
def NativeMixedDeferredCalls.records {deviceMtu : U32} {before after : State} :
    NativeMixedDeferredCalls driver tcp udp deviceMtu before after →
      List (NativeCallRecord R MB driver tcp udp deviceMtu)
  | .nil _ => []
  | .mixed call rest => .mixed call :: rest.records
  | .tcpRead (before := start) call rest => .tcpRead (at_ := start) call :: rest.records
  | .setAddressing addressing ran devEq sockEq rest =>
    .setAddressing addressing ran devEq sockEq :: rest.records

/-- The timestamp and returned answer of a recorded public poll. -/
def NativeCallRecord.poll? {deviceMtu : U32} :
    NativeCallRecord R MB driver tcp udp deviceMtu → Option (time.Instant × iface.PollResult)
  | .mixed (.poll timestamp answer _) => some (timestamp, answer)
  | _ => none

/-- The ordered timestamps and answers of the public polls in a trace. -/
def NativeMixedDeferredCalls.polls {deviceMtu : U32} {before after : State}
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after) :
    List (time.Instant × iface.PollResult) :=
  calls.records.filterMap NativeCallRecord.poll?

/-- A recorded public poll exposes the native receive, the actual egress loop,
the emitted frames written back to the device, the closing sweep and the
returned answer. Other calls carry no poll claim. -/
def NativeCallRecord.PollObserved {deviceMtu : U32} : NativeCallRecord R MB driver tcp udp deviceMtu → Prop
  | .mixed (before := before) (after := after) call =>
    match call with
    | .poll timestamp answer _ =>
      PublicGrantPollStepObservation driver tcp udp before after timestamp answer
    | _ => True
  | _ => True

theorem NativeMixedDeferredCalls.append_assoc {deviceMtu : U32} {s₀ s₁ s₂ s₃ : State}
    (a : NativeMixedDeferredCalls driver tcp udp deviceMtu s₀ s₁)
    (b : NativeMixedDeferredCalls driver tcp udp deviceMtu s₁ s₂)
    (c : NativeMixedDeferredCalls driver tcp udp deviceMtu s₂ s₃) :
    (a.append b).append c = a.append (b.append c) := by
  induction a with
  | nil => rfl
  | mixed call _ ih => exact congrArg (NativeMixedDeferredCalls.mixed call) (ih b)
  | tcpRead call _ ih => exact congrArg (NativeMixedDeferredCalls.tcpRead call) (ih b)
  | setAddressing addressing ran devEq sockEq _ ih =>
    exact congrArg (NativeMixedDeferredCalls.setAddressing addressing ran devEq sockEq) (ih b)

theorem NativeMixedDeferredCalls.records_append {deviceMtu : U32} {before middle after : State}
    (prefixCalls : NativeMixedDeferredCalls driver tcp udp deviceMtu before middle)
    (suffixCalls : NativeMixedDeferredCalls driver tcp udp deviceMtu middle after) :
    (prefixCalls.append suffixCalls).records = prefixCalls.records ++ suffixCalls.records := by
  induction prefixCalls with
  | nil => rfl
  | mixed call _ ih => simp only [NativeMixedDeferredCalls.append, records, ih, List.cons_append]
  | tcpRead call _ ih => simp only [NativeMixedDeferredCalls.append, records, ih, List.cons_append]
  | setAddressing addressing ran devEq sockEq _ ih =>
    simp only [NativeMixedDeferredCalls.append, records, ih, List.cons_append]

theorem NativeMixedDeferredCalls.polls_append {deviceMtu : U32} {before middle after : State}
    (prefixCalls : NativeMixedDeferredCalls driver tcp udp deviceMtu before middle)
    (suffixCalls : NativeMixedDeferredCalls driver tcp udp deviceMtu middle after) :
    (prefixCalls.append suffixCalls).polls = prefixCalls.polls ++ suffixCalls.polls := by
  simp only [polls, records_append, List.filterMap_append]

/-- Split the observations of an appended trace at the shared middle state. -/
theorem NativeMixedDeferredCalls.Observations.split {deviceMtu : U32} {before middle after : State}
    {prefixCalls : NativeMixedDeferredCalls driver tcp udp deviceMtu before middle}
    {suffixCalls : NativeMixedDeferredCalls driver tcp udp deviceMtu middle after}
    (obs : (prefixCalls.append suffixCalls).Observations) :
    prefixCalls.Observations ∧ suffixCalls.Observations := by
  induction prefixCalls with
  | nil => exact ⟨.nil _, obs⟩
  | mixed call _ ih =>
    cases obs with
    | mixed head tail => exact ⟨.mixed head (ih tail).1, (ih tail).2⟩
  | tcpRead call _ ih =>
    cases obs with
    | tcpRead tail => exact ⟨.tcpRead (ih tail).1, (ih tail).2⟩
  | setAddressing addressing ran devEq sockEq _ ih =>
    cases obs with
    | setAddressing head tail => exact ⟨.setAddressing head (ih tail).1, (ih tail).2⟩

/-- Every recorded public poll in every trace carries its native poll
observation, read off the recorded native run. -/
theorem NativeMixedDeferredCalls.pollsObserved {deviceMtu : U32} {before after : State}
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after) :
    ∀ record ∈ calls.records, record.PollObserved := by
  induction calls with
  | nil => intro record mem; cases mem
  | mixed call _ ih =>
    intro record mem
    rcases List.mem_cons.1 mem with rfl | mem
    · cases call with
      | poll timestamp answer ran => exact public_grant_poll_step_observation_iff.1 ran
      | _ => trivial
    · exact ih record mem
  | tcpRead call _ ih =>
    intro record mem
    rcases List.mem_cons.1 mem with rfl | mem
    · trivial
    · exact ih record mem
  | setAddressing addressing ran devEq sockEq _ ih =>
    intro record mem
    rcases List.mem_cons.1 mem with rfl | mem
    · trivial
    · exact ih record mem

/-- A native poll sequence is a recorded trace of polls with the same ordered
timestamps and answers. -/
theorem poll_sequence_recorded {deviceMtu : U32} {before after : State}
    {calls : List (time.Instant × iface.PollResult)}
    (seq : PollSequence driver tcp udp before calls after) :
    ∃ trace : NativeMixedDeferredCalls driver tcp udp deviceMtu before after, trace.polls = calls := by
  induction seq with
  | nil state => exact ⟨.nil state, rfl⟩
  | cons step _ ih =>
    obtain ⟨tail, polls⟩ := ih
    refine ⟨.mixed (.poll _ _ step) tail, ?_⟩
    simp only [NativeMixedDeferredCalls.polls, NativeMixedDeferredCalls.records, List.filterMap_cons,
      NativeCallRecord.poll?] at polls ⊢
    rw [polls]

/-- A recorded segment between two reached states: the native calls as data,
their observations and route provenance, and the live poll state with its
joined layer index at both ends. -/
structure JoinedHistorySegment
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) {Q A : Type} (api : Api Layers Q A)
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop) (initial : Layers)
    (before : State) (applied : iface.Addressing) (control : Control) (joined : Layers)
    (after : State) (appliedAfter : iface.Addressing) (controlAfter : Control) (joinedAfter : Layers) :
    Type where
  calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after
  observed : calls.Observations
  routes : AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied after appliedAfter
  startLive : PollLiveStateByRows tcp udp api live initial before.ifaceState before.sockets control joined
  endLive : PollLiveStateByRows tcp udp api live initial after.ifaceState after.sockets controlAfter joinedAfter

/-- Join two segments at the same reached state, route set and joined index. -/
def JoinedHistorySegment.append {deviceMtu : U32} {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop} {initial : Layers}
    {before middle after : State} {applied appliedMid appliedAfter : iface.Addressing}
    {control controlMid controlAfter : Control} {joined joinedMid joinedAfter : Layers}
    (first : JoinedHistorySegment driver tcp udp deviceMtu api live initial
      before applied control joined middle appliedMid controlMid joinedMid)
    (second : JoinedHistorySegment driver tcp udp deviceMtu api live initial
      middle appliedMid controlMid joinedMid after appliedAfter controlAfter joinedAfter) :
    JoinedHistorySegment driver tcp udp deviceMtu api live initial
      before applied control joined after appliedAfter controlAfter joinedAfter where
  calls := first.calls.append second.calls
  observed := first.observed.append second.observed
  routes := first.routes.append second.routes
  startLive := first.startLive
  endLive := second.endLive

/-- The appended segment keeps both call lists in order, and its middle state
is the end of the first and the start of the second, with one live state. -/
theorem JoinedHistorySegment.append_projections {deviceMtu : U32} {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop} {initial : Layers}
    {before middle after : State} {applied appliedMid appliedAfter : iface.Addressing}
    {control controlMid controlAfter : Control} {joined joinedMid joinedAfter : Layers}
    (first : JoinedHistorySegment driver tcp udp deviceMtu api live initial
      before applied control joined middle appliedMid controlMid joinedMid)
    (second : JoinedHistorySegment driver tcp udp deviceMtu api live initial
      middle appliedMid controlMid joinedMid after appliedAfter controlAfter joinedAfter) :
    (first.append second).calls = first.calls.append second.calls ∧
    (first.append second).calls.records = first.calls.records ++ second.calls.records ∧
    (first.append second).calls.polls = first.calls.polls ++ second.calls.polls ∧
    PollLiveStateByRows tcp udp api live initial middle.ifaceState middle.sockets controlMid joinedMid ∧
    (InstalledRoutesFrom before.ifaceState applied →
      InstalledRoutesFrom middle.ifaceState appliedMid ∧ InstalledRoutesFrom after.ifaceState appliedAfter) := by
  refine ⟨rfl, NativeMixedDeferredCalls.records_append _ _,
    NativeMixedDeferredCalls.polls_append _ _, first.endLive, fun installed => ?_⟩
  have mid := first.routes.keeps_routes_from installed
  exact ⟨mid, second.routes.keeps_routes_from mid⟩

section JoinedHistoryStaging

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List UdpPullHistoryItem → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Stage a recorded trace from a reached live state. The segment keeps the
caller's calls, each with its own native run, unchanged. -/
theorem joined_history_segment_of_recorded_calls
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial
      (some (fun s => Last6Fresh (liveRoutes6 s) s))}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄
      (fun sk => UdpSocketTableInv udp sk.udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    {before after : State} {ctrl : Control} {j : Layers} {applied : iface.Addressing}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial before.ifaceState before.sockets ctrl j)
    (installedBefore : InstalledRoutesFrom before.ifaceState applied)
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after) :
    ∃ (ctrlOut : Control) (final : Layers) (appliedAfter : iface.Addressing)
      (segment : JoinedHistorySegment driver tcp udp deviceMtu
        (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial before applied ctrl j after appliedAfter ctrlOut final),
      segment.calls = calls := by
  obtain ⟨ctrlOut, final, appliedAfter, observed, routes, _, endLive⟩ :=
    admitted_recorded_mixed_deferred_calls_at_reached_clock (applied := applied) tcpRows udpLaws
      tcpEntriesLaw tcpBufLw tcpBufInj tcpRingWf laws entries copyValid sizeBound ipHeaderBound
      linkMediumStable ipPayloadFits bareIpMtus ethCoherent stateInv installedBefore calls
  exact ⟨ctrlOut, final, appliedAfter, ⟨calls, observed, routes, stateInv, endLive⟩, rfl⟩

/-- Stage two recorded traces that meet at one reached state. The two
segments share that state, its route set and its joined index, and their
append is the caller's appended trace. -/
theorem joined_history_compose_at_middle
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial
      (some (fun s => Last6Fresh (liveRoutes6 s) s))}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄
      (fun sk => UdpSocketTableInv udp sk.udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    {before middle after : State} {ctrl : Control} {j : Layers} {applied : iface.Addressing}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial before.ifaceState before.sockets ctrl j)
    (installedBefore : InstalledRoutesFrom before.ifaceState applied)
    (prefixCalls : NativeMixedDeferredCalls driver tcp udp deviceMtu before middle)
    (suffixCalls : NativeMixedDeferredCalls driver tcp udp deviceMtu middle after) :
    ∃ (ctrlMid : Control) (joinedMid : Layers) (appliedMid : iface.Addressing)
      (ctrlOut : Control) (final : Layers) (appliedAfter : iface.Addressing)
      (first : JoinedHistorySegment driver tcp udp deviceMtu
        (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial before applied ctrl j middle appliedMid ctrlMid joinedMid)
      (second : JoinedHistorySegment driver tcp udp deviceMtu
        (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial middle appliedMid ctrlMid joinedMid after appliedAfter ctrlOut final),
      first.calls = prefixCalls ∧ second.calls = suffixCalls ∧
      (first.append second).calls = prefixCalls.append suffixCalls := by
  obtain ⟨ctrlMid, joinedMid, appliedMid, first, firstCalls⟩ :=
    joined_history_segment_of_recorded_calls tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj tcpRingWf
      laws entries copyValid sizeBound ipHeaderBound linkMediumStable ipPayloadFits bareIpMtus
      ethCoherent stateInv installedBefore prefixCalls
  obtain ⟨ctrlOut, final, appliedAfter, second, secondCalls⟩ :=
    joined_history_segment_of_recorded_calls tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj tcpRingWf
      laws entries copyValid sizeBound ipHeaderBound linkMediumStable ipPayloadFits bareIpMtus
      ethCoherent first.endLive (first.routes.keeps_routes_from installedBefore) suffixCalls
  refine ⟨ctrlMid, joinedMid, appliedMid, ctrlOut, final, appliedAfter, first, second,
    firstCalls, secondCalls, ?_⟩
  show first.calls.append second.calls = _
  rw [firstCalls, secondCalls]

end JoinedHistoryStaging

#print axioms NativeMixedDeferredCalls.append_assoc
#print axioms NativeMixedDeferredCalls.records_append
#print axioms NativeMixedDeferredCalls.polls_append
#print axioms NativeMixedDeferredCalls.Observations.split
#print axioms NativeMixedDeferredCalls.pollsObserved
#print axioms poll_sequence_recorded
#print axioms JoinedHistorySegment.append_projections
#print axioms joined_history_segment_of_recorded_calls
#print axioms joined_history_compose_at_middle

end StackGlue.Poll
