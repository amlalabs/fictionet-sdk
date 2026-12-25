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

#print axioms NativeMixedDeferredCalls.records_append
#print axioms NativeMixedDeferredCalls.polls_append
#print axioms NativeMixedDeferredCalls.Observations.split
#print axioms poll_sequence_recorded
#print axioms JoinedHistorySegment.append_projections
end StackGlue.Poll
