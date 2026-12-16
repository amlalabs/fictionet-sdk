import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingNotice
import StackProofs.Top.Glue.PollEgressState

/-! # Native transport steps with the resolving history at every state

`ColdWildcardResolvingGuardedPath` lists the native calls inside a transport
turn in order. Each state on it has the whole-stack condition `ready` and a
resolving history that describes its own sockets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSockets" => sockets.tcp.TcpSockets TM TE B G C O

/-- `after` is `history` with more events at the end of each log. -/
def ColdWildcardResolvingHistory.Extends (history after : ColdWildcardResolvingHistory) : Prop :=
  ∃ (added : ColdWildcardEgressEvents) (lookupAdded : List ColdWildcardLookupEvent),
    after.base.events = history.base.events.append added ∧ after.log = history.log ++ lookupAdded

theorem ColdWildcardResolvingHistory.extends_self (history : ColdWildcardResolvingHistory) :
    history.Extends history :=
  ⟨.empty, [], (ColdWildcardEgressEvents.append_empty _).symm, (List.append_nil _).symm⟩

theorem ColdWildcardResolvingHistory.Extends.trans {history middle after : ColdWildcardResolvingHistory}
    (first : history.Extends middle) (next : middle.Extends after) : history.Extends after := by
  obtain ⟨added, lookupAdded, events, log⟩ := first
  obtain ⟨added', lookupAdded', events', log'⟩ := next
  exact ⟨added.append added', lookupAdded ++ lookupAdded',
    by rw [events', events, ColdWildcardEgressEvents.append_assoc], by rw [log', log, List.append_assoc]⟩

variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

theorem ColdWildcardResolvingHistory.reaches_iff {history : ColdWildcardResolvingHistory} {set : Sockets} :
    history.Reaches udp c₀ facts₀ n set ↔ ∃ after, after.At udp c₀ facts₀ n set ∧ history.Extends after :=
  ⟨fun ⟨after, added, log, at_, events⟩ => ⟨after, at_, added, log, events⟩,
   fun ⟨after, at_, added, log, events⟩ => ⟨after, added, log, at_, events⟩⟩

/-- The history reads the UDP sockets only. -/
theorem ColdWildcardResolvingHistory.At.of_udp_eq {history : ColdWildcardResolvingHistory} {before after : Sockets}
    (at_ : history.At udp c₀ facts₀ n before) (same_ : after.udp = before.udp) :
    history.At udp c₀ facts₀ n after := by
  unfold ColdWildcardResolvingHistory.At at *
  rw [same_]; exact at_

/-- The whole-stack condition and the extended history, at the same returned state. -/
def ColdWildcardResolvingHistory.ReachesGuarded (history : ColdWildcardResolvingHistory) (ready : State → Prop)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (out : State) : Prop :=
  ready out ∧ history.Reaches udp c₀ facts₀ n out.sockets

theorem coldWildcardResolvingGuarded_reach_then {ready : State → Prop}
    {history : ColdWildcardResolvingHistory} {middle out : State}
    (first : history.ReachesGuarded ready udp c₀ facts₀ n middle)
    (next : ∀ h : ColdWildcardResolvingHistory, ready middle → h.At udp c₀ facts₀ n middle.sockets →
      h.ReachesGuarded ready udp c₀ facts₀ n out) :
    history.ReachesGuarded ready udp c₀ facts₀ n out := by
  obtain ⟨middleReady, h, _, _, atMiddle, events, log⟩ := first
  obtain ⟨outReady, rest⟩ := next h middleReady atMiddle
  exact ⟨outReady, ColdWildcardResolvingHistory.reaches_trans events log rest⟩

/-- The native calls of a transport turn, in order, from `start` with `history`
to a later state with its own history. A TCP call leaves the history as it was.
A UDP step extends it. -/
inductive ColdWildcardResolvingGuardedPath
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (ready : State → Prop)
    (start : State) (history : ColdWildcardResolvingHistory) : State → ColdWildcardResolvingHistory → Prop where
  | here (atReady : ready start) (at_ : history.At udp c₀ facts₀ n start.sockets) :
      ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready start history start history
  | tcpStep {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets} {went : iface.Went}
      {h : ColdWildcardResolvingHistory}
      (before : ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready start history ⟨s, dev, set⟩ h)
      (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
      (atReady : ready ⟨s', dev', set'⟩) (at_ : h.At udp c₀ facts₀ n set') :
      ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready start history ⟨s', dev', set'⟩ h
  | udpStep {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets} {went : iface.Went}
      {h h' : ColdWildcardResolvingHistory}
      (before : ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready start history ⟨s, dev, set⟩ h)
      (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
      (atReady : ready ⟨s', dev', set'⟩) (at_ : h'.At udp c₀ facts₀ n set') (extend : h.Extends h') :
      ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready start history ⟨s', dev', set'⟩ h'
  | tcpWake {s : iface.InterfaceOf R MB} {dev : D} {set : Sockets} {wake : U64} {h : ColdWildcardResolvingHistory}
      (before : ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready start history ⟨s, dev, set⟩ h)
      (read : fictionet_layer_tcp.Tcp.single_row_idle_wake tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host = ok wake)
      (nonzero : wake ≠ 0#u64) (atReady : ready ⟨s, dev, { set with tcp := { set.tcp with due_at := wake } }⟩)
      (at_ : h.At udp c₀ facts₀ n { set with tcp := { set.tcp with due_at := wake } }) :
      ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready start history
        ⟨s, dev, { set with tcp := { set.tcp with due_at := wake } }⟩ h
  | tcpDone {s : iface.InterfaceOf R MB} {dev : D} {set : Sockets} {after : TcpSockets} {active : Bool}
      {h : ColdWildcardResolvingHistory}
      (before : ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready start history ⟨s, dev, set⟩ h)
      (done : sockets.tcp.TcpSockets.egress_done tcp set.tcp active = ok after)
      (atReady : ready ⟨s, dev, { set with tcp := after }⟩) (at_ : h.At udp c₀ facts₀ n { set with tcp := after }) :
      ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready start history
        ⟨s, dev, { set with tcp := after }⟩ h

variable {driver : device.Device D} {now : time.Instant} {tcp : sockets.TcpMemory TM TE B G C O}
variable {isIp : Bool} {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}

/-- What holds at the end of a path: the condition, the history at those
sockets, and how it grew. -/
theorem ColdWildcardResolvingGuardedPath.reached {start out : State} {history final : ColdWildcardResolvingHistory}
    (path : ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready start history out final) :
    ready out ∧ final.At udp c₀ facts₀ n out.sockets ∧ history.Extends final := by
  induction path with
  | here atReady at_ => exact ⟨atReady, at_, ColdWildcardResolvingHistory.extends_self _⟩
  | tcpStep _ _ atReady at_ ih | tcpWake _ _ _ atReady at_ ih | tcpDone _ _ atReady at_ ih =>
    exact ⟨atReady, at_, ih.2.2⟩
  | udpStep _ _ atReady at_ extend ih => exact ⟨atReady, at_, ih.2.2.trans extend⟩

theorem ColdWildcardResolvingGuardedPath.trans {start middle out : State}
    {history h final : ColdWildcardResolvingHistory}
    (first : ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready start history middle h)
    (rest : ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready middle h out final) :
    ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready start history out final := by
  induction rest with
  | here => exact first
  | tcpStep _ step atReady at_ ih => exact .tcpStep ih step atReady at_
  | udpStep _ step atReady at_ extend ih => exact .udpStep ih step atReady at_ extend
  | tcpWake _ read nonzero atReady at_ ih => exact .tcpWake ih read nonzero atReady at_
  | tcpDone _ done atReady at_ ih => exact .tcpDone ih done atReady at_

#print axioms ColdWildcardResolvingHistory.reaches_iff
#print axioms coldWildcardResolvingGuarded_reach_then
#print axioms ColdWildcardResolvingGuardedPath.reached
#print axioms ColdWildcardResolvingGuardedPath.trans

end StackGlue.Poll
