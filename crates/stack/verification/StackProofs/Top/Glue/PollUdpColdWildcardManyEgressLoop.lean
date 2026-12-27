import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedOutcome

/-! # Ordered indexed UDP evidence through native egress

The step laws apply to successful native round and retry-pull equations. The
final TCP sweep requires no UDP step laws. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- Ordered additions to the ordinary run, native pulls and wildcard events. -/
structure ColdWildcardEgressEvents where
  ordinary : List RetainedUdpEvent
  pulls : List UdpPullHistoryItem
  wildcards : List ColdWildcardEvent

def ColdWildcardEgressEvents.empty : ColdWildcardEgressEvents := ⟨[], [], []⟩

def ColdWildcardEgressEvents.append (left right : ColdWildcardEgressEvents) :
    ColdWildcardEgressEvents :=
  ⟨left.ordinary ++ right.ordinary, left.pulls ++ right.pulls,
    left.wildcards ++ right.wildcards⟩

@[simp] theorem ColdWildcardEgressEvents.append_empty (events : ColdWildcardEgressEvents) :
    events.append .empty = events := by
  cases events
  simp [append, empty]

theorem ColdWildcardEgressEvents.append_assoc (a b c : ColdWildcardEgressEvents) :
    (a.append b).append c = a.append (b.append c) := by
  cases a
  cases b
  cases c
  simp [append, List.append_assoc]

/-- The current tracker and refusal at a native state, with all three histories. -/
structure ColdWildcardEgressHistory where
  events : ColdWildcardEgressEvents
  tracked : List ColdWildcardTracked
  refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Resolution failure with a report already owed can reach the owing state.
The wildcard log is carried at both stages. Its additions are supplied by the
native step law, including steps that change between the two stages. -/
def ColdWildcardEgressHistory.At (history : ColdWildcardEgressHistory)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (set : Sockets) : Prop :=
  let mem := udp.fictionet_layer_udpmemoryMemoryInst
  set.udp.count = n ∧
    (ColdWildcardManyRel mem c₀ facts₀ n set.udp.udp history.events.ordinary
        history.events.pulls history.tracked history.refusal history.events.wildcards ∨
      ∃ q tagged, ColdWildcardManyOwingState mem c₀ facts₀ n set.udp.udp
        history.events.ordinary history.events.pulls q tagged history.tracked history.refusal)

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- An exact chronological extension at a returned socket set. -/
def ColdWildcardEgressHistory.Reaches (history : ColdWildcardEgressHistory)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (set : Sockets) : Prop :=
  ∃ (after : ColdWildcardEgressHistory) (added : ColdWildcardEgressEvents), after.At udp c₀ facts₀ n set ∧
    after.events = history.events.append added

theorem ColdWildcardEgressHistory.reaches_self {history : ColdWildcardEgressHistory}
    {set : Sockets} (initial : history.At udp c₀ facts₀ n set) :
    history.Reaches udp c₀ facts₀ n set :=
  ⟨history, .empty, initial, (ColdWildcardEgressEvents.append_empty _).symm⟩

/-- The only staged assumptions: each actual scheduler round and each resumed
UDP pre-pull give their own ordered UDP updates at their precise writeback. -/
structure ColdWildcardEgressStepLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) : Prop where
  round : ∀ tcpIdle {start : State} {marked : Bool} {result : EgressAdvance State}
    {history : ColdWildcardEgressHistory},
    egressRound isIp udpEmpty tcpIdle driver now tcp udp start marked = ok result →
    history.At udp c₀ facts₀ n start.sockets →
    match result with
    | .next next _ => history.Reaches udp c₀ facts₀ n next.sockets
    | .stop finish _ _ => history.Reaches udp c₀ facts₀ n finish.sockets
  pull : ∀ {start : State} {ready : Sockets} {history : ColdWildcardEgressHistory},
    udpPulled udp start = ok ready →
    history.At udp c₀ facts₀ n start.sockets →
    history.Reaches udp c₀ facts₀ n ready

/-- Native closing paths write back TCP only, including a touched TCP set with
a pending settling pass. -/
theorem coldWildcard_finish_egress_poll_udp {before after : Sockets} {swept : Bool}
    (finish : sockets.upper.SocketSet.finish_egress_poll tcp udp before = ok (swept, after)) :
    after.udp = before.udp := by
  unfold sockets.upper.SocketSet.finish_egress_poll at finish
  cases touched : before.tcp.touched with
  | false =>
    rw [touched, ite_eq_right Bool.false_ne_true] at finish
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj finish)
    rfl
  | true =>
    rw [touched, ite_eq_left rfl] at finish
    obtain ⟨⟨_, _, _⟩, _, finish⟩ := Library.bind_ok_inv finish
    simp only [Std.uncurry_apply_pair] at finish
    cases pending : before.tcp.pending with
    | false =>
      rw [pending, ite_eq_right Bool.false_ne_true] at finish
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj finish)
      rfl
    | true =>
      rw [pending, ite_eq_left rfl] at finish
      obtain ⟨⟨_, _⟩, _, finish⟩ := Library.bind_ok_inv finish
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj finish)
      rfl

#print axioms coldWildcard_finish_egress_poll_udp

end StackGlue.Poll
