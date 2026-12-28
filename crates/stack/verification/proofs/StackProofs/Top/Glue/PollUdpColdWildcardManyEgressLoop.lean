import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollUdpColdWildcardArrivalShadow
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietOutcome
import UdpLayer.Top.PullSelect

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

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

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
