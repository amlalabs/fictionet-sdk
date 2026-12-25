import StackProofs.Top.Glue.PollPublicRoutedMixedRecorded

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- The recorded trace consists of polls and immediate configurations,
with the original empty-route condition on accepted configurations. -/
def NativeMixedDeferredCalls.IsEmptyRouteSequence {deviceMtu : U32} {before after : State}
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after) : Prop :=
  match calls with
  | .nil _ => True
  | .mixed (.configure addressing applied _ _ _) tail =>
    (applied = true → EmptyRouting addressing.routing) ∧ tail.IsEmptyRouteSequence
  | .mixed (.poll ..) tail => tail.IsEmptyRouteSequence
  | _ => False

theorem NativeMixedDeferredCalls.toEmptyRoutePublicSequence {deviceMtu : U32} {before after : State}
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after)
    (restricted : calls.IsEmptyRouteSequence) :
    EmptyRoutePublicSequence driver tcp udp before after := by
  induction calls with
  | nil state => exact .nil state
  | mixed call _ ih =>
    cases call <;> try exact False.elim restricted
    case configure addr applied ran devEq sockEq =>
      exact .cons (.configure addr applied restricted.1 ran devEq sockEq) (ih restricted.2)
    case poll timestamp answer ran =>
      exact .cons (.poll timestamp answer ran) (ih restricted)
  | tcpRead _ _ _ => exact False.elim restricted
  | setAddressing _ _ _ _ _ _ => exact False.elim restricted

theorem EmptyRoutePublicSequence.recorded_empty_route_calls {deviceMtu : U32} {start finish : State}
    (sequence : EmptyRoutePublicSequence driver tcp udp start finish) :
    ∃ calls : NativeMixedDeferredCalls driver tcp udp deviceMtu start finish, calls.IsEmptyRouteSequence := by
  induction sequence with
  | nil state => exact ⟨.nil state, trivial⟩
  | cons step _ tail =>
    obtain ⟨recordedTail, hTail⟩ := tail
    cases step with
    | configure addressing applied empty ran devEq socketsEq =>
      exact ⟨.mixed (.configure addressing applied ran devEq socketsEq) recordedTail, empty, hTail⟩
    | poll timestamp answer ran =>
      exact ⟨.mixed (.poll timestamp answer ran) recordedTail, hTail⟩

/-- The original empty-route sequence has a recording of the same native
configure and poll calls at the original endpoints. -/
theorem EmptyRoutePublicSequence.recorded_calls {deviceMtu : U32} {start finish : State}
    (sequence : EmptyRoutePublicSequence driver tcp udp start finish) :
    Nonempty (NativeMixedDeferredCalls driver tcp udp deviceMtu start finish) := by
  obtain ⟨calls, _⟩ := sequence.recorded_empty_route_calls
  exact ⟨calls⟩

#print axioms NativeMixedDeferredCalls.toEmptyRoutePublicSequence
#print axioms EmptyRoutePublicSequence.recorded_empty_route_calls
#print axioms EmptyRoutePublicSequence.recorded_calls
end StackGlue.Poll
