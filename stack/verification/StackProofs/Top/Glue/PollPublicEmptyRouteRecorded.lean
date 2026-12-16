import StackProofs.Top.Glue.PollPublicRoutedMixedRecorded

open Aeneas.Std fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- The original empty-route sequence has a recording of the same native
configure and poll calls at the original endpoints. -/
theorem EmptyRoutePublicSequence.recorded_calls {deviceMtu : U32} {start finish : State}
    (sequence : EmptyRoutePublicSequence driver tcp udp start finish) :
    Nonempty (NativeMixedDeferredCalls driver tcp udp deviceMtu start finish) := by
  induction sequence with
  | nil state => exact ⟨.nil state⟩
  | cons step _ tail =>
    obtain ⟨recordedTail⟩ := tail
    cases step with
    | configure addressing applied _ ran devEq socketsEq =>
      exact ⟨.mixed (.configure addressing applied ran devEq socketsEq) recordedTail⟩
    | poll timestamp answer ran =>
      exact ⟨.mixed (.poll timestamp answer ran) recordedTail⟩

#print axioms EmptyRoutePublicSequence.recorded_calls

end StackGlue.Poll
