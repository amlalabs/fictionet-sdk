import StackProofs.Top.Glue.PollPublicNetOwnedTcpRefusal
import StackProofs.Top.Glue.PollPublicRoutedMixedRecorded

/-! Native call traces for refused TCP close and abort wrapper operations. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- The native trace of a refused owned TCP operation. Its shape distinguishes
the one exact translated removal or release from a wrapper-only refusal. -/
def NetOwnedTcpControl.RefusalCalls {deviceMtu : U32} {before after : State}
    (netId : U32) (op : NetOwnedTcpControl)
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after) : Prop :=
  match op, calls with
  | .close (.listener listener), .mixed (.remove_tcp h (.Err ()) _ _ _) (.nil _) =>
      listener.row = some h
  | .close (.listener listener), .nil _ =>
      listener.row = none ∧ netId ≠ listener.net
  | .close (.stream h), .mixed (.release_tcp h' (.Err ()) _ _ _) (.nil _) => h' = h
  | .abort h, .mixed (.remove_tcp h' (.Err ()) _ _ _) (.nil _) => h' = h
  | _, _ => False

/-- Record the exact translated call of a TCP refusal and retain the wrapper's
original returned socket and the full, unchanged runtime state. -/
theorem NetOwnedTcpRefusal.recorded_calls {deviceMtu netId : U32}
    {op : NetOwnedTcpControl} {before after : State} {result : NetOwnedTcpRefusalResult}
    (step : NetOwnedTcpRefusal tcp udp netId op before after result) :
    after = before ∧ result = .invalidHandle op.socket ∧
      ∃ calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after,
        op.RefusalCalls netId calls ∧ calls.Observations := by
  obtain ⟨same, returned⟩ := step.readback
  have sameIface := congrArg (·.ifaceState) same
  have sameDev := congrArg (·.dev) same
  have observation :
      after.ifaceState.stack = before.ifaceState.stack ∧
      after.ifaceState.cx.addressing = before.ifaceState.cx.addressing ∧
      after.ifaceState.changed = before.ifaceState.changed ∧ after.dev = before.dev := by
    rw [same]; exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨same, returned, ?_⟩
  cases step with
  | armedListener armed refused _ =>
    exact ⟨.mixed (.remove_tcp _ (.Err ()) refused sameIface sameDev) (.nil _),
      armed, .mixed observation (.nil _)⟩
  | foreignUnarmedListener unarmed foreign =>
    exact ⟨.nil _, ⟨unarmed, foreign⟩, .nil _⟩
  | streamRelease h refused _ =>
    exact ⟨.mixed (.release_tcp h (.Err ()) refused sameIface sameDev) (.nil _),
      rfl, .mixed observation (.nil _)⟩
  | streamAbort h refused _ =>
    exact ⟨.mixed (.remove_tcp h (.Err ()) refused sameIface sameDev) (.nil _),
      rfl, .mixed observation (.nil _)⟩

#print axioms NetOwnedTcpControl.RefusalCalls
#print axioms NetOwnedTcpRefusal.recorded_calls

end StackGlue.Poll
