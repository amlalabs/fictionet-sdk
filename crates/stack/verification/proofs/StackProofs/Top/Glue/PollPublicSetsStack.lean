import StackProofs.Acceptance.PublicCall
import StackProofs.Effect.InterfaceSettings

/-! # The settings that write the stack alone -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- These eight calls leave the interface's clock, context and mark. -/
theorem PublicCall.sets_stack {p : PublicProfile} {before after : p.State} (call : PublicCall p before after) :
    match call with
    | .joinGroup4 .. | .joinGroup6 .. | .leaveGroup4 .. | .leaveGroup6 .. | .setReceiveLimit ..
    | .setReassemblyTimeout .. | .setHardwareAddr .. | .learnNeighbour4 .. =>
      after.ifaceState = { before.ifaceState with stack := after.ifaceState.stack }
    | _ => True := by
  cases call with
  | joinGroup4 _ _ _ ran => obtain ⟨_, -, rfl⟩ := StackEffect.interface_join_group4_iff.mp ran; rfl
  | joinGroup6 _ _ _ ran => obtain ⟨_, -, rfl⟩ := StackEffect.interface_join_group6_iff.mp ran; rfl
  | leaveGroup4 _ _ _ ran => obtain ⟨_, -, rfl⟩ := StackEffect.interface_leave_group4_iff.mp ran; rfl
  | leaveGroup6 _ _ _ ran => obtain ⟨_, -, rfl⟩ := StackEffect.interface_leave_group6_iff.mp ran; rfl
  | setReceiveLimit _ _ ran => obtain ⟨_, -, rfl⟩ := StackEffect.interface_set_receive_limit_iff.mp ran; rfl
  | setReassemblyTimeout _ _ _ ran =>
    obtain ⟨_, -, rfl⟩ := StackEffect.interface_set_reassembly_timeout_iff.mp ran; rfl
  | setHardwareAddr _ _ _ ran => obtain ⟨_, -, rfl⟩ := StackEffect.interface_set_hardware_addr_iff.mp ran; rfl
  | learnNeighbour4 _ _ _ _ ran => obtain ⟨_, -, rfl⟩ := StackEffect.interface_learn_neighbour4_iff.mp ran; rfl
  | _ => trivial

end StackGlue.Poll
