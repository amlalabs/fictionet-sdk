import FictionetRouter
import RouterAcceptance.Native

/-! # What a program gives a router does what the theorems ask of it

An array and a `Vec` are containers that keep what is put in them, a program without a rule answers every question,
and a wire that hands back what is sent on it is a device whose calls return. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterAccept

theorem array_keeps (T : Type) (n : Usize) : Keeps (Array.Insts.Fictionet_routerRoomRoom T n) (·.val) where
  all c := ⟨_, rfl, by simp⟩
  change c := ⟨_, _, rfl, by simp, fun _ same => by simp_all [Array.from_slice]⟩

theorem vec_keeps (T : Type) : Keeps (alloc.vec.Vec.Insts.Fictionet_routerRoomRoom T) (·.val) where
  all c := ⟨_, rfl, by simp [alloc.vec.Vec.deref]⟩
  change c := ⟨_, _, rfl, rfl, fun _ _ => rfl⟩

/-- The rule of a program that has none. -/
theorem no_rule_replies : Replying Tuple.Insts.Fictionet_routerRulesRule where
  received _ _ := ⟨_, rfl⟩
  routed _ _ _ := ⟨_, rfl⟩

/-- A wire that hands back what is sent on it. It holds one frame. -/
def wire (facts : fictionet_stack.device.DeviceCapabilities) : fictionet_stack.device.Device (Option (Slice U8)) where
  capabilities _ := ok facts
  receive frame _ := ok (frame, frame)
  release _ := ok none
  transmit _ _ len := ok (some (Array.repeat len 0#u8).to_slice, id)
  send frame := ok frame

theorem wire_works (facts : fictionet_stack.device.DeviceCapabilities) : Working (wire facts) where
  capabilities _ := ⟨_, rfl⟩
  receive _ _ := ⟨_, rfl⟩
  release _ := ⟨_, rfl⟩
  transmit _ _ _ := ⟨_, rfl⟩
  send _ := ⟨_, rfl⟩

end RouterAccept
