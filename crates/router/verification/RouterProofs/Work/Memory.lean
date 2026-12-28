import FictionetRouterCounted.memory_Slot_begin
import FictionetRouterCounted.memory_Slot_fill
import FictionetRouterCounted.memory_Slot_impl_octets
import FictionetRouterCounted.memory_Slot_octets_mut
import FictionetRouterCounted.memory_Slot_room
import FictionetRouterCounted.memory_Slot_set_flow
import CoreProofs.Lemmas.CountedBound

/-! # Work bounds for `memory::Slot`

Counted step bounds for slot setup, slicing, copying, and flow rewriting. -/

open Aeneas Aeneas.Std Result Counted fictionet_router

set_option autoImplicit false

namespace RouterProofs.Work.Memory

/-- Step bound for `Slot::begin`. -/
theorem slot_begin_work {MTU : Usize} (self : memory.Slot MTU) (origin : rules.Origin)
    (now : fictionet_stack.time.Instant) :
    Bounded (Counted.memory.Slot.begin self origin now)
      Counted.memory.Slot.begin.cost :=
  Counted.memory.Slot.begin.bounded self origin now

/-- Step bound for `Slot::octets`. -/
theorem slot_octets_work {MTU : Usize} (self : memory.Slot MTU) :
    Bounded (Counted.memory.Slot.impl.octets self)
      Counted.memory.Slot.impl.octets.cost :=
  Counted.memory.Slot.impl.octets.bounded self

/-- Step bound for `Slot::octets_mut`. -/
theorem slot_octets_mut_work {MTU : Usize} (self : memory.Slot MTU) :
    Bounded (Counted.memory.Slot.octets_mut self)
      Counted.memory.Slot.octets_mut.cost :=
  Counted.memory.Slot.octets_mut.bounded self

/-- Step bound for `Slot::room`. -/
theorem slot_room_work {MTU : Usize} (self : memory.Slot MTU) (len : Usize) :
    Bounded (Counted.memory.Slot.room self len)
      Counted.memory.Slot.room.cost :=
  Counted.memory.Slot.room.bounded self len

/-- Step bound for `Slot::fill`: linear in the number of octets copied. -/
theorem slot_fill_work {MTU : Usize} (self : memory.Slot MTU) (octets : Slice U8) :
    Bounded (Counted.memory.Slot.fill self octets) (2 + octets.length) := by
  unfold Counted.memory.Slot.fill
  refine Bounded.bind_tick_sub ?_ (by omega)
  apply Bounded.bind_lift
  intro p _
  rcases p with ⟨s, back⟩
  have copy := Bounded.costed (core.slice.Slice.copy_from_slice core.marker.CopyU8 s octets)
    (1 + octets.length)
  exact (Bounded.bind copy fun _ => Bounded.pure _).mono (by omega)

/-- Step bound for `Slot::set_flow`, parameterized by the bound on `flows::write`. -/
theorem slot_set_flow_work {MTU : Usize} (self : memory.Slot MTU) (flow : flows.Flow) {K : Nat}
    (hflow : ∀ s : Slice U8, s.length = self.len.val →
      Bounded (Counted.flows.write s flow) K)
    (hmut : ∀ s back c, (Counted.memory.Slot.octets_mut self).run = ok ((s, back), c) →
      s.length = self.len.val) :
    Bounded (Counted.memory.Slot.set_flow self flow)
      (1 + Counted.memory.Slot.octets_mut.cost + K) := by
  unfold Counted.memory.Slot.set_flow
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Counted.memory.Slot.octets_mut.bounded self) ?_ (by omega)
  intro p c run
  rcases p with ⟨s, back⟩
  have hlen := hmut s back c run
  exact (Bounded.bind (hflow s hlen) fun _ => Bounded.pure _).mono (by omega)

end RouterProofs.Work.Memory
