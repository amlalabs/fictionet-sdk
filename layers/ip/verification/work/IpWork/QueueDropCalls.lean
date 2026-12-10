import IpWork.Loops.MoveMessage
import IpWork.Loops.QueueDrop
import FictionetLayerIpCounted.Ip_unreachable

/-! # Work of queue storage compaction

The caller's memory interface supplies a uniform capacity bound for the
length fields read from message metadata. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem icmp.Icmp.move_message_capacity_work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : icmp.Icmp M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  («from» : Std.Usize) («to» : Std.Usize) (N : Nat)
    (hCap : ∀ q bytes, memoryMemoryInst.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q =
      ok bytes → ∀ j m, bytes.index_usize j = ok m → m.len.val ≤ N) :
    Bounded (icmp.Icmp.move_message memoryMemoryInst self «from» «to») (3 + 3 * N) := by
  unfold icmp.Icmp.move_message
  bound_walk_split
  bound_prep
  all_goals
    first
    | scalar_tac
    | have hLen := hCap self.queue _ (by assumption) _ _ (by assumption)
      scalar_tac

theorem icmp.Icmp.drop_to_capacity_work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : icmp.Icmp M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (hop : fictionet_core.addresses.Address) (N : Nat)
    (hCap : ∀ q bytes, memoryMemoryInst.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q =
      ok bytes → ∀ j m, bytes.index_usize j = ok m → m.len.val ≤ N) :
    Bounded (icmp.Icmp.drop_to memoryMemoryInst self hop) (1 + self.len.val * (2 + 2 * icmp.Icmp.place.cost + icmp.same_hop.cost + (3 + 3 * N))) := by
  have hMove : ∀ q src dst, Bounded (icmp.Icmp.move_message memoryMemoryInst q src dst) (3 + 3 * N) :=
    fun q src dst => icmp.Icmp.move_message_capacity_work memoryMemoryInst q src dst N hCap
  unfold icmp.Icmp.drop_to
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_sub (icmp.Icmp.drop_to_loop_rounds_le memoryMemoryInst self hop
      0#usize 0#usize (3 + 3 * N) hMove)
    · intro x c h
      bound_done
    · simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]
      omega
  · omega

theorem Ip.unreachable_capacity_work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (hop : fictionet_core.addresses.Address) (N : Nat)
    (hCap : ∀ q bytes, memoryMemoryInst.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q =
      ok bytes → ∀ j m, bytes.index_usize j = ok m → m.len.val ≤ N) :
    Bounded (Ip.unreachable memoryMemoryInst self hop) (20 + self.host.icmp.len.val * (2 + 2 * icmp.Icmp.place.cost + icmp.same_hop.cost + (3 + 3 * N))) := by
  have hDrop := icmp.Icmp.drop_to_capacity_work memoryMemoryInst self.host.icmp hop N hCap
  unfold Ip.unreachable
  bound_walk_split
  bound_prep
  all_goals
    try cost_norm
    scalar_tac

end fictionet_layer_ip.Counted
