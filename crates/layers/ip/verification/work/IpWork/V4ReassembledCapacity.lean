import IpWork.MutableUnitFrame
import IpWork.ArenaOwnershipWork
import IpWork.RejoinWork
import IpWork.ReadV4
import IpWork.QueueRerouteCalls
import IpWork.V4DeliveryCapacity
import IpWork.SettlementCapacityFrame
import FictionetLayerIpCounted.v4_on_arrival_net_loop
import FictionetLayerIp.Groups.v4_reassembled
import FictionetLayerIpCounted.v4_reassembled

/-! # Work from the actual arena and host dimensions -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

noncomputable def v4.reassembledBound (n count size len v r g : Nat) : Nat :=
  100000 + 5000 * n + 2000 * size + 200 * v + 200 * r + 10 * count +
    v * (20 + 4 * v + 4 * r) +
    3 * (v * (40 + 4 * r + 2 * g + 2 * v) +
      (40 + 4 * r + 2 * g + 2 * v)) +
    2 * len * (3 + icmp.Icmp.place.cost + icmp.Icmp.on_path4.cost) +
    len * (1 + icmp.Icmp.first_bytes.cost + 100 + path_payload6.cost +
      icmp.Icmp.front.cost + icmp.Icmp.pop.cost)

/-- Making room for an Echo Reply when the ring is full. -/
theorem v4.echo_room_work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64) :
    Bounded (if self.icmp.len >= self.icmp.count then Host.settle_owed memoryMemoryInst self now else C.pure self)
      (100 + self.icmp.len.val * (1 + icmp.Icmp.first_bytes.cost + 100 + path_payload6.cost +
        icmp.Icmp.front.cost + icmp.Icmp.pop.cost)) := by
  bound_done_split

/-- It keeps the sizes the reply's work reads. -/
theorem v4.echo_room_sizes
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
    {s' : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
      Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
      Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6} {cost : Nat}
    (ran : (if self.icmp.len >= self.icmp.count then Host.settle_owed memoryMemoryInst self now
      else C.pure self).run = ok (s', cost)) :
    s'.icmp.size = self.icmp.size ∧ s'.v4_len = self.v4_len ∧ s'.routes4_len = self.routes4_len := by
  split at ran
  · have sizes := Host.settle_owed_capacity_sizes memoryMemoryInst _ _ ran
    exact ⟨sizes.1, sizes.2.1, sizes.2.2.1⟩
  · rw [(Counted.run_pure_ok ran).1]
    exact ⟨rfl, rfl, rfl⟩

theorem v4.reassembled_capacity_work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (ip : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64) («at» : Std.Usize) (N : Nat)
    (hRead : ∀ a bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N) :
    Bounded (v4.reassembled memoryMemoryInst ip now «at»)
      (v4.reassembledBound N ip.reasm.count.val ip.host.icmp.size.val ip.host.icmp.len.val
        ip.host.v4_len.val ip.host.routes4_len.val ip.host.groups4_len.val) := by
  have hMutView := reasm.Reassembly.unit_mut_capacity memoryMemoryInst ip.reasm «at» N
    (hMut ip.reasm.memory)
  have hReadView := fun r j => reasm.Reassembly.unit_capacity memoryMemoryInst r j N
    (hRead r.memory)
  have hHold := fun r j => reasm.Reassembly.hold_capacity_work memoryMemoryInst r j N hMut
  have hFree := fun r j => reasm.Reassembly.free.work memoryMemoryInst r j (hMut r.memory)
  have hRoom := v4.echo_room_work memoryMemoryInst ip.host now
  have hSizes := fun host c => @v4.echo_room_sizes _ _ _ _ _ _ _ _ _ _ _ memoryMemoryInst ip.host now host c
  unfold v4.reassembled
  generalize (if ip.host.icmp.len >= ip.host.icmp.count then Host.settle_owed memoryMemoryInst ip.host now
    else C.pure ip.host) = room at hRoom hSizes ⊢
  unfold v4.reassembledBound
  generalize ip.host.icmp.len.val * (1 + icmp.Icmp.first_bytes.cost + 100 + path_payload6.cost +
    icmp.Icmp.front.cost + icmp.Icmp.pop.cost) = roomWork at hRoom ⊢
  bound_walk_split
  bound_prep
  all_goals
    try
      have hf := reasm.Reassembly.unit_mut_back_count memoryMemoryInst ip.reasm «at» _ _ _ (by assumption)
      simp only [hf]
    simp only [Nat.mul_add]
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero,
      Nat.zero_max, Nat.max_zero] at *
    scalar_tac

end fictionet_layer_ip.Counted
