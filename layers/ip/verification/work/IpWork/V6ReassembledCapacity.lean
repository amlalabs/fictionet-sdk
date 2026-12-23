import IpWork.V6DeliveryReads
import IpWork.MutableUnitFrame
import IpWork.ArenaOwnershipWork
import IpWork.RejoinWork
import IpWork.DecodeProgress
import FictionetLayerIpCounted.reasm_Reassembly_unit_mut
import FictionetLayerIpCounted.v6_reassembled

/-! # Work of composed arena reads and ownership changes under actual capacities -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

noncomputable def v6.reassembledBound (n count size len v r : Nat) : Nat :=
  200000 + 5000 * n + 10 * count + 10 * fictionet_proto_ip.Counted.decodeInputBound n +
    10 * v6.reportBound size v r +
    len * (1 + icmp.Icmp.first_bytes.cost + 100 + path_payload6.cost +
      icmp.Icmp.front.cost + icmp.Icmp.pop.cost)

theorem v6.reassembledBound_len_mono {n c size l l' v r : Nat} (h : l ≤ l') :
    v6.reassembledBound n c size l v r ≤ v6.reassembledBound n c size l' v r := by
  unfold v6.reassembledBound
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem v6.reassembled_capacity_work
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
    Bounded (v6.reassembled memoryMemoryInst ip now «at»)
      (v6.reassembledBound N ip.reasm.count.val ip.host.icmp.size.val ip.host.icmp.len.val
        ip.host.v6_len.val ip.host.routes6_len.val) := by
  have hMutView := reasm.Reassembly.unit_mut_capacity memoryMemoryInst ip.reasm «at» N
    (hMut ip.reasm.memory)
  have hReadView := fun r j => reasm.Reassembly.unit_capacity memoryMemoryInst r j N
    (hRead r.memory)
  have hHold := fun r j => reasm.Reassembly.hold_capacity_work memoryMemoryInst r j N hMut
  have hFree := fun r j => reasm.Reassembly.free.work memoryMemoryInst r j (hMut r.memory)
  have hEcho := v6.echo_whole_capacity_work memoryMemoryInst
  have hParameter := v6.parameter_capacity_work memoryMemoryInst
  unfold v6.reassembled
  bound_walk_split
  bound_prep
  all_goals
    try
      have hu := hReadView _ _ _ _ (by assumption)
      have hd := fictionet_proto_ip.Counted.decodeInputBound_mono hu
    try
      have hf := reasm.Reassembly.unit_mut_back_count memoryMemoryInst ip.reasm «at» _ _ _ (by assumption)
      simp only [hf]
    simp only [v6.reassembledBound, v6.reportBound, Nat.mul_add]
    try cost_norm
    try simp only [Nat.max_zero] at *
    scalar_tac

end fictionet_layer_ip.Counted
