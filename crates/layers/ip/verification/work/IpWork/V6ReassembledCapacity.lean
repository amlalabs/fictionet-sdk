import IpWork.V6DeliveryReads
import IpWork.MutableUnitFrame
import IpWork.NestedWork
import IpWork.ArenaOwnershipWork
import IpWork.RejoinWork
import IpWork.DecodeProgress
import FictionetLayerIpCounted.reasm_Reassembly_unit_mut
import FictionetLayerIpCounted.v6_reassembled

/-! # Work of composed arena reads and ownership changes under actual capacities -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

noncomputable def v6.reassembledBound (n count size len v4 r4 g4 v r slots : Nat) : Nat :=
  200000 + 5000 * n + 10 * count + v6.nestedBound n count size v4 r4 g4 v r slots + 10 * fictionet_proto_ip.Counted.decodeInputBound n +
    10 * v6.reportBound size v r + roomForAnswerBound slots +
    len * icmp.Icmp.dropRound

theorem v6.reassembledBound_len_mono {n c size l l' v4 r4 g4 v r slots : Nat} (h : l ≤ l') :
    v6.reassembledBound n c size l v4 r4 g4 v r slots ≤ v6.reassembledBound n c size l' v4 r4 g4 v r slots := by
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
      ok (bytes, back) → bytes.length ≤ N)
    (fits : ip.host.icmp.len.val ≤ ip.host.icmp.count.val) :
    Bounded (v6.reassembled memoryMemoryInst ip now «at»)
      (v6.reassembledBound N ip.reasm.count.val ip.host.icmp.size.val ip.host.icmp.len.val
        ip.host.v4_len.val ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val ip.host.routes6_len.val
        ip.host.icmp.count.val) := by
  have hMutView := reasm.Reassembly.unit_mut_capacity memoryMemoryInst ip.reasm «at» N
    (hMut ip.reasm.memory)
  have hReadView := fun r j => reasm.Reassembly.unit_capacity memoryMemoryInst r j N
    (hRead r.memory)
  have hHold := fun r j => reasm.Reassembly.hold_capacity_work memoryMemoryInst r j N hMut
  have hFree := fun r j => reasm.Reassembly.free.work memoryMemoryInst r j (hMut r.memory)
  have hNested := fun r t j cast hd at_f =>
    v6.nested.work memoryMemoryInst { ip with reasm := r } t j cast hd at_f N hRead hMut fits
  have hEcho := v6.echo_whole_capacity_work memoryMemoryInst
  have hParameter := v6.parameter_capacity_work memoryMemoryInst
  have room := roomForAnswerBound_mono fits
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
    try simp only [v6.reassembledBound, v6.reportBound, Nat.mul_add]
    try simp only [Nat.max_zero] at *
    scalar_tac

theorem v6.reassembled_sizes {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    («at» : Usize) (a) (next : Usize) (out) (c : Nat)
    (h : (v6.reassembled mem ip now «at»).run = ok (((a, some next), out), c)) : TurnSizes ip out := by
  unfold v6.reassembled at h
  run_walk h
  all_goals
    have same := (Counted.run_pure_value_ok h).1
    simp only [Prod.mk.injEq, reduceCtorEq, and_false, false_and] at same
  obtain ⟨-, rfl⟩ := same
  have sizes := v6.nested_sizes mem _ _ _ _ _ _ _ _ (by assumption)
  have count := reasm.Reassembly.unit_mut_back_count mem _ _ _ _ _ (by assumption)
  exact ⟨sizes.count.trans (count _), sizes.size, by have := sizes.len; dsimp only at this; rwa [count] at this, sizes.v4,
    sizes.routes4, sizes.groups4, sizes.v6, sizes.routes6, sizes.queue⟩

end fictionet_layer_ip.Counted
