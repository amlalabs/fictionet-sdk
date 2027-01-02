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

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

noncomputable def v6.reassembledBound (n count v4 r4 g4 v r slots : Nat) : Nat :=
  200000 + 5000 * n + 10 * count + v6.nestedBound n count v4 r4 g4 v r slots + 10 * fictionet_proto_ip.Counted.decodeInputBound n +
    10 * v6.reportBound v r + roomForAnswerBound slots

theorem v6.reassembled_capacity_work
  (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : Std.U64) («at» : Std.Usize) (N : Nat)
    (hRead : ∀ a bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N)
    (waits : icmp.Icmp.Waits mem ip.host.icmp) :
    Bounded (v6.reassembled mem ip now «at»)
      (v6.reassembledBound N ip.reasm.count.val
        ip.host.v4_len.val ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val ip.host.routes6_len.val
        ip.host.icmp.count.val) := by
  have hMutView := reasm.Reassembly.unit_mut_capacity mem ip.reasm «at» N
    (hMut ip.reasm.memory)
  have hReadView := fun r j => reasm.Reassembly.unit_capacity mem r j N
    (hRead r.memory)
  have hHold := fun r j => reasm.Reassembly.hold_capacity_work mem r j N hMut
  have hFree := fun r j => reasm.Reassembly.free.work mem r j (hMut r.memory)
  have hNested := fun r t j cast hd at_f =>
    v6.nested.work mem { ip with reasm := r } t j cast hd at_f N hRead hMut waits
  have hEcho := v6.echo_whole_work waits
  have hParameter := v6.parameter_capacity_work waits
  have room := roomForAnswerBound_mono waits.fits
  unfold v6.reassembled
  bound_walk_split
  bound_prep
  all_goals
    try
      have hu := hReadView _ _ _ _ (by assumption)
      have hd := fictionet_proto_ip.Counted.decodeInputBound_mono hu
    try
      have hf := reasm.Reassembly.unit_mut_back_count mem ip.reasm «at» _ _ _ (by assumption)
      simp only [hf]
    try simp only [v6.reassembledBound, v6.reportBound, Nat.mul_add]
    try simp only [Nat.max_zero] at *
    scalar_tac

theorem v6.reassembled_kept {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {at_ next : Usize} {arrival} {out} {cost : Nat}
    (run : (v6.reassembled mem ip now at_).run = ok (((arrival, some next), out), cost)) :
    IpKept mem (ip.reasm.count.val + 1) ip out := by
  unfold v6.reassembled at run
  run_walk run
  all_goals
    have same := (Counted.run_pure_value_ok run).1
    simp only [Prod.mk.injEq, reduceCtorEq, and_false, false_and] at same
  obtain ⟨-, rfl⟩ := same
  obtain ⟨slots, host⟩ := v6.nested_kept mem (by assumption)
  have count := reasm.Reassembly.unit_mut_back_count mem _ _ _ _ _ (by assumption)
  dsimp only at slots host
  rw [count] at slots host
  exact ⟨slots, host⟩

end fictionet_layer_ip.Counted
