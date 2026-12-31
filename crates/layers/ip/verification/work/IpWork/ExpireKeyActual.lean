import IpWork.ExpiryActual
import IpWork.ExpiryQueueResult
import IpWork.ReassemblyScans
import FictionetLayerIpCounted.Ip_expire_key

/-! # Work and sizes of the expiry before a fragment is taken

`Ip::expire_key` ends the reassembly of the fragment's key, or scans the whole table when the key has none. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

/-- The work of ending one reassembly and of one scan that ends every expired one. -/
noncomputable def expiryBound (n count size v4 r4 g4 v6 r6 slots : Nat) : Nat :=
  maintenanceHostBound n size v4 r4 g4 v6 r6 +
  (1 + fictionet_core.Counted.layer.call_time.cost +
    count * (1 + reasm.Reassembly.expired.cost +
      (40 + n + count + maintenanceHostBound n size v4 r4 g4 v6 r6))) +
  (count + 1) * roomForAnswerBound slots

theorem Ip.expire_key_actual_work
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (key : reasm.Key)
  (now : Std.U64) (N : Nat)
    (hRead : ∀ a bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N)
    (fits : self.host.icmp.len.val ≤ self.host.icmp.count.val) :
    Bounded (Ip.expire_key memoryMemoryInst self key now)
      (70 + N + 4 * self.reasm.count.val +
        expiryBound N self.reasm.count.val self.host.icmp.size.val self.host.v4_len.val
          self.host.routes4_len.val self.host.groups4_len.val self.host.v6_len.val
          self.host.routes6_len.val self.host.icmp.count.val) := by
  have hEnd := fun j => Ip.end_slot_actual_work memoryMemoryInst self j now N (hRead _) (hMut _) fits
  have hAll := Ip.expire_actual_work memoryMemoryInst self now N (fun _ => True) (fun a _ => hRead a)
    (fun a _ => hMut a) (fun _ _ _ _ _ _ _ => trivial) trivial fits
  unfold expiryBound
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at hEnd hAll ⊢
  unfold Ip.expire_key
  bound_done_split

theorem Ip.expire_key_capacity_sizes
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (key : reasm.Key)
  (now : Std.U64) {out : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
    Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
    Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6} {cost : Nat}
    (h : (Ip.expire_key memoryMemoryInst self key now).run = ok (out, cost)) :
    out.reasm.count = self.reasm.count ∧
      out.host.icmp.size = self.host.icmp.size ∧
      out.host.icmp.len.val ≤ self.host.icmp.len.val + (self.reasm.count.val + 1) ∧
      out.host.v4_len = self.host.v4_len ∧ out.host.routes4_len = self.host.routes4_len ∧
      out.host.groups4_len = self.host.groups4_len ∧ out.host.v6_len = self.host.v6_len ∧
      out.host.routes6_len = self.host.routes6_len ∧ out.host.groups6_len = self.host.groups6_len := by
  unfold Ip.expire_key at h
  run_walk h
  all_goals
    first
    | have hk := Ip.end_slot_capacity_sizes memoryMemoryInst self _ now h
      obtain ⟨hc, hs, hl, hrest⟩ := hk
      exact ⟨hc, hs, by omega, hrest⟩
    | have hk := Ip.expire_capacity_sizes memoryMemoryInst self now h
      obtain ⟨hc, hs, hl, hrest⟩ := hk
      exact ⟨hc, hs, by omega, hrest⟩
    | rw [(Counted.run_pure_value_ok h).1]
      exact ⟨rfl, rfl, by omega, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Ip.expire_key_keeps_queue_capacity
    {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
    {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {self out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {key now cost}
    (run : (Ip.expire_key mem self key now).run = ok (out, cost))
    (fits : self.host.icmp.len.val ≤ self.host.icmp.count.val) :
    out.host.icmp.count = self.host.icmp.count ∧
      out.host.icmp.len.val ≤ self.host.icmp.count.val := by
  unfold Ip.expire_key at run
  run_walk run
  all_goals first
    | exact Ip.end_slot_keeps_queue_capacity fits run
    | exact Ip.expire_keeps_queue_capacity fits run
    | rw [(Counted.run_pure_value_ok run).1]
      exact ⟨rfl, fits⟩

end fictionet_layer_ip.Counted
