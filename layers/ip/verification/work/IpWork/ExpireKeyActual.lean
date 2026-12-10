import IpWork.ExpiryActual
import IpWork.ExpiryQueueLengthFrame
import IpWork.ExpireKeyCapacity

/-! # Work and configured state frames for a single abstract maintenance scan -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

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
      ok (bytes, back) → bytes.length ≤ N) :
    Bounded (Ip.expire_key memoryMemoryInst self key now)
      (70 + N + 4 * self.reasm.count.val +
        maintenanceHostBound N self.host.icmp.size.val self.host.v4_len.val
          self.host.routes4_len.val self.host.groups4_len.val self.host.v6_len.val
          self.host.routes6_len.val) := by
  have hEnd := fun j => Ip.end_slot_actual_work memoryMemoryInst self j now N hRead hMut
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
      out.host.icmp.len.val ≤ self.host.icmp.len.val + 1 ∧
      out.host.v4_len = self.host.v4_len ∧ out.host.routes4_len = self.host.routes4_len ∧
      out.host.groups4_len = self.host.groups4_len ∧ out.host.v6_len = self.host.v6_len ∧
      out.host.routes6_len = self.host.routes6_len ∧ out.host.groups6_len = self.host.groups6_len := by
  unfold Ip.expire_key at h
  run_walk h
  all_goals
    first
    | have hc := Ip.end_slot_count memoryMemoryInst self _ now h
      have hs := Ip.end_slot_queue_size memoryMemoryInst self _ now h
      have hl := Ip.end_slot_queue_len_le memoryMemoryInst self _ now h
      obtain ⟨h4, h6, hr4, hr6, hg4, hg6⟩ :=
        Ip.end_slot_table_sizes memoryMemoryInst self _ now h
      exact ⟨hc, hs, hl, h4, hr4, hg4, h6, hr6, hg6⟩
    | rw [(Counted.run_pure_value_ok h).1]
      exact ⟨rfl, rfl, by omega, rfl, rfl, rfl, rfl, rfl, rfl⟩

end fictionet_layer_ip.Counted
