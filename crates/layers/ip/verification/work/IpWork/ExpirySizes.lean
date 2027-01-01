import IpWork.ExpiryTableFrame
import IpWork.ExpiryQueueFrame
import IpWork.ExpiryQueueLengthFrame

/-! # Sizes kept by the scan that ends the expired reassemblies

Ending a reassembly keeps every size but the length of the ICMP queue, which grows by at most one report. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Ip.end_slot_capacity_sizes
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (at' : Std.Usize)
  (now : Std.U64) {out : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
    Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
    Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6} {cost : Nat}
    (h : (Ip.end_slot memoryMemoryInst self at' now).run = ok (out, cost)) :
    out.reasm.count = self.reasm.count ∧
      out.host.icmp.size = self.host.icmp.size ∧
      out.host.icmp.len.val ≤ self.host.icmp.len.val + 1 ∧
      out.host.v4_len = self.host.v4_len ∧ out.host.routes4_len = self.host.routes4_len ∧
      out.host.groups4_len = self.host.groups4_len ∧ out.host.v6_len = self.host.v6_len ∧
      out.host.routes6_len = self.host.routes6_len ∧ out.host.groups6_len = self.host.groups6_len := by
  obtain ⟨h4, h6, hr4, hr6, hg4, hg6⟩ := Ip.end_slot_table_sizes memoryMemoryInst self _ now h
  exact ⟨Ip.end_slot_count memoryMemoryInst self _ now h,
    Ip.end_slot_queue_size memoryMemoryInst self _ now h,
    Ip.end_slot_queue_len_le memoryMemoryInst self _ now h, h4, hr4, hg4, h6, hr6, hg6⟩

theorem Ip.expire_loop_capacity_sizes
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (j : Std.Usize) {host : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
    Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
    Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6} {bytes : Clause0_Reassembly}
  {slots : Clause0_Slots} {count : Std.Usize}
  {rest : Std.Usize × Std.Usize × Std.U64 × Std.U64 × (Option (fictionet_core.addresses.Address ×
    fictionet_core.layer.Retry)) × Std.U128} {cost : Nat}
    (h : (Ip.expire_loop memoryMemoryInst self now j).run =
      ok ((host, bytes, slots, count, rest), cost)) :
    count = self.reasm.count ∧
      host.icmp.size = self.host.icmp.size ∧
      host.icmp.len.val ≤ self.host.icmp.len.val + (self.reasm.count.val - j.val) ∧
      host.v4_len = self.host.v4_len ∧ host.routes4_len = self.host.routes4_len ∧
      host.groups4_len = self.host.groups4_len ∧ host.v6_len = self.host.v6_len ∧
      host.routes6_len = self.host.routes6_len ∧ host.groups6_len = self.host.groups6_len := by
  generalize hk : self.reasm.count.val - j.val = k
  induction k using Nat.strong_induction_on generalizing self j cost with
  | _ k ih =>
    subst hk
    rw [Ip.expire_loop] at h
    split at h
    · rename_i hj
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j self.reasm.count (by scalar_tac)
      obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
      obtain ⟨due, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
      obtain ⟨mid, _, _, hMid, h, -⟩ := Counted.run_bind_inv_explicit h
      obtain ⟨at1, _, _, hAt, h, -⟩ := Counted.run_bind_inv_explicit h
      have hAt1 := Counted.run_lift_ok hAt
      rw [hnxt, Result.ok.injEq] at hAt1
      subst hAt1
      have hStep : mid.reasm.count = self.reasm.count ∧
      mid.host.icmp.size = self.host.icmp.size ∧
      mid.host.icmp.len.val ≤ self.host.icmp.len.val + 1 ∧
      mid.host.v4_len = self.host.v4_len ∧ mid.host.routes4_len = self.host.routes4_len ∧
      mid.host.groups4_len = self.host.groups4_len ∧ mid.host.v6_len = self.host.v6_len ∧
      mid.host.routes6_len = self.host.routes6_len ∧ mid.host.groups6_len = self.host.groups6_len := by
        split at hMid
        · exact Ip.end_slot_capacity_sizes memoryMemoryInst self j now hMid
        · rw [(Counted.run_pure_value_ok hMid).1]
          exact ⟨rfl, rfl, by omega, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨c1, s1, l1, a1, b1, d1, e1, f1, g1⟩ := hStep
      obtain ⟨c2, s2, l2, a2, b2, d2, e2, f2, g2⟩ :=
        ih (mid.reasm.count.val - nxt.val) (by rw [c1]; scalar_tac) mid nxt h rfl
      exact ⟨c2.trans c1, s2.trans s1, by rw [c1] at l2; scalar_tac, a2.trans a1, b2.trans b1,
        d2.trans d1, e2.trans e1, f2.trans f1, g2.trans g1⟩
    · have hv := (Counted.run_pure_value_ok h).1
      simp only [Prod.mk.injEq] at hv
      obtain ⟨rfl, -, -, rfl, -⟩ := hv
      exact ⟨rfl, rfl, by omega, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Ip.expire_capacity_sizes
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  {out : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
    Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
    Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6} {cost : Nat}
    (h : (Ip.expire memoryMemoryInst self now).run = ok (out, cost)) :
    out.reasm.count = self.reasm.count ∧
      out.host.icmp.size = self.host.icmp.size ∧
      out.host.icmp.len.val ≤ self.host.icmp.len.val + self.reasm.count.val ∧
      out.host.v4_len = self.host.v4_len ∧ out.host.routes4_len = self.host.routes4_len ∧
      out.host.groups4_len = self.host.groups4_len ∧ out.host.v6_len = self.host.v6_len ∧
      out.host.routes6_len = self.host.routes6_len ∧ out.host.groups6_len = self.host.groups6_len := by
  unfold Ip.expire at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨t, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨⟨host, bytes, slots, count, rest⟩, _, _, hLoop, h, -⟩ := Counted.run_bind_inv_explicit h
  have hs := Ip.expire_loop_capacity_sizes memoryMemoryInst self t 0#usize hLoop
  rw [(Counted.run_pure_value_ok h).1]
  exact hs

end fictionet_layer_ip.Counted
