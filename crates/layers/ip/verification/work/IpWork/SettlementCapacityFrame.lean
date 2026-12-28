import IpWork.TickCapacityFrame
import IpWork.SettlementFrame
import IpWork.QueueFrontSizeFrame
import IpWork.ClockCapacityFrame

/-! # Storage dimensions preserved during settlement -/

open Aeneas Aeneas.Std Result Counted

namespace fictionet_layer_ip.Counted

theorem Host.settle_owed_capacity_tables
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
    (h : (Host.settle_owed memoryMemoryInst self now).run = ok (s', cost)) :
    s'.v4_len = self.v4_len ∧
      s'.routes4_len = self.routes4_len ∧ s'.groups4_len = self.groups4_len ∧
      s'.v6_len = self.v6_len ∧ s'.routes6_len = self.routes6_len ∧
      s'.groups6_len = self.groups6_len := by
  unfold Host.settle_owed at h
  run_walk h
  all_goals
    rw [(Counted.run_pure_ok h).1]
    first
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | have hf := Host.tick_capacity_sizes memoryMemoryInst _ _ (by assumption)
      exact hf.2

theorem Host.settle_owed_capacity_sizes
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
    (h : (Host.settle_owed memoryMemoryInst self now).run = ok (s', cost)) :
    s'.icmp.size = self.icmp.size ∧ s'.v4_len = self.v4_len ∧
      s'.routes4_len = self.routes4_len ∧ s'.groups4_len = self.groups4_len ∧
      s'.v6_len = self.v6_len ∧ s'.routes6_len = self.routes6_len ∧
      s'.groups6_len = self.groups6_len := by
  refine ⟨?_, Host.settle_owed_capacity_tables memoryMemoryInst self now h⟩
  unfold Host.settle_owed at h
  run_walk h
  all_goals
    rw [(Counted.run_pure_ok h).1]
    first
    | exact (icmp.Icmp.drop_unfitting_frame memoryMemoryInst _ _ _ _ _ _ (by assumption)).2
    | have hf := Host.tick_capacity_sizes memoryMemoryInst _ _ (by assumption)
      exact hf.1.trans (icmp.Icmp.drop_unfitting_frame memoryMemoryInst _ _ _ _ _ _ (by assumption)).2

theorem Host.settle_owed_queue_len_le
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
    (h : (Host.settle_owed memoryMemoryInst self now).run = ok (s', cost)) :
    s'.icmp.len.val ≤ self.icmp.len.val := by
  unfold Host.settle_owed at h
  run_walk h
  all_goals
    rw [(Counted.run_pure_ok h).1]
    first
    | exact (icmp.Icmp.drop_unfitting_frame memoryMemoryInst _ _ _ _ _ _ (by assumption)).1
    | have hf := Host.tick_queue_len memoryMemoryInst _ _ (by assumption)
      rw [hf]
      exact (icmp.Icmp.drop_unfitting_frame memoryMemoryInst _ _ _ _ _ _ (by assumption)).1

end fictionet_layer_ip.Counted
