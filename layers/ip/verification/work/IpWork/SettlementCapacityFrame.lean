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
    | exact icmp.Icmp.front_fitting_size memoryMemoryInst _ _ _ _ _ _ (by assumption)
    | have hf := Host.tick_capacity_sizes memoryMemoryInst _ _ (by assumption)
      exact hf.1.trans (icmp.Icmp.front_fitting_size memoryMemoryInst _ _ _ _ _ _ (by assumption))

section
variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

theorem icmp.Icmp.front_fitting_loop_len_le
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (pmtu6 : Slice Pmtu6) (link : U32) (now expiry : U64)
    (out : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)) ×
      Ms × Mb × Usize × Usize × Usize × Usize) (cost : Nat)
    (run : (icmp.Icmp.front_fitting_loop mem self pmtu6 link now expiry).run = ok (out, cost)) :
    out.2.2.2.2.2.2.val ≤ self.len.val := by
  generalize hk : self.len.val = k
  induction k using Nat.strong_induction_on generalizing self cost with
  | _ k ih =>
    subst hk
    rw [icmp.Icmp.front_fitting_loop] at run
    split at run
    · rename_i h
      have hpos : 0 < self.len.val := by scalar_tac
      run_walk run
      all_goals
        first
        | rw [(Counted.run_pure_value_ok run).1]
        | have hlen := icmp.Icmp.pop_len_positive mem self _ _ hpos (by assumption)
          exact (ih _ (by omega) _ _ run rfl).trans (by omega)
    · rw [(Counted.run_pure_value_ok run).1]

theorem icmp.Icmp.front_fitting_len_le
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (pmtu6 : Slice Pmtu6) (link : U32) (clock : U64 × U64)
    (out : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)) ×
      icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cost : Nat)
    (run : (icmp.Icmp.front_fitting mem self pmtu6 link clock).run = ok (out, cost)) :
    out.2.len.val ≤ self.len.val := by
  rcases clock with ⟨now, expiry⟩
  unfold icmp.Icmp.front_fitting at run
  run_walk run
  rw [(Counted.run_pure_value_ok run).1]
  exact icmp.Icmp.front_fitting_loop_len_le mem self pmtu6 link now expiry _ _ (by assumption)

end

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
    | exact icmp.Icmp.front_fitting_len_le memoryMemoryInst _ _ _ _ _ _ (by assumption)
    | have hf := Host.tick_queue_len memoryMemoryInst _ _ (by assumption)
      rw [hf]
      exact icmp.Icmp.front_fitting_len_le memoryMemoryInst _ _ _ _ _ _ (by assumption)

end fictionet_layer_ip.Counted
