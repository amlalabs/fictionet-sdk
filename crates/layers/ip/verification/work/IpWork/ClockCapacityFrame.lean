import FictionetLayerIpCounted.Host_set_now
import IpWork.TickCapacityFrame
import FictionetLayerIpCounted.Host_path_mtu_clock

/-! # Size frame of the clock update

The clock update may change cached values, but preserves the table sizes
that the work bounds read. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Host.set_now_capacity_sizes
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
    (h : (Host.set_now memoryMemoryInst self now).run = ok (s', cost)) :
    s'.icmp.len = self.icmp.len ∧ s'.icmp.size = self.icmp.size ∧
      s'.v4_len = self.v4_len ∧ s'.routes4_len = self.routes4_len ∧
      s'.groups4_len = self.groups4_len ∧ s'.v6_len = self.v6_len ∧
      s'.routes6_len = self.routes6_len ∧ s'.groups6_len = self.groups6_len := by
  unfold Host.set_now at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  try dsimp only at h
  split at h <;> simp only [Counted.c_pure_bind_value] at h
  all_goals
    split at h <;> rw [(Counted.run_pure_ok h).1] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Host.tick_queue_len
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
    {t : U64}
    {s' : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
      Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
      Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6} {cost : Nat}
    (h : (Host.tick memoryMemoryInst self now).run = ok ((t, s'), cost)) :
    s'.icmp.len = self.icmp.len := by
  unfold Host.tick at h
  run_walk h
  all_goals
    have eq := (Counted.run_pure_ok h).1
    cases eq
    rfl

theorem Host.path_mtu_clock_capacity_sizes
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
    (h : (Host.path_mtu_clock memoryMemoryInst self now).run = ok (s', cost)) :
    s'.icmp.len = self.icmp.len ∧ s'.icmp.size = self.icmp.size ∧
      s'.v4_len = self.v4_len ∧ s'.routes4_len = self.routes4_len ∧
      s'.groups4_len = self.groups4_len ∧ s'.v6_len = self.v6_len ∧
      s'.routes6_len = self.routes6_len ∧ s'.groups6_len = self.groups6_len := by
  unfold Host.path_mtu_clock at h
  run_walk h
  all_goals rw [(Counted.run_pure_ok h).1]
  all_goals
    first
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | have hf := Host.tick_capacity_sizes memoryMemoryInst self now (by assumption)
      have hl := Host.tick_queue_len memoryMemoryInst self now (by assumption)
      exact ⟨hl, hf⟩

theorem Host.set_now_queue_count
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now cost}
    (run : (Host.set_now mem host now).run = ok (out, cost)) :
    out.icmp.count = host.icmp.count := by
  unfold Host.set_now at run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  dsimp only at run
  split at run <;> simp only [Counted.c_pure_bind_value] at run
  all_goals split at run <;> rw [(Counted.run_pure_ok run).1]


section
variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {cost : Nat}

theorem Host.path_mtu_clock_queue_count
    (run : (Host.path_mtu_clock mem host now).run = ok (out, cost)) :
    out.icmp.count = host.icmp.count := by
  unfold Host.path_mtu_clock at run
  run_walk run
  all_goals rw [(Counted.run_pure_ok run).1]
  all_goals
    have tick := (by assumption : (Host.tick mem host now).run = ok (_, _))
    unfold Host.tick at tick
    run_walk tick
    all_goals cases (Counted.run_pure_ok tick).1; rfl

end

end fictionet_layer_ip.Counted
