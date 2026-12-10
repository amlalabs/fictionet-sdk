import IpWork.QueueFrontCalls

/-! # Table length frames for work-bound composition -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Host.tick_capacity_sizes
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
    s'.icmp.size = self.icmp.size ∧ s'.v4_len = self.v4_len ∧
      s'.routes4_len = self.routes4_len ∧ s'.groups4_len = self.groups4_len ∧
      s'.v6_len = self.v6_len ∧ s'.routes6_len = self.routes6_len ∧
      s'.groups6_len = self.groups6_len := by
  unfold Host.tick at h
  run_walk h
  all_goals
    have eq := (Counted.run_pure_ok h).1
    cases eq
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end fictionet_layer_ip.Counted
