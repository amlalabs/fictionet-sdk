import IpWork.AddrsValid
import IpWork.Loops.Build0
import IpWork.Loops.Build1
import IpWork.Loops.Build2
import IpWork.Loops.Build3

/-! # Composing the initialization work

Validation has its own bound. The four build loops use the supplied uniform
round costs, while initialization and configuration refresh use the supplied
call bounds. The resulting certificate is conditional on these leaf bounds. -/

open Aeneas Aeneas.Std Result Counted

namespace fictionet_layer_ip.Counted

theorem Ip.build_work_from_calls
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6) (config : Config) (limits : memory.Limits)
  (arenas : memory.Arenas M Clause0_Addresses4 Clause0_Addresses6
  Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6) (groups4 : Slice Std.U32)
  (groups6 : Slice Std.U128)
  (newCost refreshCost R0 R1 R2 R3 : Nat)
  (newWork : Bounded (Ip.new memoryMemoryInst config limits arenas) newCost)
  (refreshWork : ∀ ip, Bounded (Ip.configured memoryMemoryInst ip) refreshCost)
  (round0 : ∀ h x, Bounded (Host.add4 memoryMemoryInst h x) R0)
  (round1 : ∀ h x, Bounded (Host.add6 memoryMemoryInst h x) R1)
  (round2 : ∀ h x, Bounded (Host.join_group4 memoryMemoryInst h x) R2)
  (round3 : ∀ h x, Bounded (Host.join_group6 memoryMemoryInst h x) R3) :
    Bounded (Ip.build memoryMemoryInst config limits arenas addrs4 addrs6 groups4 groups6)
      (2 + memory.limits_valid.cost + addrs4.length * (2 + addrs4.length * 2) + addrs6.length +
        newCost + addrs4.length * (1 + R0) + addrs6.length * (1 + R1) +
        groups4.length * (1 + R2) + groups6.length * (1 + R3) + refreshCost) := by
  apply Bounded.mono
  · unfold Ip.build
    bound_walk
  · simp only [Slice.len_val, show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero,
      Nat.zero_max, Nat.max_zero, Nat.zero_add, Nat.add_zero]
    scalar_tac

end fictionet_layer_ip.Counted
