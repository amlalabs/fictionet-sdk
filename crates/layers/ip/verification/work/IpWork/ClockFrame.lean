import FictionetLayerIpCounted.Host_set_now
import CoreProofs.Lemmas.CountedBound

/-! # Size frame of the clock update

The clock update may change cached values, but preserves the table sizes
that the work bounds read. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Host.set_now_sizes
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
    s'.v6_len = self.v6_len ∧ s'.routes6_len = self.routes6_len := by
  unfold Host.set_now at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  try dsimp only at h
  split at h <;> simp only [Counted.c_pure_bind_value] at h
  all_goals
    split at h <;> rw [(Counted.run_pure_ok h).1] <;> exact ⟨rfl, rfl⟩

end fictionet_layer_ip.Counted
