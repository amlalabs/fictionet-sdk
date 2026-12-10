import IpWork.Loops.Expiry

/-! # Count preservation of storage maintenance calls -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem reasm.Reassembly.recount_count
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : reasm.Reassembly M Clause0_Addresses4 Clause0_Addresses6
  Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
    {s' : reasm.Reassembly M Clause0_Addresses4 Clause0_Addresses6
  Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6} {c : Nat}
    (h : (reasm.Reassembly.recount memoryMemoryInst self).run = ok (s', c)) :
    s'.count = self.count := by
  unfold reasm.Reassembly.recount at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  rw [(Counted.run_pure_ok h).1]

theorem reasm.Reassembly.free_count
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : reasm.Reassembly M Clause0_Addresses4 Clause0_Addresses6
  Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  («at» : Std.Usize)
    {s' : reasm.Reassembly M Clause0_Addresses4 Clause0_Addresses6
  Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6} {c : Nat}
    (h : (reasm.Reassembly.free memoryMemoryInst self «at»).run = ok (s', c)) :
    s'.count = self.count := by
  unfold reasm.Reassembly.free at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  try dsimp only at h
  split at h
  · obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    obtain ⟨p, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    rcases p with ⟨_, _⟩
    obtain ⟨q, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    rcases q with ⟨_, _⟩
    obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    simp only [Counted.c_pure_bind_value] at h
    obtain ⟨p, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    rcases p with ⟨_, _⟩
    obtain ⟨q, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    rcases q with ⟨_, _⟩
    have hc := reasm.Reassembly.recount_count memoryMemoryInst _ h
    exact hc
  · simp only [Counted.c_pure_bind_value] at h
    obtain ⟨p, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    rcases p with ⟨_, _⟩
    obtain ⟨q, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    rcases q with ⟨_, _⟩
    have hc := reasm.Reassembly.recount_count memoryMemoryInst _ h
    exact hc

theorem Ip.end_slot_count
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) («at» : Std.Usize)
  (now : Std.U64)
    {s' : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6} {c : Nat}
    (h : (Ip.end_slot memoryMemoryInst self «at» now).run = ok (s', c)) :
    s'.reasm.count = self.reasm.count := by
  unfold Ip.end_slot at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  try dsimp only at h
  split at h <;> simp only [Counted.c_pure_bind_value] at h
  all_goals
    repeat first
    | rw [(Counted.run_pure_ok h).1]
      exact reasm.Reassembly.free_count memoryMemoryInst self.reasm «at» (by assumption)
    | obtain ⟨_, _, _, hr, h, -⟩ := Counted.run_bind_inv_explicit h
    | split at h

end fictionet_layer_ip.Counted
