import FictionetLayerIpCounted.reasm_Reassembly_base
import CoreProofs.Lemmas.CountedBound
import FictionetLayerIpCounted.reasm_Reassembly_unit

/-! # Length of a successful storage subview -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem reasm.Reassembly.unit_capacity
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
  («at» : Std.Usize) (N : Nat)
    (hSize : ∀ bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref self.memory =
      ok bytes → bytes.length ≤ N)
    (out : Slice U8) (c : Nat)
    (h : (reasm.Reassembly.unit memoryMemoryInst self «at»).run = ok (out, c)) :
    out.length ≤ N := by
  unfold reasm.Reassembly.unit at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  split at h <;> simp only [Counted.c_pure_bind_value] at h
  all_goals
    obtain ⟨bytes, _, _, hb, h, -⟩ := Counted.run_bind_inv_explicit h
    have hLen := hSize bytes (Counted.run_storage_ok hb)
    obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    have hi := Counted.run_lift_ok h
    have hv := Counted.len_index_range hi
    omega

end fictionet_layer_ip.Counted
