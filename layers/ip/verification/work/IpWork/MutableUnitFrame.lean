import IpWork.UnitCapacity
import FictionetLayerIpCounted.reasm_Reassembly_unit_mut

/-! # Successful mutable arena views and restored dimensions -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem reasm.Reassembly.unit_mut_capacity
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
    (hSize : ∀ bytes back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut self.memory =
      ok (bytes, back) → bytes.length ≤ N)
    (out : Slice U8) (restore : Slice U8 → reasm.Reassembly M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (c : Nat)
    (h : (reasm.Reassembly.unit_mut memoryMemoryInst self «at»).run = ok ((out, restore), c)) :
    out.length ≤ N := by
  unfold reasm.Reassembly.unit_mut at h
  run_walk h
  all_goals
    have he := (Counted.run_pure_value_ok h).1
    simp only [Prod.mk.injEq] at he
    rw [he.1]
    have hl := hSize _ _ (by assumption)
    have hv := Counted.len_le_index_mut_range (by assumption)
    omega

theorem reasm.Reassembly.unit_mut_back_count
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
    (out : Slice U8) (restore : Slice U8 → reasm.Reassembly M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (c : Nat)
    (h : (reasm.Reassembly.unit_mut memoryMemoryInst self «at»).run = ok ((out, restore), c)) :
    ∀ v, (restore v).count = self.count := by
  unfold reasm.Reassembly.unit_mut at h
  run_walk h
  all_goals
    have he := (Counted.run_pure_value_ok h).1
    simp only [Prod.mk.injEq] at he
    rw [he.2]
    intro v
    rfl

end fictionet_layer_ip.Counted
