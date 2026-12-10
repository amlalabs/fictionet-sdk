import IpWork.FreeWork
import IpWork.ExpiryFrame
import FictionetLayerIpCounted.reasm_Reassembly_hold
import FictionetLayerIpCounted.reasm_Reassembly_abandon

/-! # Actual work and count frames for the abstract arena ownership calls -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.reasm.Reassembly.abandon

namespace fictionet_layer_ip.Counted

theorem reasm.Reassembly.hold_capacity_work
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
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) («at» : Usize) (N : Nat)
    (hSize : ∀ a s back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (s, back) → s.length ≤ N) :
    Bounded (reasm.Reassembly.hold memoryMemoryInst self «at») (50 + N + 2 * self.count.val) := by
  have hRelease := reasm.Reassembly.release.work memoryMemoryInst self (hSize self.memory)
  unfold reasm.Reassembly.hold
  bound_done_split

theorem reasm.Reassembly.release_count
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
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (out : reasm.Reassembly M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (c : Nat)
    (h : (reasm.Reassembly.release memoryMemoryInst self).run = ok (out, c)) :
    out.count = self.count := by
  unfold reasm.Reassembly.release at h
  run_walk h
  all_goals
    first
    | rw [(Counted.run_pure_value_ok h).1]
    | exact reasm.Reassembly.free_count memoryMemoryInst _ _ h
    | exact reasm.Reassembly.recount_count memoryMemoryInst _ h

theorem reasm.Reassembly.hold_count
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
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) («at» : Usize) (out : reasm.Reassembly M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (c : Nat)
    (h : (reasm.Reassembly.hold memoryMemoryInst self «at»).run = ok (out, c)) :
    out.count = self.count := by
  unfold reasm.Reassembly.hold at h
  run_walk h
  all_goals
    first
    | rw [(Counted.run_pure_value_ok h).1]
    | exact reasm.Reassembly.free_count memoryMemoryInst _ _ h
    | exact reasm.Reassembly.recount_count memoryMemoryInst _ h
    | exact reasm.Reassembly.release_count memoryMemoryInst _ _ _ h

theorem reasm.Reassembly.abandon_count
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
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) («at» : Usize) (out : reasm.Reassembly M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (c : Nat)
    (h : (reasm.Reassembly.abandon memoryMemoryInst self «at»).run = ok (out, c)) :
    out.count = self.count := by
  unfold reasm.Reassembly.abandon at h
  run_walk h
  all_goals
    first
    | rw [(Counted.run_pure_value_ok h).1]
    | exact reasm.Reassembly.free_count memoryMemoryInst _ _ h
    | exact reasm.Reassembly.recount_count memoryMemoryInst _ h
    | exact reasm.Reassembly.release_count memoryMemoryInst _ _ _ h

end fictionet_layer_ip.Counted
