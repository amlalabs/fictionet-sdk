import IpWork.Loops.Expiry
import FictionetLayerIpCounted.reasm_Reassembly_release
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerHoldsOptionRefused_release

/-! # Bounds of storage maintenance operations

The mutable byte arena capacity bounds the length of every fill.
The recount reads the fixed slot count. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_work fictionet_layer_ip.Counted.reasm.Reassembly.recount

namespace fictionet_layer_ip.Counted

theorem reasm.Reassembly.free.work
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
  («at» : Std.Usize) {N : Nat}
    (hSize : ∀ s back,
      memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut self.memory =
        ok (s, back) → s.length ≤ N) :
    Bounded (reasm.Reassembly.free memoryMemoryInst self «at») (30 + N + self.count.val) := by
  unfold reasm.Reassembly.free
  bound_done_split

theorem reasm.Reassembly.release.work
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
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) {N : Nat}
    (hSize : ∀ s back,
      memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut self.memory =
        ok (s, back) → s.length ≤ N) :
    Bounded (reasm.Reassembly.release memoryMemoryInst self) (32 + N + self.count.val) := by
  unfold reasm.Reassembly.release
  bound_done_split

end fictionet_layer_ip.Counted
