import IpWork.FreeWork
import FictionetLayerIpCounted.reasm_Reassembly_release
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerHoldsOptionRefused_release

/-! # Release work from actual byte storage capacity

Version-specific report costs remain independently supplied. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release_capacity_work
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (refused : Option (Option Refused)) (N R4 R6 : Nat)
    (hSize : ∀ bytes back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut
      self.reasm.memory = ok (bytes, back) → bytes.length ≤ N)
    (h4 : ∀ host t cast own p why, Bounded (v4.refused memoryMemoryInst host t cast own p why) R4)
    (h6 : ∀ host t cast p why, Bounded (v6.refused memoryMemoryInst host t cast p why) R6) :
    Bounded (Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release memoryMemoryInst self now refused)
      (60 + N + self.reasm.count.val + R4 + R6) := by
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
  bound_done_split

end fictionet_layer_ip.Counted
