import IpWork.ExpiryCapacity
import IpWork.ReassemblyScans
import FictionetLayerIpCounted.reasm_same_key
import FictionetLayerIpCounted.Ip_expire_key

/-! # Work of storage lookup followed by one maintenance operation -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Ip.expire_key_capacity_work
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (key : reasm.Key)
  (now : Std.U64) (N T : Nat)
    (hSize : ∀ bytes back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut
      self.reasm.memory = ok (bytes, back) → bytes.length ≤ N)
    (h4 : ∀ host r j t, Bounded (v4.timed_out memoryMemoryInst host r j t) T)
    (h6 : ∀ host r j t, Bounded (v6.timed_out memoryMemoryInst host r j t) T) :
    Bounded (Ip.expire_key memoryMemoryInst self key now) (70 + N + 4 * self.reasm.count.val + T) := by
  have hEnd : ∀ j, Bounded (Ip.end_slot memoryMemoryInst self j now)
      (40 + N + self.reasm.count.val + T) :=
    fun j => Ip.end_slot_capacity_work memoryMemoryInst self j now N T hSize h4 h6
  unfold Ip.expire_key
  bound_done_split

end fictionet_layer_ip.Counted
