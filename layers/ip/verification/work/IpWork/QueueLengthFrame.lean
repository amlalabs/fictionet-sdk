import IpWork.QueueSlotLength
import FictionetLayerIpCounted.icmp_Icmp_next
import FictionetLayerIpCounted.icmp_Icmp_push
import FictionetLayerIpCounted.icmp_Icmp_slot

/-! # Queue length frames for successful storage runs -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem icmp.Icmp.slot_back_len
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : icmp.Icmp M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
    (s : Option (Slice U8)) (back : Option (Slice U8) → icmp.Icmp M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (cost : Nat)
    (h : (icmp.Icmp.slot memoryMemoryInst self).run = ok ((s, back), cost)) :
    ∀ y, (back y).len = self.len := by
  unfold icmp.Icmp.slot at h
  run_walk h
  all_goals
    have he := (Counted.run_pure_value_ok h).1
    simp only [Prod.mk.injEq] at he
    rw [he.2]
    intro y
    cases y <;> rfl

theorem icmp.Icmp.push_len_le
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : icmp.Icmp M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
    (len : Usize) (hop : fictionet_core.addresses.Address) (out : icmp.Icmp M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (cost : Nat)
    (h : (icmp.Icmp.push memoryMemoryInst self len hop).run = ok (out, cost)) :
    out.len.val ≤ self.len.val + 1 := by
  unfold icmp.Icmp.push at h
  run_walk h
  all_goals
    rw [(Counted.run_pure_value_ok h).1]
    first
    | omega
    | have ha := Counted.uscalar_add_ok (by assumption : self.len + 1#usize = ok _)
      dsimp only
      scalar_tac

end fictionet_layer_ip.Counted
