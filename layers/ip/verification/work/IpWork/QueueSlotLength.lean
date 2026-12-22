import FictionetLayerIpCounted.icmp_Icmp_next
import CoreProofs.Lemmas.CountedBound
import FictionetLayerIpCounted.icmp_Icmp_slot

/-! # Size of a successful storage slot view -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem icmp.Icmp.slot_length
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
    (s : Slice U8) (back : Option (Slice U8) → icmp.Icmp M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (cost : Nat)
    (h : (icmp.Icmp.slot memoryMemoryInst self).run = ok ((some s, back), cost)) :
    s.length = self.size.val := by
  unfold icmp.Icmp.slot at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  split at h
  · have he := (Counted.run_pure_ok h).1
    simp only [Prod.mk.injEq] at he
    exact False.elim (by cases he.1)
  · obtain ⟨start, _, _, _, h, -⟩ := Counted.run_bind_inv_explicit h
    obtain ⟨pair, _, _, _, h, -⟩ := Counted.run_bind_inv_explicit h
    rcases pair with ⟨bytes, write⟩
    obtain ⟨stop, _, _, hs, h, -⟩ := Counted.run_bind_inv_explicit h
    obtain ⟨pair, _, _, hv, h, -⟩ := Counted.run_bind_inv_explicit h
    rcases pair with ⟨view, restore⟩
    have he := (Counted.run_pure_ok h).1
    simp only [Prod.mk.injEq, Option.some.injEq] at he
    rw [he.1]
    have hv' := (Counted.len_index_mut_range' (Counted.run_lift_ok hv)).1
    have hs' := Counted.uscalar_add_ok (Counted.run_lift_ok hs)
    dsimp only at hv'
    omega

end fictionet_layer_ip.Counted
