import IpWork.ScanCalls
import FictionetLayerIpCounted.Host_next_hop4_v4_at_loop
import FictionetLayerIpCounted.v4_broadcast_of
import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.Host_gateway4_hop
import FictionetLayerIpCounted.Host_route4_at
import FictionetLayerIpCounted.v4_broadcast_hop4
import FictionetLayerIpCounted.v4_broadcast4_loop
import FictionetLayerIp.Groups.Host_next_hop6_at_loop
import FictionetLayerIpCounted.Host_next_hop6_at_loop
import FictionetLayerIpCounted.Configured6_on_link_loop

/-! # Bounds for the two-level routing table walks -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v4.broadcast4_loop_rounds_le (n : Usize) (address : U32)
    (addresses : Slice Cidr4) (j : Usize) (hit : Bool) :
    Bounded (v4.broadcast4_loop n address addresses j hit) ((n.val - j.val) * 4) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j hit with
  | _ k ih =>
    subst hk
    rw [v4.broadcast4_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ b, Bounded (v4.broadcast4_loop n address addresses nxt b)
          ((n.val - nxt.val) * 4) := fun b => ih _ (by scalar_tac) nxt b rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_ip.Counted

counted_work fictionet_layer_ip.Counted.v4.broadcast4
counted_work fictionet_layer_ip.Counted.v4.broadcast_hop4
counted_work fictionet_layer_ip.Counted.Host.gateway4_hop
counted_work fictionet_layer_ip.Counted.Host.route4_at

namespace fictionet_layer_ip.Counted

theorem Host.next_hop4_v4_at_loop_rounds_le
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6) (c : Config) (t : Clause0_Addresses4) (i : Std.Usize)
  (t1 : Clause0_Addresses6) (i1 : Std.Usize)
  (p : (Std.U32 × (Option Std.U32)))
  (t2 : (Std.U128 × Std.U128 × (Option Std.U128))) (l : icmp.Limit)
  (l1 : icmp.Limit)
  (i2 : icmp.Icmp M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (p1 : (Std.U32 × Std.U32)) (i3 : Std.Usize) (i4 : Std.Usize)
  (default4 default6 : Std.Usize) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (t3 : Clause0_Routes4) (t4 : Clause0_Routes6)
  (i8 : Std.U64) (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U8) (b : Bool)
  (i12 : Std.U32) (i13 : Std.U32) (i14 : Std.Usize) (i15 : Std.Usize)
  (a : Array Std.U32 8#usize) (a1 : Array Std.U128 8#usize)
  (t5 : Clause0_PathMtu6) (p2 : (Std.Usize × Std.Usize)) (b1 : Bool)
  (b2 : Bool) (i16 : id4.Identifications) (i17 : id6.Identifications)
  (i18 : Std.U32) (c1 : Configured6) (a2 : Acquiring) (t6 : Clause0_PathMtu4)
  (p3 : (Std.Usize × Std.Usize)) (p4 : (Std.Usize × Std.Usize))
  (destination : Std.U32) (now : Std.U64) (addresses : Slice Cidr4)
  (j : Std.Usize) :
    Bounded (Host.next_hop4_v4_at_loop memoryMemoryInst c t i t1 i1 p t2 l l1 i2 p1 i3
        i4 default4 default6 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14 i15 a a1 t5 p2 b1 b2 i16
        i17 i18 c1 a2 t6 p3 p4 destination now addresses j)
      ((i.val - j.val) * 3 + 4 + 3 * i3.val + (i.val * 4 + 8)) := by
  generalize hk : i.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [Host.next_hop4_v4_at_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j i (by scalar_tac)
      have IH : Bounded (Host.next_hop4_v4_at_loop memoryMemoryInst c t i t1 i1 p t2 l l1 i2 p1 i3
          i4 default4 default6 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14 i15 a a1 t5 p2 b1 b2 i16
          i17 i18 c1 a2 t6 p3 p4 destination now addresses nxt)
          ((i.val - nxt.val) * 3 + 4 + 3 * i3.val + (i.val * 4 + 8)) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

theorem Host.next_hop6_at_loop_rounds_le
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6) (c : Config) (i : Std.Usize) (i1 : Std.Usize)
  (default6 : Std.Usize)
  (t : Clause0_Routes6) (destination : Std.U128) (now : Std.U64)
  (addresses : Slice Cidr6) (j : Std.Usize) :
    Bounded (Host.next_hop6_at_loop memoryMemoryInst c i i1 default6 t destination now addresses j)
      ((i.val - j.val) * 3 + 4 + 3 * i1.val) := by
  generalize hk : i.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [Host.next_hop6_at_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j i (by scalar_tac)
      have IH : Bounded (Host.next_hop6_at_loop memoryMemoryInst c i i1 default6 t destination now addresses nxt)
          ((i.val - nxt.val) * 3 + 4 + 3 * i1.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

/-- `Configured6::on_link` reads each configured address once. -/
theorem Configured6.on_link_loop_rounds_le (six : Configured6) (destination : U128) (j : Usize) :
    Bounded (Configured6.on_link_loop six destination j) (1 + 3 * (8 - j.val)) := by
  have places : 2#usize * ADDRESSES = ok 8#usize := by
    unfold ADDRESSES
    obtain ⟨_, run, value⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq value)
  generalize hk : 8 - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [Configured6.on_link_loop]
    unfold CONFIGURED6
    simp only [Counted.c_bind_assoc]
    bound_bind
    bound_bind
    bound_ite
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j 8#usize (by scalar_tac)
      have IH := ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done
    · omega

end fictionet_layer_ip.Counted
