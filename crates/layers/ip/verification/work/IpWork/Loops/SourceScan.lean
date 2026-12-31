import IpWork.RouteCalls
import FictionetLayerIpCounted.v4_source_for_error4_loop
import CoreProofs.Lemmas.Loop.For

/-! # Work of a list walk invoking a bounded route lookup -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v4.source_for_error4_loop_rounds_le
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
  (gr : reports.GroupReports)
  (t5 : Clause0_PathMtu6) (p2 : (Std.Usize × Std.Usize)) (b1 : Bool)
  (b2 : Bool) (ids4 : id4.Identifications) (ids6 : id6.Identifications) (i16 : Std.U32)
  (configured : Configured6) (a2 : Acquiring) (t6 : Clause0_PathMtu4)
  (p3 : (Std.Usize × Std.Usize)) (p4 : (Std.Usize × Std.Usize))
  (dst : Std.U32) (src : Std.U32) (addresses : Slice Cidr4) (j : Std.Usize) :
    Bounded (v4.source_for_error4_loop memoryMemoryInst c t i t1 i1 p t2 l l1 i2 p1 i3 i4 default4 default6 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14 i15 a a1 gr t5 p2 b1 b2 ids4 ids6 i16 configured a2 t6 p3 p4 dst src addresses j)
      ((i.val - j.val) * (44 + 16 * i.val + 9 * i3.val)) := by
  generalize hk : i.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [v4.source_for_error4_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j i (by scalar_tac)
      have hstep := Counted.mul_step (44 + 16 * i.val + 9 * i3.val) hnxtv (by scalar_tac : j.val < i.val)
      have IH : Bounded (v4.source_for_error4_loop memoryMemoryInst c t i t1 i1 p t2 l l1 i2 p1 i3 i4 default4 default6 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14 i15 a a1 gr t5 p2 b1 b2 ids4 ids6 i16 configured a2 t6 p3 p4 dst src addresses nxt)
          ((i.val - nxt.val) * (44 + 16 * i.val + 9 * i3.val)) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_ip.Counted
