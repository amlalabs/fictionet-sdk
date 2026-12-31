import IpWork.RouteCalls
import FictionetLayerIpCounted.v4_broadcast_of
import FictionetLayerIpCounted.v6_solicited_node
import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.v6_Host_for_us6_loop
import FictionetLayerIp.Groups.v4_Cast4
import FictionetLayerIp.Groups.v4_Host_addressed4_from_loop
import FictionetLayerIpCounted.v4_Host_addressed4_from_loop

/-! # Bounds of address scans invoking bounded subqueries -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v4.Host.addressed4_from_loop_rounds_le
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
  (source : Std.U32) (destination : Std.U32)
  (link : fictionet_interface_packets.LinkCast) (own : Bool) (cast : v4.Cast4)
  (addresses : Slice Cidr4) (j : Std.Usize) :
    Bounded (v4.Host.addressed4_from_loop memoryMemoryInst c t i t1 i1 p t2 l l1 i2 p1 i3 i4 default4 default6 i5 i6 i7 t3 t4 i8 i9
        i10 i11 b i12 i13 i14 i15 a a1 gr t5 p2 b1 b2 ids4 ids6 i16 configured a2 t6 p3 p4 source destination link own cast addresses
        j)
      ((i.val - j.val) * (40 + 4 * i3.val + 2 * i14.val + 2 * i.val) + (40 + 4 * i3.val + 2 * i14.val + 2 * i.val)) := by
  generalize hk : i.val - j.val = k
  induction k using Nat.strong_induction_on generalizing cast j with
  | _ k ih =>
    subst hk
    rw [v4.Host.addressed4_from_loop.eq_def]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j i (by scalar_tac)
      have hstep := Counted.mul_step (40 + 4 * i3.val + 2 * i14.val + 2 * i.val) hnxtv (by scalar_tac : j.val < i.val)
      have IH : ∀ cast1, Bounded
          (v4.Host.addressed4_from_loop memoryMemoryInst c t i t1 i1 p t2 l l1 i2 p1 i3 i4 default4 default6 i5 i6 i7 t3 t4 i8 i9
              i10 i11 b i12 i13 i14 i15 a a1 gr t5 p2 b1 b2 ids4 ids6 i16 configured a2 t6 p3 p4 source destination link own cast1
              addresses nxt)
          ((i.val - nxt.val) * (40 + 4 * i3.val + 2 * i14.val + 2 * i.val) + (40 + 4 * i3.val + 2 * i14.val + 2 * i.val)) :=
        fun cast1 => ih _ (by scalar_tac) cast1 nxt rfl
      clear ih
      bound_done
    · bound_done

theorem v6.Host.for_us6_loop_rounds_le
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6) (gw4 : Std.U32) (gw6 : Std.U128) (hops : Std.U8)
  (mtu : Std.Usize) (expiry : (Std.U64 × Std.U64)) (patience : Std.U64) (any : Bool)
  (own : Bool) (key : Array Std.U8 32#usize) (t : Clause0_Addresses4) (i : Std.Usize)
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
  (destination : Std.U128) (addresses : Slice Cidr6) (j : Std.Usize) :
    Bounded (v6.Host.for_us6_loop memoryMemoryInst gw4 gw6 hops mtu expiry patience any own key t i t1 i1 p t2 l l1 i2 p1 i3 i4 default4 default6 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14 i15 a a1 gr t5 p2 b1 b2 ids4 ids6 i16 configured a2 t6 p3 p4 destination addresses j)
      ((i1.val - j.val) * (40 + 2 * i15.val + 4 * i4.val + 2 * i1.val) + (40 + 2 * i15.val + 4 * i4.val + 2 * i1.val)) := by
  generalize hk : i1.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [v6.Host.for_us6_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j i1 (by scalar_tac)
      have hstep := Counted.mul_step (40 + 2 * i15.val + 4 * i4.val + 2 * i1.val) hnxtv (by scalar_tac : j.val < i1.val)
      have IH : Bounded
          (v6.Host.for_us6_loop memoryMemoryInst gw4 gw6 hops mtu expiry patience any own key t i t1 i1 p t2 l l1 i2 p1 i3 i4 default4 default6 i5 i6 i7 t3 t4 i8 i9 i10 i11 b i12 i13 i14 i15 a a1 gr t5 p2 b1 b2 ids4 ids6 i16 configured a2 t6 p3 p4 destination addresses nxt)
          ((i1.val - nxt.val) * (40 + 2 * i15.val + 4 * i4.val + 2 * i1.val) + (40 + 2 * i15.val + 4 * i4.val + 2 * i1.val)) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_ip.Counted
