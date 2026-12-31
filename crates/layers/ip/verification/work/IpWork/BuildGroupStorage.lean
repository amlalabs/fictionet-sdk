import IpWork.Loops.GroupReports
import FictionetLayerIpCounted.Host_has_group4
import IpWork.FixedWrites
import FictionetLayerIpCounted.Host_has_group6
import IpWork.Loops.ChainScans
import FictionetLayerIpCounted.multicast_is_reportable_group4
import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.Host_join_group4
import FictionetLayerIpCounted.multicast_join_group4
import FictionetLayerIpCounted.Host_join_group6
import FictionetLayerIpCounted.multicast_is_reportable_group6
import FictionetLayerIpCounted.multicast_join_group6

/-! # Work bounded by physical group table capacity

A successful list read cannot go beyond the actual storage length. This
gives a bound independent of the table's abstract used-length field. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem multicast.has_group4_loop_storage_le (groups : Slice U32) (n : Usize)
    (group : U32) (j : Usize) (found : Bool) :
    Bounded (multicast.has_group4_loop groups n group j found) ((Slice.len groups).val - j.val + 1) := by
  generalize hk : (Slice.len groups).val - j.val = k
  induction k using Nat.strong_induction_on generalizing j found with
  | _ k ih =>
    subst hk
    rw [multicast.has_group4_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have hi := Counted.slice_index_lt groups
      have IH : ∀ f, j.val < (Slice.len groups).val →
          Bounded (multicast.has_group4_loop groups n group nxt f) ((Slice.len groups).val - nxt.val + 1) :=
        fun f hj => ih _ (by scalar_tac) nxt f rfl
      clear ih
      bound_done_split
    · bound_done

theorem multicast.has_group4_storage_le (groups : Slice U32) (n : Usize) (group : U32) :
    Bounded (multicast.has_group4 groups n group) (2 + groups.length) := by
  unfold multicast.has_group4
  apply Bounded.bind_tick_sub
  · apply Bounded.mono (multicast.has_group4_loop_storage_le groups n group 0#usize false)
    scalar_tac
  · omega

theorem multicast.join_group4_storage_le (groups : Slice U32) (n : Usize) (group : U32) :
    Bounded (multicast.join_group4 groups n group) (3 + multicast.is_reportable_group4.cost + groups.length) := by
  have hHas := multicast.has_group4_storage_le groups
  unfold multicast.join_group4
  bound_done_split

theorem Host.join_group4_storage_le
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (group : Std.U32) :
    Bounded (Host.join_group4 memoryMemoryInst self group) (100 + multicast.is_reportable_group4.cost) := by
  have hJoin := multicast.join_group4_storage_le
  have hHas := multicast.has_group4_storage_le
  have hRead := @fictionet_proto_ip.Counted.lifted_array_slice_length U32
  have hLength : ∀ (a : Array U32 8#usize) s back,
      (Aeneas.Std.lift (Array.to_slice_mut a)) = ok (s, back) → s.length = 8 := by
    intro a s back hs
    have he : ok (Array.to_slice_mut a) = ok (s, back) := hs
    rw [ok.injEq] at he
    have hslice := congrArg Prod.fst he
    change Array.to_slice a = s at hslice
    rw [← hslice]
    exact Array.length_to_slice a
  unfold Host.join_group4 Host.has_group4
  bound_done_split

theorem multicast.has_group6_loop_storage_le (groups : Slice U128) (n : Usize)
    (group : U128) (j : Usize) (found : Bool) :
    Bounded (multicast.has_group6_loop groups n group j found) ((Slice.len groups).val - j.val + 1) := by
  generalize hk : (Slice.len groups).val - j.val = k
  induction k using Nat.strong_induction_on generalizing j found with
  | _ k ih =>
    subst hk
    rw [multicast.has_group6_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have hi := Counted.slice_index_lt groups
      have IH : ∀ f, j.val < (Slice.len groups).val →
          Bounded (multicast.has_group6_loop groups n group nxt f) ((Slice.len groups).val - nxt.val + 1) :=
        fun f hj => ih _ (by scalar_tac) nxt f rfl
      clear ih
      bound_done_split
    · bound_done

theorem multicast.has_group6_storage_le (groups : Slice U128) (n : Usize) (group : U128) :
    Bounded (multicast.has_group6 groups n group) (2 + groups.length) := by
  unfold multicast.has_group6
  apply Bounded.bind_tick_sub
  · apply Bounded.mono (multicast.has_group6_loop_storage_le groups n group 0#usize false)
    scalar_tac
  · omega

theorem multicast.join_group6_storage_le (groups : Slice U128) (n : Usize) (group : U128) :
    Bounded (multicast.join_group6 groups n group) (3 + multicast.is_reportable_group6.cost + groups.length) := by
  have hHas := multicast.has_group6_storage_le groups
  unfold multicast.join_group6
  bound_done_split

theorem Host.join_group6_storage_le
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (group : Std.U128) :
    Bounded (Host.join_group6 memoryMemoryInst self group) (100 + multicast.is_reportable_group6.cost) := by
  have hJoin := multicast.join_group6_storage_le
  have hHas := multicast.has_group6_storage_le
  have hRead := @fictionet_proto_ip.Counted.lifted_array_slice_length U128
  have hLength : ∀ (a : Array U128 8#usize) s back,
      (Aeneas.Std.lift (Array.to_slice_mut a)) = ok (s, back) → s.length = 8 := by
    intro a s back hs
    have he : ok (Array.to_slice_mut a) = ok (s, back) := hs
    rw [ok.injEq] at he
    have hslice := congrArg Prod.fst he
    change Array.to_slice a = s at hslice
    rw [← hslice]
    exact Array.length_to_slice a
  unfold Host.join_group6 Host.has_group6
  bound_done_split

end fictionet_layer_ip.Counted
