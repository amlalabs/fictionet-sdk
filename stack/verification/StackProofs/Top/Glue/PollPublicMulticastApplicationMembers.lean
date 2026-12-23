import IpLayer.Top.Multicast.TableList
import StackProofs.Top.Glue.PollPublicMulticastApplicationState

/-! Which groups a changed table holds. -/

open Aeneas Aeneas.Std Result
open IpLayerMulticast (mem_bv)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The table after a leave is the other entries, in some order. -/
theorem _root_.IpLayerTop.GroupLeave.perm {α : Type} {reportable : Prop} {group : α} {old new : List α}
    (change : GroupLeave reportable group old true new) : old.Perm (group :: new) := by
  cases change with
  | removed _ before after last _ split lastEq =>
    subst split
    rcases List.eq_nil_or_concat after with rfl | ⟨rest, z, rfl⟩
    · obtain rfl : group = last := by simpa using lastEq
      rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero,
        List.dropLast_concat]
      exact List.perm_append_singleton _ _
    · obtain rfl : z = last := by
        rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc,
          List.getLast?_concat] at lastEq
        exact Option.some.inj lastEq
      rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero,
        List.concat_eq_append, show before ++ z :: (rest ++ [z]) = (before ++ z :: rest) ++ [z] by
          simp, List.dropLast_concat]
      refine List.perm_middle.trans (.cons _ ?_)
      rw [← List.append_assoc]
      exact (List.perm_append_singleton _ _).trans List.perm_middle.symm

theorem _root_.IpLayerTop.GroupLeave.nodup {α : Type} {reportable : Prop} {group : α} {old new : List α}
    {joined : Bool} (change : GroupLeave reportable group old joined new) (distinct : old.Nodup) :
    new.Nodup := by
  cases joined with
  | true => exact (List.nodup_cons.mp (change.perm.nodup_iff.mp distinct)).2
  | false => cases change <;> exact distinct

theorem _root_.IpLayerTop.GroupJoin.nodup {α : Type} {reportable : Prop} {group : α} {room : Nat} {old new : List α}
    {joined : Bool} (change : GroupJoin reportable group room old joined new)
    (distinct : old.Nodup) : new.Nodup := by
  cases change with
  | added _ absent _ =>
    exact (List.perm_append_singleton _ _).nodup_iff.mpr (List.nodup_cons.mpr ⟨absent, distinct⟩)
  | _ => exact distinct

theorem _root_.IpLayerTop.GroupJoin.members {ty : UScalarTy} {reportable : Prop} {group : UScalar ty} {room : Nat}
    {old new : List (UScalar ty)} (change : GroupJoin reportable group room old true new)
    (a : BitVec ty.numBits) :
    a ∈ new.map UScalar.bv ↔ a ∈ old.map UScalar.bv ∨ a = group.bv := by
  cases change with
  | already _ held =>
    exact ⟨.inl, fun h => h.elim id fun e => e ▸ (mem_bv old group).mpr held⟩
  | added => simp

theorem _root_.IpLayerTop.GroupLeave.members {ty : UScalarTy} {reportable : Prop} {group : UScalar ty}
    {old new : List (UScalar ty)} (change : GroupLeave reportable group old true new)
    (distinct : old.Nodup) (a : BitVec ty.numBits) :
    a ∈ new.map UScalar.bv ↔ a ∈ old.map UScalar.bv ∧ a ≠ group.bv := by
  have same := (change.perm.map UScalar.bv).mem_iff (a := a)
  have absent := (List.nodup_cons.mp (change.perm.nodup_iff.mp distinct)).1
  rw [same, List.map_cons, List.mem_cons]
  constructor
  · exact fun h => ⟨.inr h, fun e => absent ((mem_bv new group).mp (e ▸ h))⟩
  · exact fun ⟨h, ne⟩ => h.resolve_left ne

end StackGlue.Poll
