import FictionetLayerIpCounted.multicast_leave_group4_loop
import FictionetLayerIpCounted.multicast_leave_group6_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.Host_leave_group4
import FictionetLayerIpCounted.Host_leave_group6

/-! # Work of leaving a configured multicast group -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem multicast.leave_group4_loop_rounds_le (groups : Slice U32) (n : Usize)
    (group : U32) (j : Usize) (removed : Bool) :
    Bounded (multicast.leave_group4_loop groups n group j removed) (n.val - j.val) := by
  have stopped : ∀ rows len at_, Bounded (multicast.leave_group4_loop rows len group at_ true) 0 := by
    intro rows len at_
    rw [multicast.leave_group4_loop]
    split
    · rename_i active; simp at active
    · exact Bounded.pure _
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing removed j with
  | _ k ih =>
    subst hk
    rw [multicast.leave_group4_loop]
    bound_ite
    · rename_i active
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ r, Bounded (multicast.leave_group4_loop groups n group nxt r)
          (n.val - nxt.val) := fun r => ih _ (by scalar_tac) nxt r rfl
      clear ih
      bound_done
    · bound_done

theorem multicast.leave_group6_loop_rounds_le (groups : Slice U128) (n : Usize)
    (group : U128) (j : Usize) (removed : Bool) :
    Bounded (multicast.leave_group6_loop groups n group j removed) (n.val - j.val) := by
  have stopped : ∀ rows len at_, Bounded (multicast.leave_group6_loop rows len group at_ true) 0 := by
    intro rows len at_
    rw [multicast.leave_group6_loop]
    split
    · rename_i active; simp at active
    · exact Bounded.pure _
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing removed j with
  | _ k ih =>
    subst hk
    rw [multicast.leave_group6_loop]
    bound_ite
    · rename_i active
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ r, Bounded (multicast.leave_group6_loop groups n group nxt r)
          (n.val - nxt.val) := fun r => ih _ (by scalar_tac) nxt r rfl
      clear ih
      bound_done
    · bound_done

theorem multicast.leave_group4_configured_work (rows : Slice U32) (n : Usize)
    (group : U32) (hlen : n.val ≤ 8) :
    Bounded (multicast.leave_group4 rows n group)
      (1 + (multicast.is_reportable_group4.cost + 8)) := by
  unfold multicast.leave_group4
  apply Bounded.bind_tick
  apply Bounded.bind (K₂ := 8) (multicast.is_reportable_group4.bounded group)
  intro b
  cases b with
  | false => exact Bounded.pure_le _ _
  | true =>
    apply (multicast.leave_group4_loop_rounds_le rows n group 0#usize false).mono
    scalar_tac

theorem Host.leave_group4_configured_work
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (group : U32)
    (hlen : self.groups4_len.val ≤ 8) :
    Bounded (Host.leave_group4 mem self group)
      (1 + (1 + (multicast.is_reportable_group4.cost + 8))) := by
  have worker := fun rows => multicast.leave_group4_configured_work rows self.groups4_len group hlen
  unfold Host.leave_group4
  apply Bounded.bind_tick
  apply Bounded.bind_lift
  intro pair _
  rcases pair with ⟨rows, back⟩
  have cost := worker rows
  rw [← Nat.add_zero (1 + (multicast.is_reportable_group4.cost + 8))]
  apply Bounded.bind (K₂ := 0) cost
  intro out
  rcases out with ⟨removed, rows', len⟩
  exact Bounded.pure _

theorem multicast.leave_group6_configured_work (rows : Slice U128) (n : Usize)
    (group : U128) (hlen : n.val ≤ 8) :
    Bounded (multicast.leave_group6 rows n group)
      (1 + (multicast.is_reportable_group6.cost + 8)) := by
  unfold multicast.leave_group6
  apply Bounded.bind_tick
  apply Bounded.bind (K₂ := 8) (multicast.is_reportable_group6.bounded group)
  intro b
  cases b with
  | false => exact Bounded.pure_le _ _
  | true =>
    apply (multicast.leave_group6_loop_rounds_le rows n group 0#usize false).mono
    scalar_tac

theorem Host.leave_group6_configured_work
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (group : U128)
    (hlen : self.groups6_len.val ≤ 8) :
    Bounded (Host.leave_group6 mem self group)
      (1 + (1 + (multicast.is_reportable_group6.cost + 8))) := by
  have worker := fun rows => multicast.leave_group6_configured_work rows self.groups6_len group hlen
  unfold Host.leave_group6
  apply Bounded.bind_tick
  apply Bounded.bind_lift
  intro pair _
  rcases pair with ⟨rows, back⟩
  have cost := worker rows
  rw [← Nat.add_zero (1 + (multicast.is_reportable_group6.cost + 8))]
  apply Bounded.bind (K₂ := 0) cost
  intro out
  rcases out with ⟨removed, rows', len⟩
  exact Bounded.pure _

end fictionet_layer_ip.Counted

counted_work fictionet_layer_ip.Counted.multicast.leave_group4
counted_work fictionet_layer_ip.Counted.multicast.leave_group6
counted_work fictionet_layer_ip.Counted.Host.leave_group4
counted_work fictionet_layer_ip.Counted.Host.leave_group6
