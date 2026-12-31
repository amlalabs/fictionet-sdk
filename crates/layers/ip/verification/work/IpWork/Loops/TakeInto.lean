import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.Host_emit_icmp_at
import IpWork.QueueDropCalls

/-! # Work of taking one owed message out of the queue

The message at a place is copied out, and each message behind it moves up by one place. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

/-- The most work of moving one message up, the queue having `N` octets. -/
noncomputable def icmp.Icmp.moveUpWork (N : Nat) : Nat := 4 + 2 * icmp.Icmp.place.cost + 3 * N

theorem icmp.Icmp.take_into_loop_rounds_le (next : Usize) (N : Nat)
    (hCap : ∀ a bytes, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref a = ok bytes → bytes.length ≤ N) :
    Bounded (icmp.Icmp.take_into_loop mem self next) ((self.len.val - next.val) * moveUpWork N) := by
  generalize hk : self.len.val - next.val = k
  induction k using Nat.strong_induction_on generalizing self next with
  | _ k ih =>
    subst hk
    rw [icmp.Icmp.take_into_loop]
    bound_ite
    · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next next self.len (by scalar_tac)
      have hstep := Counted.mul_step (moveUpWork N) hnxtv (by scalar_tac : next.val < self.len.val)
      have move := fun src dst => icmp.Icmp.move_message_capacity_work mem self src dst N hCap
      have IH : ∀ q src dst c, (icmp.Icmp.move_message mem self src dst).run = ok (q, c) →
          Bounded (icmp.Icmp.take_into_loop mem q nxt) ((self.len.val - nxt.val) * moveUpWork N) := by
        intro q src dst c moved
        have same := (icmp.Icmp.move_message_sizes mem self q src dst c moved).1
        simpa only [same] using ih (q.len.val - nxt.val) (by rw [same]; scalar_tac) q nxt rfl
      clear ih
      rw [hstep]
      generalize (self.len.val - nxt.val) * moveUpWork N = later at IH ⊢
      unfold moveUpWork
      bound_walk_split
      bound_prep
      all_goals omega
    · bound_done

/-- One copy, and one move for each message owed behind it at most. -/
theorem icmp.Icmp.take_into.work (i : Usize) (out : Slice U8) (N : Nat)
    (hCap : ∀ a bytes, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref a = ok bytes → bytes.length ≤ N) :
    Bounded (icmp.Icmp.take_into mem self i out)
      (10 + icmp.Icmp.bytes_at.cost + out.length + self.len.val * moveUpWork N) := by
  have fewer (next : Usize) := Nat.mul_le_mul_right (moveUpWork N) (Nat.sub_le self.len.val next.val)
  have loop := fun next => icmp.Icmp.take_into_loop_rounds_le mem self next N hCap
  unfold icmp.Icmp.take_into
  bound_walk_split
  bound_prep
  all_goals first | scalar_tac | exact (fewer _).trans (by scalar_tac)

private theorem icmp.Icmp.take_into_loop_sizes (next : Usize) (out) (cost : Nat)
    (h : (icmp.Icmp.take_into_loop mem self next).run = ok (out, cost)) :
    out.2.2.1 = self.count ∧ out.2.2.2.2.1 = self.size ∧ out.2.2.2.2.2.2 = self.len := by
  generalize hk : self.len.val - next.val = k
  induction k using Nat.strong_induction_on generalizing self next cost with
  | _ k ih =>
    subst hk
    rw [icmp.Icmp.take_into_loop] at h
    split at h
    · run_walk h
      have moved := icmp.Icmp.move_message_sizes mem _ _ _ _ _ (by assumption)
      have on := Counted.uscalar_add_ok (by assumption : next + 1#usize = ok _)
      have rest := ih _ (by rw [moved.1]; scalar_tac) _ _ _ h rfl
      exact ⟨rest.1.trans moved.2.2, rest.2.1.trans moved.2.1, rest.2.2.trans moved.1⟩
    · rw [(Counted.run_pure_value_ok h).1]
      exact ⟨rfl, rfl, rfl⟩

/-- The queue owes no more after it, and has the places it had, of the same size. -/
theorem icmp.Icmp.take_into_sizes (i : Usize) (bytes : Slice U8) (out) (cost : Nat)
    (h : (icmp.Icmp.take_into mem self i bytes).run = ok (out, cost)) :
    out.1.len.val ≤ self.len.val ∧ out.1.size = self.size ∧ out.1.count = self.count := by
  unfold icmp.Icmp.take_into at h
  run_walk h
  all_goals rw [(Counted.run_pure_value_ok h).1]
  · exact ⟨le_rfl, rfl, rfl⟩
  all_goals
    have same := icmp.Icmp.take_into_loop_sizes mem self _ _ _ (by assumption)
    have less := Counted.uscalar_sub_ok (by assumption)
    dsimp only at same ⊢
    exact ⟨by rw [← same.2.2]; scalar_tac, same.2.1, same.1⟩

end fictionet_layer_ip.Counted
