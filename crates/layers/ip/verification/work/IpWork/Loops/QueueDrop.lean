import FictionetLayerIpCounted.icmp_Icmp_move_message_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.icmp_Icmp_drop_to_loop

/-! Moving stored data preserves the queue length. The queue walk is bounded
by its remaining entries and the supplied uniform cost of a move. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

theorem icmp.Icmp.move_message_sizes
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (src dst : Usize) (c : Nat)
    (run : (icmp.Icmp.move_message mem self src dst).run = ok (next, c)) :
    next.len = self.len ∧ next.size = self.size ∧ next.count = self.count := by
  unfold icmp.Icmp.move_message at run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨⟨_, _⟩, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  rw [(Counted.run_pure_ok run).1]
  exact ⟨rfl, rfl, rfl⟩

theorem icmp.Icmp.drop_to_loop_rounds_le
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hop : fictionet_core.addresses.Address) (kept j : Usize) (R : Nat)
    (moveWork : ∀ q src dst, Bounded (icmp.Icmp.move_message mem q src dst) R) :
    Bounded (icmp.Icmp.drop_to_loop mem self hop kept j)
      ((self.len.val - j.val) * (2 + 2 * icmp.Icmp.place.cost + icmp.same_hop.cost + R)) := by
  generalize hk : self.len.val - j.val = k
  induction k using Nat.strong_induction_on generalizing self kept j with
  | _ k ih =>
    subst hk
    rw [icmp.Icmp.drop_to_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j self.len (by scalar_tac)
      have hstep := Counted.mul_step (2 + 2 * icmp.Icmp.place.cost + icmp.same_hop.cost + R)
        hnxtv (by scalar_tac : j.val < self.len.val)
      have frame : ∀ q src dst c,
          (icmp.Icmp.move_message mem self src dst).run = ok (q, c) → q.len = self.len :=
        fun q src dst c h => (icmp.Icmp.move_message_sizes mem self q src dst c h).1
      have IH : ∀ q kept, q.len = self.len → Bounded
          (icmp.Icmp.drop_to_loop mem q hop kept nxt)
          ((self.len.val - nxt.val) * (2 + 2 * icmp.Icmp.place.cost + icmp.same_hop.cost + R)) := by
        intro q kept eqLen
        simpa only [eqLen] using ih (q.len.val - nxt.val) (by rw [eqLen]; scalar_tac) q kept nxt rfl
      clear ih
      simp only [icmp.Icmp.place.cost, icmp.same_hop.cost] at hstep IH
      bound_walk_split
      bound_prep
      all_goals omega
    · bound_done

end fictionet_layer_ip.Counted
