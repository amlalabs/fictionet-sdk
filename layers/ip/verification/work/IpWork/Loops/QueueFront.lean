import FictionetLayerIpCounted.icmp_Icmp_pop
import CoreProofs.Lemmas.CountedBound
import FictionetLayerIpCounted.icmp_Icmp_front_fitting_loop

/-! Each recursive queue round removes one entry. The bound is conditional
on a uniform bound for the external reader's counted work. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

theorem icmp.Icmp.pop_len_positive
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Nat)
    (positive : 0 < self.len.val) (run : (icmp.Icmp.pop mem self).run = ok (next, c)) :
    next.len.val + 1 = self.len.val := by
  unfold icmp.Icmp.pop at run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  have nonzero : self.len ≠ 0#usize := by scalar_tac
  rw [ite_eq_right nonzero] at run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  split at run <;>
    obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run <;>
    obtain ⟨_, _, _, hn, run, -⟩ := Counted.run_bind_inv_explicit run <;>
    have hv := Counted.uscalar_sub_ok (Counted.run_lift_ok hn) <;>
    rw [(Counted.run_pure_ok run).1] <;> dsimp only <;> scalar_tac

theorem icmp.Icmp.front_fitting_loop_rounds_le
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (pmtu6 : Slice Pmtu6) (link : U32) (now expiry : U64) (R : Nat)
    (readerWork : ∀ bytes, Bounded (fictionet_proto_ip.Counted.ipv6.fixed bytes) R) :
    Bounded (icmp.Icmp.front_fitting_loop mem self pmtu6 link now expiry)
      (self.len.val * (1 + icmp.Icmp.first_bytes.cost + R + path_payload6.cost +
        icmp.Icmp.front.cost + icmp.Icmp.pop.cost)) := by
  let roundCost := 1 + icmp.Icmp.first_bytes.cost + R + path_payload6.cost +
    icmp.Icmp.front.cost + icmp.Icmp.pop.cost
  change Bounded _ (self.len.val * roundCost)
  generalize hk : self.len.val = k
  induction k using Nat.strong_induction_on generalizing self with
  | _ k ih =>
    subst hk
    rw [icmp.Icmp.front_fitting_loop]
    bound_ite
    · rename_i h
      have hpos : 0 < self.len.val := by scalar_tac
      have hstep : self.len.val * roundCost = (self.len.val - 1) * roundCost + roundCost := by
        simpa only [Nat.sub_zero] using Counted.mul_step (n := self.len.val) (a := 0) (b := 1)
          roundCost rfl hpos
      have frame : ∀ q c, (icmp.Icmp.pop mem self).run = ok (q, c) →
          q.len.val + 1 = self.len.val :=
        fun q c h => icmp.Icmp.pop_len_positive mem self q c hpos h
      have IH : ∀ q, q.len.val + 1 = self.len.val → Bounded
          (icmp.Icmp.front_fitting_loop mem q pmtu6 link now expiry)
          ((self.len.val - 1) * roundCost) := by
        intro q hq
        have eqLen : q.len.val = self.len.val - 1 := by omega
        simpa only [eqLen] using ih q.len.val (by omega) q rfl
      clear ih
      unfold roundCost at hstep ⊢ IH
      simp only [icmp.Icmp.first_bytes.cost, path_payload6.cost, icmp.Icmp.front.cost,
        icmp.Icmp.pop.cost] at hstep IH
      bound_walk_split
      bound_prep
      all_goals omega
    · bound_done

end fictionet_layer_ip.Counted
