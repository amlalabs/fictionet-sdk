import IpWork.Loops.QueueReroute

/-! # Count frame of a storage-only queue update -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

def queueTupleLen (res : Ms × Mb × Usize × Usize × Usize × Usize) : Usize :=
  let scalars := res.2.2
  let startLen := scalars.2.2
  startLen.2

theorem icmp.Icmp.reroute4_loop_len
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (source destination : U32) (tos : U8) (gateway : U32) (j : Usize)
    (res : Ms × Mb × Usize × Usize × Usize × Usize) (cost : Nat)
    (hRun : (icmp.Icmp.reroute4_loop mem self source destination tos gateway j).run =
      ok (res, cost)) : queueTupleLen res = self.len := by
  generalize hk : self.len.val - j.val = k
  induction k using Nat.strong_induction_on generalizing self j cost with
  | _ k ih =>
    subst hk
    rw [icmp.Icmp.reroute4_loop] at hRun
    split at hRun
    · rename_i h
      have recurse : ∀ q nxt c, j + 1#usize = ok nxt →
          (icmp.Icmp.reroute4_loop mem { self with queue := q } source destination tos gateway nxt).run =
            ok (res, c) → queueTupleLen res = self.len := by
        intro q nxt c hnxt hNext
        have hv := Counted.uscalar_add_ok hnxt
        exact ih _ (by scalar_tac) { self with queue := q } nxt c hNext rfl
      clear ih
      repeat first
      | exact recurse _ _ _ (Counted.run_lift_ok (by assumption)) hRun
      | obtain ⟨_, _, _, hr, hRun, -⟩ := Counted.run_bind_inv_explicit hRun
      | simp only [Counted.c_pure_bind_value] at hRun
      | split at hRun
    · rw [(Counted.run_pure_ok hRun).1]
      rfl

theorem icmp.Icmp.reroute4_len
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (source destination : U32) (tos : U8) (gateway : U32)
    (out : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cost : Nat)
    (hRun : (icmp.Icmp.reroute4 mem self source destination tos gateway).run =
      ok (out, cost)) : out.len = self.len := by
  unfold icmp.Icmp.reroute4 at hRun
  obtain ⟨_, _, _, -, hRun, -⟩ := Counted.run_bind_inv_explicit hRun
  obtain ⟨result, c, _, hLoop, hRun, -⟩ := Counted.run_bind_inv_explicit hRun
  have hf := icmp.Icmp.reroute4_loop_len mem self source destination tos gateway
    0#usize result c hLoop
  rcases result with ⟨queue, rest⟩
  rcases rest with ⟨bytes, rest⟩
  rcases rest with ⟨count, rest⟩
  rcases rest with ⟨size, rest⟩
  rcases rest with ⟨start, len⟩
  rw [(Counted.run_pure_ok hRun).1]
  exact hf

end fictionet_layer_ip.Counted
