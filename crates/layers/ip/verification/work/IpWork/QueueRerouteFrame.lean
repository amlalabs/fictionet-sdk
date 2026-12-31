import IpWork.Loops.QueueReroute

/-! # Count frame of a storage-only queue update -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

theorem icmp.Icmp.reroute4_loop_frame
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (source destination : U32) (tos : U8) (gateway : U32) (j : Usize)
    (res : Ms × Mb × Usize × Usize × Usize × Usize × Usize) (cost : Nat)
    (hRun : (icmp.Icmp.reroute4_loop mem self source destination tos gateway j).run =
      ok (res, cost)) : res.2 = (self.bytes, self.count, self.most, self.size, self.start, self.len) := by
  generalize hk : self.len.val - j.val = k
  induction k using Nat.strong_induction_on generalizing self j cost with
  | _ k ih =>
    subst hk
    rw [icmp.Icmp.reroute4_loop] at hRun
    split at hRun
    · rename_i h
      have recurse : ∀ q nxt c, j + 1#usize = ok nxt →
          (icmp.Icmp.reroute4_loop mem { self with queue := q } source destination tos gateway nxt).run =
            ok (res, c) → res.2 = (self.bytes, self.count, self.most, self.size, self.start, self.len) := by
        intro q nxt c hnxt hNext
        have hv := Counted.uscalar_add_ok hnxt
        exact ih _ (by scalar_tac) { self with queue := q } nxt c hNext rfl
      clear ih
      run_walk hRun
      all_goals exact recurse _ _ _ (by assumption) hRun
    · rw [(Counted.run_pure_ok hRun).1]

theorem icmp.Icmp.reroute4_frame
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (source destination : U32) (tos : U8) (gateway : U32)
    (out : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cost : Nat)
    (hRun : (icmp.Icmp.reroute4 mem self source destination tos gateway).run =
      ok (out, cost)) : out = { self with queue := out.queue } := by
  unfold icmp.Icmp.reroute4 at hRun
  obtain ⟨_, _, _, -, hRun, -⟩ := Counted.run_bind_inv_explicit hRun
  obtain ⟨⟨_, _⟩, _, _, hLoop, hRun, -⟩ := Counted.run_bind_inv_explicit hRun
  cases icmp.Icmp.reroute4_loop_frame mem self source destination tos gateway 0#usize _ _ hLoop
  rw [(Counted.run_pure_ok hRun).1]

end fictionet_layer_ip.Counted
