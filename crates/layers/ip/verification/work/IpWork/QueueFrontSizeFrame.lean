import IpWork.QueueFrontCalls

/-! # Dropping the messages too long for their paths adds none and keeps the size of the places -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

private theorem icmp.Icmp.drop_unfitting_loop_frame
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (pmtu6 : Slice Pmtu6) (link : U32) (now expiry : U64) (dropped : Bool)
    (out : Bool × Ms × Mb × Usize × Usize × Usize × Usize) (cost : Nat)
    (run : (icmp.Icmp.drop_unfitting_loop mem self pmtu6 link now expiry dropped).run = ok (out, cost)) :
    out.2.2.2.2.2.2.val ≤ self.len.val ∧ out.2.2.2.2.1 = self.size := by
  generalize hk : self.len.val = k
  induction k using Nat.strong_induction_on generalizing self dropped cost with
  | _ k ih =>
    subst hk
    rw [icmp.Icmp.drop_unfitting_loop] at run
    run_walk run
    all_goals
      first
      | rw [(Counted.run_pure_value_ok run).1]; exact ⟨le_rfl, rfl⟩
      | obtain ⟨less, size⟩ := icmp.Icmp.drop_message_frame mem self _ _ (by assumption)
        obtain ⟨less', size'⟩ := ih _ (by omega) _ _ _ run rfl
        exact ⟨by omega, size'.trans size⟩

theorem icmp.Icmp.drop_unfitting_frame
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (pmtu6 : Slice Pmtu6) (link : U32) (clock : U64 × U64)
    (out : Bool × icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cost : Nat)
    (run : (icmp.Icmp.drop_unfitting mem self pmtu6 link clock).run = ok (out, cost)) :
    out.2.len.val ≤ self.len.val ∧ out.2.size = self.size := by
  rcases clock with ⟨now, expiry⟩
  unfold icmp.Icmp.drop_unfitting at run
  run_walk run
  rw [(Counted.run_pure_value_ok run).1]
  exact icmp.Icmp.drop_unfitting_loop_frame mem self pmtu6 link now expiry false _ _ (by assumption)

end fictionet_layer_ip.Counted
