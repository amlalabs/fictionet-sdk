import IpWork.Loops.QueueFront
import IpWork.QueueFrontCalls

/-! # Configured queue width is preserved by abstract queue scans -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

theorem icmp.Icmp.pop_size
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Nat)
    (run : (icmp.Icmp.pop mem self).run = ok (next, c)) :
    next.size = self.size := by
  unfold icmp.Icmp.pop at run
  run_walk run
  all_goals rw [(Counted.run_pure_value_ok run).1]

theorem icmp.Icmp.front_fitting_loop_size
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (pmtu6 : Slice Pmtu6) (link : U32) (now expiry : U64)
    (out : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)) ×
      Ms × Mb × Usize × Usize × Usize × Usize) (cost : Nat)
    (run : (icmp.Icmp.front_fitting_loop mem self pmtu6 link now expiry).run = ok (out, cost)) :
    out.2.2.2.2.1 = self.size := by
  generalize hk : self.len.val = k
  induction k using Nat.strong_induction_on generalizing self cost with
  | _ k ih =>
    subst hk
    rw [icmp.Icmp.front_fitting_loop] at run
    split at run
    · rename_i h
      have hpos : 0 < self.len.val := by scalar_tac
      run_walk run
      all_goals
        first
        | rw [(Counted.run_pure_value_ok run).1]
        | have hlen := icmp.Icmp.pop_len_positive mem self _ _ hpos (by assumption)
          have hs := icmp.Icmp.pop_size mem self _ _ (by assumption)
          exact (ih _ (by omega) _ _ run rfl).trans hs
    · rw [(Counted.run_pure_value_ok run).1]

theorem icmp.Icmp.front_fitting_size
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (pmtu6 : Slice Pmtu6) (link : U32) (clock : U64 × U64)
    (out : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)) ×
      icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cost : Nat)
    (run : (icmp.Icmp.front_fitting mem self pmtu6 link clock).run = ok (out, cost)) :
    out.2.size = self.size := by
  rcases clock with ⟨now, expiry⟩
  unfold icmp.Icmp.front_fitting at run
  run_walk run
  rw [(Counted.run_pure_value_ok run).1]
  exact icmp.Icmp.front_fitting_loop_size mem self pmtu6 link now expiry _ _ (by assumption)

end fictionet_layer_ip.Counted
