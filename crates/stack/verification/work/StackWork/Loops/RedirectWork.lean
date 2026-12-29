import StackWork.Loops.RevalidateHop
import FictionetLayerIpCounted.Host_take_redirect4
import FictionetLayerIpCounted.Host_keep_redirect4

/-! # Work of keeping a learned IPv4 Redirect over a configuration

`Host::take_redirect4` takes the learned Redirect off the host and asks whether
the routes still give the router it was taken for; `Host::keep_redirect4` puts it
back if it still stands. Each is a fixed number of address scans and route lookups. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

/-- Taking the Redirect, with `n` IPv4 addresses and `r` IPv4 routes. -/
noncomputable def takeRedirectCost (n r : Nat) : Nat :=
  11 + 4 * n + 3 * r

/-- Putting the Redirect back, with `n` IPv4 addresses and `r` IPv4 routes. -/
noncomputable def keepRedirectCost (n r : Nat) : Nat :=
  80 + 4 * routes.is_unicast4.cost + 36 * n + 18 * r

section
variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

/-- Whether the routes give the router: one route lookup and one address scan. -/
private theorem routes4_by_le (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (router destination : U32) (now : U64) :
    Bounded (Host.routes4_by mem self router destination now)
      (10 + 4 * self.v4_len.val + 3 * self.routes4_len.val) := by
  apply (Host.routes4_by.work mem self router destination now).mono
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero]
  omega

theorem Host.take_redirect4_work (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    Bounded (Host.take_redirect4 mem self now)
      (takeRedirectCost self.v4_len.val self.routes4_len.val) := by
  have routed := fun r d => routes4_by_le mem { self with redirect4_set := false } r d now
  simp only at routed
  unfold takeRedirectCost Host.take_redirect4
  bound_walk_split
  all_goals omega

theorem Host.keep_redirect4_work (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (redirect : Option Redirect4) :
    Bounded (Host.keep_redirect4 mem self now redirect)
      (keepRedirectCost self.v4_len.val self.routes4_len.val) := by
  have routed := fun r d => routes4_by_le mem self r d now
  have sends : ∀ a, Bounded (Host.sends_from4 mem self a)
      (12 + routes.is_unicast4.cost + 6 * self.v4_len.val + 3 * self.routes4_len.val) := fun a =>
    (Host.sends_from4.work mem self a).mono (by
      simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]; omega)
  unfold keepRedirectCost Host.keep_redirect4
  bound_walk_split
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]
    omega

end

end fictionet_layer_ip.Counted
