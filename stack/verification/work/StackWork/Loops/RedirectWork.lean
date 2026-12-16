import StackWork.Loops.RevalidateHop
import FictionetLayerIpCounted.Host_take_redirect4
import FictionetLayerIpCounted.v4_on_arrival_net_loop

/-! # Work of keeping a learned IPv4 Redirect over a configuration

`Host::take_redirect4` takes the learned Redirect off the host with the next
hop its path has without it; `Host::keep_redirect4` puts it back if it still
stands. Each is a fixed number of address scans and route lookups. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

/-- Taking the Redirect, with `n` IPv4 addresses and `r` IPv4 routes. -/
def takeRedirectCost (n r : Nat) : Nat := 9 + 6 * n + 2 * r

/-- Putting the Redirect back, with `n` IPv4 addresses and `r` IPv4 routes. -/
noncomputable def keepRedirectCost (n r : Nat) : Nat :=
  24 + routes.is_unicast4.cost + 14 * n + 4 * r

section
variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

/-- The next hop of an IPv4 datagram: two address scans and a route lookup. -/
private theorem next_hop4_le (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (source destination : U32) (tos : U8) (now : U64) :
    Bounded (Host.next_hop4_for_at mem self source destination tos now)
      (8 + 6 * self.v4_len.val + 2 * self.routes4_len.val) := by
  apply (Host.next_hop4_for_at.work mem self source destination tos now).mono
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]
  omega

theorem Host.take_redirect4_work (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    Bounded (Host.take_redirect4 mem self now)
      (takeRedirectCost self.v4_len.val self.routes4_len.val) := by
  have hop := fun s d t => next_hop4_le mem { self with redirect4_set := false } s d t now
  simp only at hop
  unfold takeRedirectCost Host.take_redirect4
  bound_walk_split
  all_goals omega

theorem Host.keep_redirect4_work (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (redirect : Option Redirect4) :
    Bounded (Host.keep_redirect4 mem self now redirect)
      (keepRedirectCost self.v4_len.val self.routes4_len.val) := by
  have hop := fun s d t => next_hop4_le mem self s d t now
  have sends := Host.sends_from4.work mem self
  have net := v4.on_arrival_net.work mem self
  have last := v4.broadcast_hop4.work mem self
  unfold keepRedirectCost Host.keep_redirect4
  bound_walk_split
  all_goals
    simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at *
    omega

end

end fictionet_layer_ip.Counted
