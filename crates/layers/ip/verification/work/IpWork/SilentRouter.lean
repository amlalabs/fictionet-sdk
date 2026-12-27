import FictionetLayerIpCounted.Ip_pass_default
import FictionetLayerIpCounted.Ip_unreachable
import IpWork.ClockCapacityFrame
import IpWork.Loops.DefaultRoute

/-! # Work of passing over a silent default router -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {self : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem Ip.pass_default.work (hop : fictionet_core.addresses.Address) :
    Bounded (Ip.pass_default mem self hop) (4 + self.host.routes4_len.val + self.host.routes6_len.val) := by
  have four := @routes.pass_default4.work
  have six := @routes.pass_default6.work
  unfold Ip.pass_default
  bound_done_split

/-- The host that gave a hop up and set its clock has the static routes it had. -/
theorem silent_routes {hop : fictionet_core.addresses.Address} {left : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {timed : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {c c' : Nat}
    (gave : (Ip.unreachable mem self hop).run = ok (left, c))
    (clocked : (Host.set_now mem left.host now).run = ok (timed, c')) :
    timed.routes4_len = self.host.routes4_len ∧ timed.routes6_len = self.host.routes6_len := by
  have gave := (Ip.unreachable.erase mem self hop left).mpr ⟨c, gave⟩
  have kept : left.host.routes4_len = self.host.routes4_len ∧ left.host.routes6_len = self.host.routes6_len := by
    unfold fictionet_layer_ip.Ip.unreachable at gave
    obtain ⟨_, -, gave⟩ := Library.bind_ok_inv gave
    obtain ⟨mid, waits, gave⟩ := Library.bind_ok_inv gave
    have same : mid.host.routes4_len = self.host.routes4_len ∧ mid.host.routes6_len = self.host.routes6_len := by
      split at waits
      · cases Library.ok_inj waits; exact ⟨rfl, rfl⟩
      · obtain ⟨_, -, waits⟩ := Library.bind_ok_inv waits
        split at waits <;> cases Library.ok_inj waits <;> exact ⟨rfl, rfl⟩
    split at gave <;> obtain ⟨_, -, gave⟩ := Library.bind_ok_inv gave <;> (try split at gave) <;>
      cases Library.ok_inj gave <;> exact same
  obtain ⟨-, -, -, four, -, -, six, -⟩ := Host.set_now_capacity_sizes mem left.host now clocked
  exact ⟨four.trans kept.1, six.trans kept.2⟩

end fictionet_layer_ip.Counted
