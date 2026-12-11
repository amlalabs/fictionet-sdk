import StackProofs.Lemmas.Driven.Hyps

/-! # `Own` after a call that ran the link and IP

`own_after`: a call that keeps the stack's time and the device MTU, keeps
what `Own` reads of the link and of IP (`LinkOwnKept`, `IpOwnKept`) and syncs
the stack's link deadline keeps `Own`, through its frame (`own_frame`). -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}

/-- **`Own` after the link and IP ran.** -/
theorem own_after {s s' : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} (o : Own s)
    (hn : s'.stack.last_now = s.stack.last_now) (hmtu : s'.up.device_ip_mtu = s.up.device_ip_mtu)
    (lk : LinkOwnKept s.stack.link s'.stack.link s.stack.last_now)
    (ko : IpOwnKept s.stack.ip s'.stack.ip s.stack.last_now)
    (due : s'.stack.link_due.val = min s'.stack.link.due.val s'.stack.link.arp_due.val) : Own s' := by
  obtain ⟨med, dmtu, ndm, clk⟩ := lk
  refine own_frame o [.linkDue, .linkTimers, .medium, .linkNow, .linkMtus, .ipMtu, .ipNow] ?_ ?_
  · own_same
  · own_rest
    case link_due => exact due
    case link_clock =>
      intro he
      rw [hn]
      exact clk (med ▸ he) (o.link_clock (med ▸ he))
    case device_mtu =>
      rw [hmtu, ko.1]
      exact o.device_mtu
    case ip_fits_link =>
      intro hi
      have hi0 : s.stack.link.medium = .Ip := med ▸ hi
      rw [dmtu, ndm hi0, ko.1]
      exact o.ip_fits_link hi0
    case ip_clock =>
      rw [hn]
      exact ko.2 o.ip_clock

end StackDriven
