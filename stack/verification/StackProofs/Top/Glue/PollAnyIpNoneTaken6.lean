import StackProofs.Top.Glue.PollAnyIpClass6
import StackProofs.Top.Glue.PollNativeIpAdmissionStack

/-! Where IPv6 takes nothing in: `any_ip` is off, there is no IPv6 route, or no IPv6 address is held. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

open IpLayerTop.IpAdmissionView in
/-- Without an IPv6 route nothing is taken in. -/
theorem _root_.IpLayerTop.IpAdmissionView.takes6_no_route {view : IpAdmissionView} (none : view.routes6 = [])
    (address : U128) : view.takes6 address = false := by
  simp [takes6, none, selectRoute6]

open IpLayerTop.IpAdmissionView in
/-- A host that holds no IPv6 address takes nothing in: no router is one of its own. -/
theorem _root_.IpLayerTop.IpAdmissionView.takes6_no_address {view : IpAdmissionView} (none : view.addresses6 = [])
    (address : U128) : view.takes6 address = false := by
  simp [takes6, show view.holds6 = fun _ => false from funext fun _ => by simp [IpAdmissionView.holds6, none]]

/-- For a destination not taken in, `for_us6` answers as it does with `any_ip` off. -/
theorem for_us6_none_taken {host : StackDifftest.StackHost R MB} {d : U128} {known : Bool}
    (fits4 : host.v4_len.val ≤ 4) (fits6 : host.v6_len.val ≤ 4)
    (none : (ipAdmissionView host).takes6 d = false)
    (off : v6.Host.for_us6 (ipMem R MB) (anyIpOff host) d = ok known) :
    v6.Host.for_us6 (ipMem R MB) host d = ok known := by
  rw [for_us6_any_ip (ipAdmissionView_reads host fits4 fits6) off, none, Bool.or_false]

#print axioms for_us6_none_taken

end StackGlue.Poll
