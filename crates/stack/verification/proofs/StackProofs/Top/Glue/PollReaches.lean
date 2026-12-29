import FictionetStack.Groups.Stack_reaches
import IpLayer.Top.Admission.Reaches4
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Control.PublicRecord

/-! # `reaches` is a function of IP's reading, after any public calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- Whether IP has a next hop for the path, at the clock of the last poll. -/
def reachesOf (state : p.State) : addresses.Address → addresses.Address → Bool
  | .V4 source, .V4 remote =>
    { (ipHostView state.ifaceState.stack.ip.host).toIpAdmissionView with stored := state.ifaceState.stack.last_now }.reaches4
      (core.num.U32.from_be_bytes source) (core.num.U32.from_be_bytes remote)
  | .V6 _, .V6 remote => ((ipHostView state.ifaceState.stack.ip.host).nextHop6 state.ifaceState.stack.last_now
      (core.num.U128.from_be_bytes remote)).isSome
  | _, _ => false

theorem PublicReached.reaches_eq (reached : PublicReached p state m) (source remote : addresses.Address) :
    Stack.reaches p.link.mem p.ip.mem state.ifaceState.stack source remote = ok (reachesOf state source remote) := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached.ipRel.1
  have admission := at_.inv.routed.admission_reads (ip_reads state.ifaceState.stack.ip)
  unfold Stack.reaches
  cases source <;> cases remote
  · simp only [lift, Std.bind_ok]
    exact admission.reaches4_run _ _ _
  · rfl
  · rfl
  · simp only [lift, Std.bind_ok]
    rw [show fictionet_layer_ip.Host.next_hop6_at _ _ _ _ = _ from admission.six.next_hop6_run _ _, Std.bind_ok]
    simp [reachesOf, core.option.Option.is_some]

end StackGlue.Poll
