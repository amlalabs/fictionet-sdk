import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollEgressState
import StackProofs.Top.Glue.PollEntryRoutesFactor
import StackProofs.Top.Glue.PollReceivePrep

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `Stack.configure` preserves `LowerStackReady` and `last_now`
unconditionally, whether configuration is accepted or rejected. -/
theorem stack_configure_keeps_ready
    {st st' : stackOn! lm R MB}
    {addrs4 : Std.Array fictionet_layer_ip.Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Std.Array fictionet_layer_ip.Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} {applied : Bool}
    (hCfg : Stack.configure lm.mem st addrs4 n4 addrs6 n6 routing = ok (applied, st'))
    (hReady : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  cases applied with
  | false =>
    rw [(stack_configure_native_refused hCfg).1]
    exact ⟨hReady, rfl⟩
  | true =>
    obtain ⟨_, linkStable, ipStable, _, clock⟩ := stack_configure_factor hCfg
    have due := ((stack_configure_return_fields hCfg).2 rfl).2.2.1
    have linkClock : st'.link.now.val ≤ st'.last_now.val := by
      rw [linkStable.2.1, clock]
      exact hReady.linkClock
    have ipClock : st'.ip.host.now.val ≤ st'.last_now.val := by
      have early := hReady.ipClock
      have callTime := Machines.callNow_val st.last_now
      rw [ipStable.now, clock, clocked_now]
      omega
    exact ⟨⟨due, linkClock, ipClock⟩, clock⟩

#print axioms stack_configure_keeps_ready

end StackGlue.Poll
