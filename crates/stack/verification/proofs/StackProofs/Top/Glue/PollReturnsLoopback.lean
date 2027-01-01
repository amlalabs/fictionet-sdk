import StackProofs.Top.Glue.PollBareIpLoopbackDevice
import StackProofs.Top.Glue.PollReturnsWhole

/-! # With the loopback device the polls return with nothing asked

So what `PublicAsk.Served` asks of a device can be met, for a frame of any length. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackGlue.Poll

theorem bareIpLoopback_receives : DeviceReceives bareIpLoopbackDevice (fun _ => True) (·.queue.length) where
  receive := by
    intro dev _ _
    refine ⟨_, _, rfl, fun _ => trivial, fun some_ => ⟨_, rfl, trivial, ?_⟩⟩
    cases queue : dev.queue with
    | nil => rw [queue] at some_; exact (some_ rfl).elim
    | cons _ rest => simp

theorem bareIpLoopback_sends (most : Nat) : DeviceSends bareIpLoopbackDevice (fun _ => True) most where
  transmit := fun _ _ _ _ => ⟨_, _, rfl, fun _ => trivial, fun _ _ _ _ _ => ⟨_, rfl, trivial⟩⟩

/-- The crate's own memories over the loopback: `poll` returns after any sequence of calls. -/
theorem loopback_poll_returns {im : IpMemory} {boot : fictionet_layer_udp.Bootstrap}
    {initial final : (PublicProfile.owned im bareIpLoopbackDevice boot).State} (start : PublicNetStart _ initial)
    (calls : PublicTrace _ initial final) (timestamp : fictionet_core.Time) :
    (PublicAsk.poll timestamp : PublicAsk (.owned im bareIpLoopbackDevice boot)).Returns final :=
  public_net_calls_return start calls _ ⟨addressesSet_owned im _ boot, _, _, bareIpLoopback_receives,
    bareIpLoopback_sends _, trivial⟩

#print axioms loopback_poll_returns

end StackGlue.Poll
