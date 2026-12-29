import FictionetStack.Groups.iface_held_mtu
import IpLayer.Top.ArenaParts

/-! # The MTU an interface uses -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackDifftest

/-- The IP MTU an interface uses: the device's, up to the longest packet asked for and the longest datagram there is
(RFC 791 section 3.1). -/
def heldMtu (mtu packetBytes : Nat) : Nat := min mtu (min packetBytes 65535)

/-- `held_mtu` always answers, and answers `heldMtu`. -/
theorem held_mtu_val (mtu packetBytes : Usize) :
    ∃ used, iface.held_mtu mtu packetBytes = ok used ∧ used.val = heldMtu mtu.val packetBytes.val := by
  unfold iface.held_mtu heldMtu
  rw [IpLayerTop.length_max_eq]
  split <;> rw [Std.bind_ok] <;> split <;> exact ⟨_, rfl, by scalar_tac⟩

end StackDifftest
