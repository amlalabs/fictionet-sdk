import IpLayer.Top.HostAddresses
import StackProofs.Effect.Tx.Memory
import StackProofs.Top.Glue.PollInitialIfaceReadback

/-! # IP accepts valid IPv6 addresses on an interface with no IPv4 addresses -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- Native address validation accepts an IPv6-only configuration with valid
configured entries, independent of the effective MTU. -/
theorem native_addrs_valid_ipv6_only {im : IpMemory} (addrs : Slice Cidr6)
    (valid : ∀ e ∈ addrs.val, e.«prefix».val ≤ 128 ∧
      e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) :
    Ip.addrs_valid (ipMem im) (initEmptySlice Cidr4) addrs = ok true := by
  obtain ⟨answer, run, refused⟩ := IpLayerTop.addrs_valid_answers (ipMem im) (initEmptySlice Cidr4) addrs
  rw [run]
  cases answer with
  | true => rfl
  | false =>
    rcases refused.mp rfl with ⟨_, empty, _⟩ | ⟨addr, inside, bad⟩
    · exact absurd empty List.not_mem_nil
    · have := valid addr inside
      unfold IpLayerTop.NotForHosts6 at bad
      omega

#print axioms native_addrs_valid_ipv6_only

end StackGlue.Poll
