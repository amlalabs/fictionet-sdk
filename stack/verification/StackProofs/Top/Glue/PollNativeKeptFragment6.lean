import StackProofs.Top.Glue.PollNativeSweptGather6
import LayerIpAcceptance.Runs.Arrive6

/-! # An IPv6 fragment the host keeps

It carries data that a slot has room for, its Fragment header starts by octet 128, and its datagram has a
reassembly or a slot is free. No reason to drop it holds. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- A fragment that has been kept had no reason to be dropped. -/
theorem Kept6.no_reason {cfg : HostConfig} {q : Whole.State} {p : Bytes} {position : Nat}
    (kept : Kept6 cfg q p position) (now : Nat) : ¬ IpLayerAcceptance.Runs.FragDrop6 cfg q now p position := by
  rintro (empty | far | ⟨long, _⟩ | ⟨absent, full, _⟩)
  · exact kept.first (.inl empty)
  · exact kept.first (.inr (.inl far))
  · exact kept.first (.inr (.inr long))
  · rcases kept.place with ⟨r, held⟩ | free
    · exact absent _ held rfl
    · omega

#print axioms Kept6.no_reason

end StackGlue.Poll
