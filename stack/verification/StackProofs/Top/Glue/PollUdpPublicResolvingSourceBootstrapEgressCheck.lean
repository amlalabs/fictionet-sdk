import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressFrame
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapRowCheck
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietHeads
import UdpLayer.Top.UnsendableDropped

/-! # A first datagram that may not go -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec UdpEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
variable {mem : memory.Memory UM U P Rows Addr}

/-- A record's native entry is as long as its payload. -/
theorem BootstrapUdpEntry.length {q : Queue U P} {occ : BootstrapUdpOccurrence} {check : SourceCheck} {m : Meta}
    {es : List Meta} {met : Slice Meta} {pay : Slice U8} (entry : BootstrapUdpEntry occ check pay.val m)
    (view : UdpTxView mem q es met pay) (there : m ∈ es) : m.len.val = occ.payload.length := by
  have inside := UdpRing.layout_bounds view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, there, rfl⟩)
  have octets := congrArg List.length entry.octetsEq
  rw [octetsOf, List.length_take, List.length_drop] at octets
  have whole : pay.val.length = pay.length := rfl
  simp only [UdpQueue.run] at inside
  omega

end StackGlue.Poll
