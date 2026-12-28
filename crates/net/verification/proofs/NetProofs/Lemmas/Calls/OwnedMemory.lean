import NetProofs.Lemmas.Calls.Base
import StackProofs.Top.Glue.PollNetTraceConcreteProfile

/-! # Net's heap memory is the stack proofs' heap memory -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackEffect.StorageSliceVec

set_option autoImplicit false

namespace NetCalls

/-- `OwnedUdp<ACQUIRE>`'s `BOOTSTRAP`: may a UDP socket acquire an address. -/
def bootstrapOf (acquire : Bool) : fictionet_layer_udp.Bootstrap :=
  if acquire then .Acquiring else .Off

/-- The profile of a network on the heap. -/
abbrev heap {D : Type} (acquire : Bool) (R MB : Usize) (driver : device.Device D) : PublicProfile :=
  .owned R MB driver (bootstrapOf acquire)

/-- A `Block` is written to as a `Vec` is. -/
private theorem block_as_mut (T A : Type) : fictionet_block.block.Block.Insts.CoreConvertAsMutSlice T A =
    alloc.vec.Vec.Insts.CoreConvertAsMutSlice T := by
  refine congrArg core.convert.AsMut.mk (funext fun values => ?_)
  unfold fictionet_block.block.Block.Insts.CoreConvertAsMutSlice.as_mut
  exact Std.bind_ok _ _

/-- `OwnedTcp`'s memory. -/
theorem owned_tcp (A : Type) :
    fictionet_net.iface.owned.OwnedTcp.Insts.Fictionet_stackSocketsTcpMemoryBlockTcpEntryABlockU8ABlockRunABlockConnBlockU8ABlockRunAABlockOwedA A =
      vecTcpSocketsMemory := by
  unfold fictionet_net.iface.owned.OwnedTcp.Insts.Fictionet_stackSocketsTcpMemoryBlockTcpEntryABlockU8ABlockRunABlockConnBlockU8ABlockRunAABlockOwedA
    fictionet_net.iface.owned.OwnedTcp.Insts.Fictionet_layer_tcpMemoryMemoryBlockU8ABlockRunABlockConnBlockU8ABlockRunAABlockOwedA
  simp only [block_as_mut]
  rfl

/-- `OwnedUdp<ACQUIRE>`'s memory. -/
theorem owned_udp (A : Type) (acquire : Bool) :
    fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_stackSocketsUdpMemoryBlockUdpEntryABlockMetaABlockU8ABlockSocketBlockMetaABlockU8AAAddressesArrayU324ArrayU1284 A
      acquire = vecUdpSocketsMemory (bootstrapOf acquire) := by
  have boot : fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_layer_udpMemoryMemoryBlockMetaABlockU8ABlockSocketBlockMetaABlockU8AAAddressesArrayU324ArrayU1284.BOOTSTRAP A
      acquire = bootstrapOf acquire := by
    unfold fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_layer_udpMemoryMemoryBlockMetaABlockU8ABlockSocketBlockMetaABlockU8AAAddressesArrayU324ArrayU1284.BOOTSTRAP
    rfl
  unfold fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_stackSocketsUdpMemoryBlockUdpEntryABlockMetaABlockU8ABlockSocketBlockMetaABlockU8AAAddressesArrayU324ArrayU1284
    fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_layer_udpMemoryMemoryBlockMetaABlockU8ABlockSocketBlockMetaABlockU8AAAddressesArrayU324ArrayU1284
  simp only [boot, block_as_mut]
  rfl

/-- So the heap profile's TCP memory is Net's. -/
theorem heap_tcp (A : Type) {D : Type} (acquire : Bool) (R MB : Usize) (driver : device.Device D) :
    (heap acquire R MB driver).tcp =
      fictionet_net.iface.owned.OwnedTcp.Insts.Fictionet_stackSocketsTcpMemoryBlockTcpEntryABlockU8ABlockRunABlockConnBlockU8ABlockRunAABlockOwedA A :=
  (owned_tcp A).symm

/-- And its UDP memory, for either `ACQUIRE`. -/
theorem heap_udp (A : Type) {D : Type} (acquire : Bool) (R MB : Usize) (driver : device.Device D) :
    (heap acquire R MB driver).udp =
      fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_stackSocketsUdpMemoryBlockUdpEntryABlockMetaABlockU8ABlockSocketBlockMetaABlockU8AAAddressesArrayU324ArrayU1284 A
        acquire :=
  (owned_udp A acquire).symm

end NetCalls
