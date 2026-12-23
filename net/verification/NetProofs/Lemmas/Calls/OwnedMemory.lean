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

/-- `OwnedTcp`'s memory. -/
theorem owned_tcp :
    fictionet_net.iface.owned.OwnedTcp.Insts.Fictionet_stackSocketsTcpMemoryVecTcpEntryVecU8VecRunVecConnVecU8VecRunVecOwed =
      vecTcpSocketsMemory := rfl

/-- `OwnedUdp<ACQUIRE>`'s memory. -/
theorem owned_udp (acquire : Bool) :
    fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_stackSocketsUdpMemoryVecUdpEntryVecMetaVecU8VecSocketVecMetaVecU8AddressesArrayU324ArrayU1284
      acquire = vecUdpSocketsMemory (bootstrapOf acquire) := by
  have boot : fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_layer_udpMemoryMemoryVecMetaVecU8VecSocketVecMetaVecU8AddressesArrayU324ArrayU1284.BOOTSTRAP
      acquire = bootstrapOf acquire := by
    unfold fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_layer_udpMemoryMemoryVecMetaVecU8VecSocketVecMetaVecU8AddressesArrayU324ArrayU1284.BOOTSTRAP
    rfl
  unfold fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_stackSocketsUdpMemoryVecUdpEntryVecMetaVecU8VecSocketVecMetaVecU8AddressesArrayU324ArrayU1284
    fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_layer_udpMemoryMemoryVecMetaVecU8VecSocketVecMetaVecU8AddressesArrayU324ArrayU1284
  rw [boot]
  rfl

/-- So the heap profile's TCP memory is Net's. -/
theorem heap_tcp {D : Type} (acquire : Bool) (R MB : Usize) (driver : device.Device D) :
    (heap acquire R MB driver).tcp =
      fictionet_net.iface.owned.OwnedTcp.Insts.Fictionet_stackSocketsTcpMemoryVecTcpEntryVecU8VecRunVecConnVecU8VecRunVecOwed :=
  owned_tcp.symm

/-- And its UDP memory, for either `ACQUIRE`. -/
theorem heap_udp {D : Type} (acquire : Bool) (R MB : Usize) (driver : device.Device D) :
    (heap acquire R MB driver).udp =
      fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_stackSocketsUdpMemoryVecUdpEntryVecMetaVecU8VecSocketVecMetaVecU8AddressesArrayU324ArrayU1284
        acquire :=
  (owned_udp acquire).symm

end NetCalls
