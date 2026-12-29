import BlockProofs.Storage
import NetProofs.Lemmas.Calls.Base
import NetProofs.Lemmas.Calls.TableSlices
import StackProofs.Lemmas.StackStorageSliceVec

/-! # Net's heap memory keeps the laws the stack proofs ask for

`OwnedTcp`'s memory is the one the stack proofs have for vectors. `OwnedUdp`'s is not: its tables grow. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open BlockProofs (block_as_mut)
open Machines.Storage StackGlue.Poll StackEffect.StorageSliceVec

set_option autoImplicit false

namespace NetCalls

/-- `OwnedUdp<ACQUIRE>`'s `BOOTSTRAP`: may a UDP socket acquire an address. -/
def bootstrapOf (acquire : Bool) : fictionet_layer_udp.Bootstrap :=
  if acquire then .Acquiring else .Off

private theorem block_lawful (T A : Type) : SliceLawful (fictionet_block.block.Block.Insts.CoreConvertAsRefSlice T A)
    (fictionet_block.block.Block.Insts.CoreConvertAsMutSlice T A) := by
  rw [block_as_mut]
  exact sliceLawful_vec T

/-- `OwnedTcp`'s memory. -/
theorem owned_tcp (A : Type) :
    fictionet_net.iface.owned.OwnedTcp.Insts.Fictionet_stackSocketsTcpMemoryBlockTcpEntryABlockU8ABlockRunABlockConnBlockU8ABlockRunAABlockOwedA A =
      vecTcpSocketsMemory := by
  unfold fictionet_net.iface.owned.OwnedTcp.Insts.Fictionet_stackSocketsTcpMemoryBlockTcpEntryABlockU8ABlockRunABlockConnBlockU8ABlockRunAABlockOwedA
    fictionet_net.iface.owned.OwnedTcp.Insts.Fictionet_layer_tcpMemoryMemoryBlockU8ABlockRunABlockConnBlockU8ABlockRunAABlockOwedA
  simp only [block_as_mut]
  rfl

/-- `OwnedUdp<ACQUIRE>`'s memory, whose tables grow from `later`. -/
abbrev ownedUdp {A G : Type} (acquire : Bool) (later : fictionet_net.iface.heap.Heap G A) :=
  fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_stackSocketsUdpMemoryTableUdpEntryABlockMetaABlockU8AOnHeapSocketBlockMetaABlockU8AAGAddressesArrayU324ArrayU1284
    acquire later

variable {A G : Type} (acquire : Bool) (later : fictionet_net.iface.heap.Heap G A)

theorem owned_udp_bootstrap :
    (ownedUdp acquire later).fictionet_layer_udpmemoryMemoryInst.BOOTSTRAP = ok (bootstrapOf acquire) := by
  refine congrArg ok ?_
  unfold fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_layer_udpMemoryMemoryBlockMetaABlockU8AOnHeapSocketBlockMetaABlockU8AAGAddressesArrayU324ArrayU1284.BOOTSTRAP
  rfl

theorem owned_udp_lawful : UdpStorageLaws (ownedUdp acquire later).fictionet_layer_udpmemoryMemoryInst where
  metas := block_lawful _ _
  payload := block_lawful _ _
  rows := rowsLawful_blanket _ _ (on_heap_lawful _ _ _) (on_heap_keeps _ _ _)

/-- The interface's list of addresses is the one UDP reads. -/
theorem owned_udp_addresses {held next addresses : UdpAddresses}
    (run : (ownedUdp acquire later).set_addresses held next = ok addresses) : addresses = next :=
  have made : (ownedUdp acquire later).set_addresses held next = ok next := rfl
  Library.ok_inj (run.symm.trans made)

end NetCalls
