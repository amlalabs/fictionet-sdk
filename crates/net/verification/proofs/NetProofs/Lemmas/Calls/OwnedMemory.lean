import BlockProofs.Storage
import NetProofs.Acceptance.Heap
import NetProofs.Lemmas.Calls.Base
import NetProofs.Lemmas.Calls.TableSlices
import StackProofs.Lemmas.StackStorageSliceVec
import TcpLayer.Top.Clone

/-! # Net's heap memory keeps the laws the stack proofs ask for

The tables of `OwnedTcp` and of `OwnedUdp` grow, each from a heap of its own. -/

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

/-- `OwnedTcp`'s memory, whose tables grow from `later`. -/
abbrev ownedTcp {A G : Type} (later : fictionet_net.iface.heap.Heap G A) :=
  fictionet_net.iface.owned.OwnedTcp.Insts.Fictionet_stackSocketsTcpMemoryTableTcpEntryABlockU8ABlockRunAOnHeapConnBlockU8ABlockRunAAGBlockOwedA
    later

/-- `OwnedUdp<ACQUIRE>`'s memory, whose tables grow from `later`. -/
abbrev ownedUdp {A G : Type} (acquire : Bool) (later : fictionet_net.iface.heap.Heap G A) :=
  fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_stackSocketsUdpMemoryTableUdpEntryABlockMetaABlockU8AOnHeapSocketBlockMetaABlockU8AAGAddressesArrayU324ArrayU1284
    acquire later

variable {A G : Type} (acquire : Bool) (later : fictionet_net.iface.heap.Heap G A)

variable {later} in
/-- The heap may refuse more places for sent packets, at any request. -/
theorem owned_tcp_lawful (grows : NetAccept.Grows later) :
    TcpLayerTopInv.TcpStorageLaws (ownedTcp later).fictionet_layer_tcpmemoryMemoryInst where
  buf := block_lawful _ _
  runs := block_lawful _ _
  rows := rowsLawful_blanket _ _ (on_heap_lawful _ _ _) (on_heap_keeps _ _ _)
  owed := block_lawful _ _
  more rows runs :=
    have ⟨answer, heap, asked, _⟩ := grows.places _ TcpClone.run_copies rows.heap runs fictionet_layer_tcp.assemble.Run.EMPTY
    ⟨answer, { rows with heap }, Library.bind_eq_ok.mpr ⟨_, asked, rfl⟩, rfl, fun _ => rfl⟩

/-- A socket takes its memory when it opens exactly on a heap that may be asked later. -/
theorem owned_tcp_at_open : (ownedTcp later).AT_OPEN = later.LATER := by
  change fictionet_net.iface.owned.OwnedTcp.Insts.Fictionet_stackSocketsTcpMemoryTableTcpEntryABlockU8ABlockRunAOnHeapConnBlockU8ABlockRunAAGBlockOwedA.AT_OPEN
    later = _
  rw [fictionet_net.iface.owned.OwnedTcp.Insts.Fictionet_stackSocketsTcpMemoryTableTcpEntryABlockU8ABlockRunAOnHeapConnBlockU8ABlockRunAAGBlockOwedA.AT_OPEN]

/-- And so for a UDP socket. -/
theorem owned_udp_at_open : (ownedUdp acquire later).AT_OPEN = later.LATER := by
  change fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_stackSocketsUdpMemoryTableUdpEntryABlockMetaABlockU8AOnHeapSocketBlockMetaABlockU8AAGAddressesArrayU324ArrayU1284.AT_OPEN
    acquire later = _
  rw [fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_stackSocketsUdpMemoryTableUdpEntryABlockMetaABlockU8AOnHeapSocketBlockMetaABlockU8AAGAddressesArrayU324ArrayU1284.AT_OPEN]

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
