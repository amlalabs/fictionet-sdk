import CoreProofs.Lemmas.StorageSliceVec
import FictionetLayerIp.Groups.Df
import FictionetStack.Groups.sockets_ListenEndpoint
import FictionetStack.Groups.sockets_Use
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import UdpLayer.Lemmas.Rfc.ReceiveQueue
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Inv.Sim

/-! # Concrete borrowed (`&mut [T]`) and owned (`Vec<T>`) stack storage laws

Builds the exact IP, TCP, UDP, and `SocketSet` storage dictionaries that
`net/src/iface/arenas.rs` (`BorrowTcp`, `BorrowUdp`),
`net/src/iface/owned.rs` (`OwnedTcp`, `OwnedUdp`), and `stack/src/compose.rs`
instantiate over borrowed `&mut [T]` and owned `alloc::vec::Vec<T>`, and
discharges every storage-law hypothesis required by the IP, TCP, UDP, `stack`,
and `net` top theorems. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines.Storage
open scoped TcpLayerTop

set_option autoImplicit false

namespace StackEffect.StorageSliceVec

/-- All ten `SliceLawful` hypotheses required of an IP layer `memory.Memory`
by `ip_meets_rfc` and the four-layer `HeadlineJoin` theorems. -/
structure IpStorageLaws
    {MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  addrs4 : SliceLawful mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
    mem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst
  addrs6 : SliceLawful mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
    mem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst
  routes4 : SliceLawful mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
    mem.coreconvertAsMutSelf_Routes4SliceRoute4Inst
  routes6 : SliceLawful mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
    mem.coreconvertAsMutSelf_Routes6SliceRoute6Inst
  slots : SliceLawful mem.coreconvertAsRefSelf_SlotsSliceSlotInst
    mem.coreconvertAsMutSelf_SlotsSliceSlotInst
  reasm : SliceLawful mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
    mem.coreconvertAsMutSelf_ReassemblySliceU8Inst
  msgs : SliceLawful mem.coreconvertAsRefSelf_MessagesSliceMessageInst
    mem.coreconvertAsMutSelf_MessagesSliceMessageInst
  msgBytes : SliceLawful mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
    mem.coreconvertAsMutSelf_MessageBytesSliceU8Inst
  pmtu4 : SliceLawful mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
    mem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst
  pmtu6 : SliceLawful mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
    mem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst

/-- All storage laws required of a UDP layer `memory.Memory` by
`udp_meets_rfc`, `net_meets_rfc*`, `HeadlineJoin`, and report-drain lemmas. -/
structure UdpStorageLaws
    {MU Meta Payload Rows Addresses : Type}
    (mem : fictionet_layer_udp.memory.Memory MU Meta Payload Rows Addresses) : Prop where
  metas : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst
  payload : SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst
  rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Standard fixed-array UDP local address list used by both `BorrowUdp` and
`OwnedUdp` (`fictionet_layer_udp::Addresses`). -/
abbrev UdpAddresses :=
  fictionet_layer_udp.memory.Addresses (Array U32 4#usize) (Array U128 4#usize)

/-- `AddressList` dictionary for `UdpAddresses`. -/
def udpAddressListInst : fictionet_layer_udp.memory.AddressList UdpAddresses :=
  fictionet_layer_udp.memory.Addresses.Insts.Fictionet_layer_udpMemoryAddressList
    (Array.Insts.CoreConvertAsRefSlice U32 4#usize)
    (Array.Insts.CoreConvertAsRefSlice U128 4#usize)

section BorrowedMutSlice

/-- Borrowed `&mut [T]` IP layer `memory.Memory`. -/
def borrowIpMemory :
    fictionet_layer_ip.memory.Memory Unit
      (Slice fictionet_layer_ip.Cidr4)
      (Slice fictionet_layer_ip.Cidr6)
      (Slice fictionet_layer_ip.routes.Route4)
      (Slice fictionet_layer_ip.routes.Route6)
      (Slice fictionet_layer_ip.reasm.Slot)
      (Slice U8)
      (Slice fictionet_layer_ip.icmp.Message)
      (Slice U8)
      (Slice fictionet_layer_ip.PathMtu4)
      (Slice fictionet_layer_ip.Pmtu6) where
  coreconvertAsRefSelf_Addresses4SliceCidr4Inst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_Addresses4SliceCidr4Inst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)
  coreconvertAsRefSelf_Addresses6SliceCidr6Inst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_Addresses6SliceCidr6Inst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)
  coreconvertAsRefSelf_Routes4SliceRoute4Inst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_Routes4SliceRoute4Inst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)
  coreconvertAsRefSelf_Routes6SliceRoute6Inst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_Routes6SliceRoute6Inst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)
  coreconvertAsRefSelf_SlotsSliceSlotInst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_SlotsSliceSlotInst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)
  coreconvertAsRefSelf_ReassemblySliceU8Inst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_ReassemblySliceU8Inst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)
  coreconvertAsRefSelf_MessagesSliceMessageInst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_MessagesSliceMessageInst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)
  coreconvertAsRefSelf_MessageBytesSliceU8Inst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_MessageBytesSliceU8Inst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)
  coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)
  coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)

/-- Borrowed `&mut [T]` TCP layer `memory.Memory` matching `BorrowTcp<'a>`. -/
def borrowTcpMemory :
    fictionet_layer_tcp.memory.Memory Unit
      (Slice U8)
      (Slice fictionet_layer_tcp.assemble.Run)
      (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
      (Slice fictionet_layer_tcp.Owed) where
  coreconvertAsRefSelf_BufferSliceU8Inst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_BufferSliceU8Inst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)
  coreconvertAsRefSelf_RunsSliceRunInst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_RunsSliceRunInst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)
  fictionet_corelayerPlacesSelf_RowsConnInst :=
    layer.Places.Blanket
      (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _))
      (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _))
  coreconvertAsRefSelf_OwedSliceOwedInst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_OwedSliceOwedInst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)

/-- Borrowed `&mut [T]` UDP layer `memory.Memory` matching
`BorrowUdp<'a, ACQUIRE>`. -/
def borrowUdpMemory (boot : fictionet_layer_udp.Bootstrap) :
    fictionet_layer_udp.memory.Memory Unit
      (Slice fictionet_layer_udp.Meta)
      (Slice U8)
      (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8)))
      UdpAddresses where
  BOOTSTRAP := ok boot
  coreconvertAsRefSelf_MetaSliceMetaInst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_MetaSliceMetaInst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)
  coreconvertAsRefSelf_PayloadSliceU8Inst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_PayloadSliceU8Inst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)
  fictionet_corelayerRowsSelf_RowsSocketInst :=
    layer.Rows.Blanket
      (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _))
      (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _))
  AddressListInst := udpAddressListInst

/-- Borrowed `&mut [T]` `sockets.TcpMemory` matching `BorrowTcp<'a>`. -/
def borrowTcpSocketsMemory :
    sockets.TcpMemory Unit
      (Slice sockets.TcpEntry)
      (Slice U8)
      (Slice fictionet_layer_tcp.assemble.Run)
      (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
      (Slice fictionet_layer_tcp.Owed) where
  fictionet_layer_tcpmemoryMemoryInst := borrowTcpMemory
  coreconvertAsRefSelf_EntriesSliceTcpEntryInst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_EntriesSliceTcpEntryInst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)

/-- Borrowed `&mut [T]` `sockets.UdpMemory` matching `BorrowUdp<'a, ACQUIRE>`. -/
def borrowUdpSocketsMemory (boot : fictionet_layer_udp.Bootstrap) :
    sockets.UdpMemory Unit
      (Slice sockets.UdpEntry)
      (Slice fictionet_layer_udp.Meta)
      (Slice U8)
      (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8)))
      UdpAddresses where
  fictionet_layer_udpmemoryMemoryInst := borrowUdpMemory boot
  coreconvertAsRefSelf_EntriesSliceUdpEntryInst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_EntriesSliceUdpEntryInst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)
  set_addresses _ next := ok next

theorem borrowIpStorageLaws : IpStorageLaws borrowIpMemory where
  addrs4 := sliceLawful_mutSlice _
  addrs6 := sliceLawful_mutSlice _
  routes4 := sliceLawful_mutSlice _
  routes6 := sliceLawful_mutSlice _
  slots := sliceLawful_mutSlice _
  reasm := sliceLawful_mutSlice _
  msgs := sliceLawful_mutSlice _
  msgBytes := sliceLawful_mutSlice _
  pmtu4 := sliceLawful_mutSlice _
  pmtu6 := sliceLawful_mutSlice _

theorem borrowTcpStorageLaws : TcpLayerTopInv.TcpStorageLaws borrowTcpMemory where
  buf := sliceLawful_mutSlice _
  runs := sliceLawful_mutSlice _
  rows := rowsLawful_mutSlice _
  owed := sliceLawful_mutSlice _

theorem borrowTcpPlacesLawful :
    PlacesLawful borrowTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst :=
  placesLawful_mutSlice _

def borrowTcpPoolLawfulOwed :
    PoolProofs.Lawful borrowTcpMemory.coreconvertAsRefSelf_OwedSliceOwedInst
      borrowTcpMemory.coreconvertAsMutSelf_OwedSliceOwedInst :=
  PoolProofs.mutSliceLawful _

theorem borrowTcpLawfulOwed : lawfulOwedN borrowTcpMemory :=
  ⟨borrowTcpPoolLawfulOwed.view, borrowTcpPoolLawfulOwed.as_ref, borrowTcpPoolLawfulOwed.as_mut⟩

theorem borrowTcpRowsOk :
    rowsOkN borrowTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst :=
  rowsLawful_mutSlice _

theorem borrowTcpEntriesLawful :
    SliceLawful borrowTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      borrowTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst :=
  sliceLawful_mutSlice _

theorem borrowUdpStorageLaws (boot : fictionet_layer_udp.Bootstrap) :
    UdpStorageLaws (borrowUdpMemory boot) where
  metas := sliceLawful_mutSlice _
  payload := sliceLawful_mutSlice _
  rows := rowsLawful_mutSlice _

theorem borrowUdpLayerRfcLawfulMeta (boot : fictionet_layer_udp.Bootstrap) :
    UdpLayerRfc.Lawful (borrowUdpMemory boot).coreconvertAsRefSelf_MetaSliceMetaInst
      (borrowUdpMemory boot).coreconvertAsMutSelf_MetaSliceMetaInst :=
  UdpLayerRfc.Lawful.of_chain (sliceLawful_mutSlice _)

theorem borrowUdpLayerRfcLawfulPayload (boot : fictionet_layer_udp.Bootstrap) :
    UdpLayerRfc.Lawful (borrowUdpMemory boot).coreconvertAsRefSelf_PayloadSliceU8Inst
      (borrowUdpMemory boot).coreconvertAsMutSelf_PayloadSliceU8Inst :=
  UdpLayerRfc.Lawful.of_chain (sliceLawful_mutSlice _)

theorem borrowUdpSimRowsOk (boot : fictionet_layer_udp.Bootstrap) :
    UdpLayerSim.RowsOk (borrowUdpMemory boot).fictionet_corelayerRowsSelf_RowsSocketInst := by
  obtain ⟨hagree, hwrite, hpast, hnone⟩ := (borrowUdpStorageLaws boot).rows
  exact { law := UdpLayerRfc.RowsLaw.of_chain _ ⟨hagree, hwrite⟩, past := hpast, none_back := hnone }

theorem borrowUdpEntriesLawful (boot : fictionet_layer_udp.Bootstrap) :
    SliceLawful (borrowUdpSocketsMemory boot).coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      (borrowUdpSocketsMemory boot).coreconvertAsMutSelf_EntriesSliceUdpEntryInst :=
  sliceLawful_mutSlice _

end BorrowedMutSlice

section OwnedVec

/-- Owned `Vec<T>` IP layer `memory.Memory` matching `stack/src/compose.rs`
and `net/src/lib.rs`. -/
def vecIpMemory :
    fictionet_layer_ip.memory.Memory Unit
      (alloc.vec.Vec fictionet_layer_ip.Cidr4)
      (alloc.vec.Vec fictionet_layer_ip.Cidr6)
      (alloc.vec.Vec fictionet_layer_ip.routes.Route4)
      (alloc.vec.Vec fictionet_layer_ip.routes.Route6)
      (alloc.vec.Vec fictionet_layer_ip.reasm.Slot)
      (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_ip.icmp.Message)
      (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_ip.PathMtu4)
      (alloc.vec.Vec fictionet_layer_ip.Pmtu6) where
  coreconvertAsRefSelf_Addresses4SliceCidr4Inst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_Addresses4SliceCidr4Inst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  coreconvertAsRefSelf_Addresses6SliceCidr6Inst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_Addresses6SliceCidr6Inst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  coreconvertAsRefSelf_Routes4SliceRoute4Inst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_Routes4SliceRoute4Inst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  coreconvertAsRefSelf_Routes6SliceRoute6Inst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_Routes6SliceRoute6Inst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  coreconvertAsRefSelf_SlotsSliceSlotInst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_SlotsSliceSlotInst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  coreconvertAsRefSelf_ReassemblySliceU8Inst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_ReassemblySliceU8Inst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  coreconvertAsRefSelf_MessagesSliceMessageInst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_MessagesSliceMessageInst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  coreconvertAsRefSelf_MessageBytesSliceU8Inst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_MessageBytesSliceU8Inst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _

/-- Owned `Vec<T>` TCP layer `memory.Memory` matching `OwnedTcp`. -/
def vecTcpMemory :
    fictionet_layer_tcp.memory.Memory Unit
      (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
      (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
        (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
      (alloc.vec.Vec fictionet_layer_tcp.Owed) where
  coreconvertAsRefSelf_BufferSliceU8Inst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_BufferSliceU8Inst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  coreconvertAsRefSelf_RunsSliceRunInst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_RunsSliceRunInst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  fictionet_corelayerPlacesSelf_RowsConnInst :=
    layer.Places.Blanket
      (alloc.vec.Vec.Insts.CoreConvertAsRefSlice _)
      (alloc.vec.Vec.Insts.CoreConvertAsMutSlice _)
  coreconvertAsRefSelf_OwedSliceOwedInst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_OwedSliceOwedInst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _

/-- Owned `Vec<T>` UDP layer `memory.Memory` matching `OwnedUdp<ACQUIRE>`. -/
def vecUdpMemory (boot : fictionet_layer_udp.Bootstrap) :
    fictionet_layer_udp.memory.Memory Unit
      (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8)
      (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
        (alloc.vec.Vec U8)))
      UdpAddresses where
  BOOTSTRAP := ok boot
  coreconvertAsRefSelf_MetaSliceMetaInst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_MetaSliceMetaInst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  coreconvertAsRefSelf_PayloadSliceU8Inst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_PayloadSliceU8Inst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  fictionet_corelayerRowsSelf_RowsSocketInst :=
    layer.Rows.Blanket
      (alloc.vec.Vec.Insts.CoreConvertAsRefSlice _)
      (alloc.vec.Vec.Insts.CoreConvertAsMutSlice _)
  AddressListInst := udpAddressListInst

/-- Owned `Vec<T>` `sockets.TcpMemory` matching `OwnedTcp`. -/
def vecTcpSocketsMemory :
    sockets.TcpMemory Unit
      (alloc.vec.Vec sockets.TcpEntry)
      (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
      (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
        (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
      (alloc.vec.Vec fictionet_layer_tcp.Owed) where
  fictionet_layer_tcpmemoryMemoryInst := vecTcpMemory
  coreconvertAsRefSelf_EntriesSliceTcpEntryInst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_EntriesSliceTcpEntryInst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _

/-- Owned `Vec<T>` `sockets.UdpMemory` matching `OwnedUdp<ACQUIRE>`. -/
def vecUdpSocketsMemory (boot : fictionet_layer_udp.Bootstrap) :
    sockets.UdpMemory Unit
      (alloc.vec.Vec sockets.UdpEntry)
      (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8)
      (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
        (alloc.vec.Vec U8)))
      UdpAddresses where
  fictionet_layer_udpmemoryMemoryInst := vecUdpMemory boot
  coreconvertAsRefSelf_EntriesSliceUdpEntryInst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_EntriesSliceUdpEntryInst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  set_addresses _ next := ok next

theorem vecIpStorageLaws : IpStorageLaws vecIpMemory where
  addrs4 := sliceLawful_vec _
  addrs6 := sliceLawful_vec _
  routes4 := sliceLawful_vec _
  routes6 := sliceLawful_vec _
  slots := sliceLawful_vec _
  reasm := sliceLawful_vec _
  msgs := sliceLawful_vec _
  msgBytes := sliceLawful_vec _
  pmtu4 := sliceLawful_vec _
  pmtu6 := sliceLawful_vec _

theorem vecTcpStorageLaws : TcpLayerTopInv.TcpStorageLaws vecTcpMemory where
  buf := sliceLawful_vec _
  runs := sliceLawful_vec _
  rows := rowsLawful_vec _
  owed := sliceLawful_vec _

theorem vecTcpPlacesLawful :
    PlacesLawful vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst :=
  placesLawful_vec _

def vecTcpPoolLawfulOwed :
    PoolProofs.Lawful vecTcpMemory.coreconvertAsRefSelf_OwedSliceOwedInst
      vecTcpMemory.coreconvertAsMutSelf_OwedSliceOwedInst :=
  PoolProofs.vecLawful _

theorem vecTcpLawfulOwed : lawfulOwedN vecTcpMemory :=
  ⟨vecTcpPoolLawfulOwed.view, vecTcpPoolLawfulOwed.as_ref, vecTcpPoolLawfulOwed.as_mut⟩

theorem vecTcpRowsOk :
    rowsOkN vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst :=
  rowsLawful_vec _

theorem vecTcpEntriesLawful :
    SliceLawful vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst :=
  sliceLawful_vec _

theorem vecUdpStorageLaws (boot : fictionet_layer_udp.Bootstrap) :
    UdpStorageLaws (vecUdpMemory boot) where
  metas := sliceLawful_vec _
  payload := sliceLawful_vec _
  rows := rowsLawful_vec _

theorem vecUdpLayerRfcLawfulMeta (boot : fictionet_layer_udp.Bootstrap) :
    UdpLayerRfc.Lawful (vecUdpMemory boot).coreconvertAsRefSelf_MetaSliceMetaInst
      (vecUdpMemory boot).coreconvertAsMutSelf_MetaSliceMetaInst :=
  UdpLayerRfc.Lawful.of_chain (sliceLawful_vec _)

theorem vecUdpLayerRfcLawfulPayload (boot : fictionet_layer_udp.Bootstrap) :
    UdpLayerRfc.Lawful (vecUdpMemory boot).coreconvertAsRefSelf_PayloadSliceU8Inst
      (vecUdpMemory boot).coreconvertAsMutSelf_PayloadSliceU8Inst :=
  UdpLayerRfc.Lawful.of_chain (sliceLawful_vec _)

theorem vecUdpSimRowsOk (boot : fictionet_layer_udp.Bootstrap) :
    UdpLayerSim.RowsOk (vecUdpMemory boot).fictionet_corelayerRowsSelf_RowsSocketInst := by
  obtain ⟨hagree, hwrite, hpast, hnone⟩ := (vecUdpStorageLaws boot).rows
  exact { law := UdpLayerRfc.RowsLaw.of_chain _ ⟨hagree, hwrite⟩, past := hpast, none_back := hnone }

theorem vecUdpEntriesLawful (boot : fictionet_layer_udp.Bootstrap) :
    SliceLawful (vecUdpSocketsMemory boot).coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      (vecUdpSocketsMemory boot).coreconvertAsMutSelf_EntriesSliceUdpEntryInst :=
  sliceLawful_vec _

end OwnedVec

#print axioms borrowIpStorageLaws
#print axioms borrowTcpStorageLaws
#print axioms borrowTcpPlacesLawful
#print axioms borrowTcpPoolLawfulOwed
#print axioms borrowTcpLawfulOwed
#print axioms borrowTcpRowsOk
#print axioms borrowTcpEntriesLawful
#print axioms borrowUdpStorageLaws
#print axioms borrowUdpLayerRfcLawfulMeta
#print axioms borrowUdpLayerRfcLawfulPayload
#print axioms borrowUdpSimRowsOk
#print axioms borrowUdpEntriesLawful
#print axioms vecIpStorageLaws
#print axioms vecTcpStorageLaws
#print axioms vecTcpPlacesLawful
#print axioms vecTcpPoolLawfulOwed
#print axioms vecTcpLawfulOwed
#print axioms vecTcpRowsOk
#print axioms vecTcpEntriesLawful
#print axioms vecUdpStorageLaws
#print axioms vecUdpLayerRfcLawfulMeta
#print axioms vecUdpLayerRfcLawfulPayload
#print axioms vecUdpSimRowsOk
#print axioms vecUdpEntriesLawful

end StackEffect.StorageSliceVec
