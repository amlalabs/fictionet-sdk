import CoreProofs.Lemmas.StorageSliceVec
import FictionetLayerIp
import StorageLaws
import BlockProofs.Storage

/-! # The memory a host's IP runs on

A program gives the octets that datagrams are put back together in, the places for the ICMP messages owed and the
octets of those messages, so they are of any storage that keeps the laws of memory read and written in place. All else
is in arrays whose sizes the layer sets.

`owned` is the memory an interface's IP is built on: `memory::OwnedIp`, whose three storages are blocks from any
allocator, or cut from octets the program lends. They are as long as the program gives. Each array but those of the
addresses has a block of its own too (`Boxed`), which is translated to the array. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace Ip
namespace Calls

/-- IP's memory in an interface: three storages with their laws. -/
structure IpMemory where
  (M Reassembly Messages MessageBytes : Type)
  reassemblyRef : core.convert.AsRef Reassembly (Slice U8)
  reassemblyMut : core.convert.AsMut Reassembly (Slice U8)
  messagesRef : core.convert.AsRef Messages (Slice icmp.Message)
  messagesMut : core.convert.AsMut Messages (Slice icmp.Message)
  messageBytesRef : core.convert.AsRef MessageBytes (Slice U8)
  messageBytesMut : core.convert.AsMut MessageBytes (Slice U8)
  reassemblyLaw : Machines.Storage.SliceLawful reassemblyRef reassemblyMut
  messagesLaw : Machines.Storage.SliceLawful messagesRef messagesMut
  messageBytesLaw : Machines.Storage.SliceLawful messageBytesRef messageBytesMut

namespace IpMemory

variable (m : IpMemory)

abbrev Arenas := memory.Arenas m.M (Array Cidr4 4#usize) (Array Cidr6 4#usize) (Array routes.Route4 8#usize)
  (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize) m.Reassembly m.Messages m.MessageBytes
  (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

abbrev State := Ip m.M (Array Cidr4 4#usize) (Array Cidr6 4#usize) (Array routes.Route4 8#usize)
  (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize) m.Reassembly m.Messages m.MessageBytes
  (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

abbrev mem : memory.Memory m.M (Array Cidr4 4#usize) (Array Cidr6 4#usize) (Array routes.Route4 8#usize)
    (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize) m.Reassembly m.Messages m.MessageBytes
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) where
  coreconvertAsRefSelf_Addresses4SliceCidr4Inst := Array.Insts.CoreConvertAsRefSlice Cidr4 4#usize
  coreconvertAsMutSelf_Addresses4SliceCidr4Inst := Array.Insts.CoreConvertAsMutSlice Cidr4 4#usize
  coreconvertAsRefSelf_Addresses6SliceCidr6Inst := Array.Insts.CoreConvertAsRefSlice Cidr6 4#usize
  coreconvertAsMutSelf_Addresses6SliceCidr6Inst := Array.Insts.CoreConvertAsMutSlice Cidr6 4#usize
  coreconvertAsRefSelf_Routes4SliceRoute4Inst := Array.Insts.CoreConvertAsRefSlice routes.Route4 8#usize
  coreconvertAsMutSelf_Routes4SliceRoute4Inst := Array.Insts.CoreConvertAsMutSlice routes.Route4 8#usize
  coreconvertAsRefSelf_Routes6SliceRoute6Inst := Array.Insts.CoreConvertAsRefSlice routes.Route6 8#usize
  coreconvertAsMutSelf_Routes6SliceRoute6Inst := Array.Insts.CoreConvertAsMutSlice routes.Route6 8#usize
  coreconvertAsRefSelf_SlotsSliceSlotInst := Array.Insts.CoreConvertAsRefSlice reasm.Slot 4#usize
  coreconvertAsMutSelf_SlotsSliceSlotInst := Array.Insts.CoreConvertAsMutSlice reasm.Slot 4#usize
  coreconvertAsRefSelf_ReassemblySliceU8Inst := m.reassemblyRef
  coreconvertAsMutSelf_ReassemblySliceU8Inst := m.reassemblyMut
  coreconvertAsRefSelf_MessagesSliceMessageInst := m.messagesRef
  coreconvertAsMutSelf_MessagesSliceMessageInst := m.messagesMut
  coreconvertAsRefSelf_MessageBytesSliceU8Inst := m.messageBytesRef
  coreconvertAsMutSelf_MessageBytesSliceU8Inst := m.messageBytesMut
  coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst := Array.Insts.CoreConvertAsRefSlice PathMtu4 61#usize
  coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst := Array.Insts.CoreConvertAsMutSlice PathMtu4 61#usize
  coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst := Array.Insts.CoreConvertAsRefSlice Pmtu6 61#usize
  coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst := Array.Insts.CoreConvertAsMutSlice Pmtu6 61#usize

/-- `memory::OwnedIp`, for every allocator: a block is translated to a vector. -/
abbrev owned : IpMemory where
  M := Unit
  Reassembly := alloc.vec.Vec U8
  Messages := alloc.vec.Vec icmp.Message
  MessageBytes := alloc.vec.Vec U8
  reassemblyRef := alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8
  reassemblyMut := alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8
  messagesRef := alloc.vec.Vec.Insts.CoreConvertAsRefSlice icmp.Message
  messagesMut := alloc.vec.Vec.Insts.CoreConvertAsMutSlice icmp.Message
  messageBytesRef := alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8
  messageBytesMut := alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8
  reassemblyLaw := Machines.Storage.sliceLawful_vec U8
  messagesLaw := Machines.Storage.sliceLawful_vec icmp.Message
  messageBytesLaw := Machines.Storage.sliceLawful_vec U8

/-- It is the translated one, for the allocator `A`. -/
theorem owned_is_translated (A : Type) : owned.mem =
    memory.OwnedIp.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64BoxedArrayRoute48ABoxedArrayRoute68ABoxedArraySlot4ABlockU8ABlockMessageABlockU8ABoxedArrayPathMtu461ABoxedArrayPmtu661A A := by
  simp only [memory.OwnedIp.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64BoxedArrayRoute48ABoxedArrayRoute68ABoxedArraySlot4ABlockU8ABlockMessageABlockU8ABoxedArrayPathMtu461ABoxedArrayPmtu661A,
    BlockProofs.block_as_mut, BlockProofs.boxed_as_ref, BlockProofs.boxed_as_mut]
  rfl

end IpMemory

end Calls
end Ip
