import RfcFormLinkReading
import FictionetLayerLink
import StorageLaws
import CoreProofs.Lemmas.StorageSliceVec
import BlockProofs.Storage

/-! # The memory a link runs on

A program gives the places for neighbours and for notices, so they are of any storage that keeps the laws of memory
read and written in place. All else is in arrays whose sizes the link sets, and the link is a host's.

`owned` is the memory a host's link is built on: `memory::OwnedLink`, whose places are blocks from any allocator, or
cut from octets the program lends (`Borrowed` in place of an allocator). The places are as many as the program gives.
Its own addresses, the IPv6 destinations and the frames owed have a block each too (`Boxed`), which is translated to the
array in it. No other crate can add a memory. The other one, `memory::RouterLink`, is that of a router's port, and is not here. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace Link
namespace Calls

/-- A host's link memory: three storages with their laws. -/
structure LinkMemory where
  (M Neighbours Neighbours6 Notices : Type)
  neighboursRef : core.convert.AsRef Neighbours (Slice Neighbour)
  neighboursMut : core.convert.AsMut Neighbours (Slice Neighbour)
  neighbours6Ref : core.convert.AsRef Neighbours6 (Slice nd.Neighbour6)
  neighbours6Mut : core.convert.AsMut Neighbours6 (Slice nd.Neighbour6)
  noticesRef : core.convert.AsRef Notices (Slice OwedUp)
  noticesMut : core.convert.AsMut Notices (Slice OwedUp)
  neighboursLaw : Machines.Storage.SliceLawful neighboursRef neighboursMut
  neighbours6Law : Machines.Storage.SliceLawful neighbours6Ref neighbours6Mut
  noticesLaw : Machines.Storage.SliceLawful noticesRef noticesMut

namespace LinkMemory

variable (m : LinkMemory)

/-- The state of the link over `m`. -/
abbrev State := fictionet_layer_link.Link m.M (Std.Array U32 4#usize) m.Neighbours (Std.Array nd.Own 4#usize)
  m.Neighbours6 (Std.Array nd.Router6 2#usize) (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) m.Notices

/-- What its constructor is given. -/
abbrev Arenas := memory.Arenas m.M (Std.Array U32 4#usize) m.Neighbours (Std.Array nd.Own 4#usize)
  m.Neighbours6 (Std.Array nd.Router6 2#usize) (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) m.Notices

/-- The `Memory` instance. -/
abbrev mem : memory.Memory m.M (Std.Array U32 4#usize) m.Neighbours (Std.Array nd.Own 4#usize)
    m.Neighbours6 (Std.Array nd.Router6 2#usize) (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) m.Notices where
  IS_ROUTER := ok (memory.Memory.IS_ROUTER.default m.M (Std.Array U32 4#usize) m.Neighbours (Std.Array nd.Own 4#usize)
    m.Neighbours6 (Std.Array nd.Router6 2#usize) (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) m.Notices)
  closedClosedInst := {}
  coreconvertAsRefSelf_AddressesSliceU32Inst := Array.Insts.CoreConvertAsRefSlice U32 4#usize
  coreconvertAsMutSelf_AddressesSliceU32Inst := Array.Insts.CoreConvertAsMutSlice U32 4#usize
  coreconvertAsRefSelf_NeighboursSliceNeighbourInst := m.neighboursRef
  coreconvertAsMutSelf_NeighboursSliceNeighbourInst := m.neighboursMut
  coreconvertAsRefSelf_OwnSliceOwnInst := Array.Insts.CoreConvertAsRefSlice nd.Own 4#usize
  coreconvertAsMutSelf_OwnSliceOwnInst := Array.Insts.CoreConvertAsMutSlice nd.Own 4#usize
  coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst := m.neighbours6Ref
  coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst := m.neighbours6Mut
  coreconvertAsRefSelf_Routers6SliceRouter6Inst := Array.Insts.CoreConvertAsRefSlice nd.Router6 2#usize
  coreconvertAsMutSelf_Routers6SliceRouter6Inst := Array.Insts.CoreConvertAsMutSlice nd.Router6 2#usize
  coreconvertAsRefSelf_Destinations6SliceDest6Inst := Array.Insts.CoreConvertAsRefSlice nd.Dest6 8#usize
  coreconvertAsMutSelf_Destinations6SliceDest6Inst := Array.Insts.CoreConvertAsMutSlice nd.Dest6 8#usize
  coreconvertAsRefSelf_OwedSliceOwedInst := Array.Insts.CoreConvertAsRefSlice Owed 8#usize
  coreconvertAsMutSelf_OwedSliceOwedInst := Array.Insts.CoreConvertAsMutSlice Owed 8#usize
  coreconvertAsRefSelf_OwedUpSliceOwedUpInst := m.noticesRef
  coreconvertAsMutSelf_OwedUpSliceOwedUpInst := m.noticesMut

/-- The calls of `Takes`, for the link. -/
abbrev takes :=
  Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple m.mem

/-- The calls of `Layer`, for the link. -/
abbrev layer := Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal m.mem

/-- The rows of the ARP table. -/
abbrev rows {m : LinkMemory} (s : m.State) : List Neighbour := placesOf m.neighboursRef s.neighbours

/-- The places for notices. -/
abbrev notices {m : LinkMemory} (s : m.State) : List OwedUp := placesOf m.noticesRef s.owed_up

/-- `memory::OwnedLink`, for every allocator: the translation of a block is a vector, and of the allocator nothing. -/
abbrev owned : LinkMemory where
  M := Unit
  Neighbours := alloc.vec.Vec Neighbour
  Neighbours6 := alloc.vec.Vec nd.Neighbour6
  Notices := alloc.vec.Vec OwedUp
  neighboursRef := alloc.vec.Vec.Insts.CoreConvertAsRefSlice Neighbour
  neighboursMut := alloc.vec.Vec.Insts.CoreConvertAsMutSlice Neighbour
  neighbours6Ref := alloc.vec.Vec.Insts.CoreConvertAsRefSlice nd.Neighbour6
  neighbours6Mut := alloc.vec.Vec.Insts.CoreConvertAsMutSlice nd.Neighbour6
  noticesRef := alloc.vec.Vec.Insts.CoreConvertAsRefSlice OwedUp
  noticesMut := alloc.vec.Vec.Insts.CoreConvertAsMutSlice OwedUp
  neighboursLaw := Machines.Storage.sliceLawful_vec Neighbour
  neighbours6Law := Machines.Storage.sliceLawful_vec nd.Neighbour6
  noticesLaw := Machines.Storage.sliceLawful_vec OwedUp

/-- It is the translated one, for the allocator `A`. -/
theorem owned_is_translated (A : Type) : owned.mem =
    memory.OwnedLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324BlockNeighbourABoxedArrayOwn4ABlockNeighbour6AArrayRouter62BoxedArrayDest68ABoxedArrayOwed8ABlockOwedUpA A := by
  simp only [memory.OwnedLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324BlockNeighbourABoxedArrayOwn4ABlockNeighbour6AArrayRouter62BoxedArrayDest68ABoxedArrayOwed8ABlockOwedUpA,
    BlockProofs.block_as_mut, BlockProofs.boxed_as_ref, BlockProofs.boxed_as_mut]
  rfl

end LinkMemory

end Calls
end Link
