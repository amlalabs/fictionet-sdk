import CoreProofs.Lemmas.StorageSliceVec
import FictionetLayerIp
import RfcFormIpHost.State
import StorageLaws
import BlockProofs.Storage

/-! # The memory a host's IP runs on

A program gives the octets that datagrams are put back together in, the places for the ICMP messages owed and the
octets of those messages, so they are of any storage that keeps the laws of memory read and written in place. All else
is in arrays whose sizes the layer sets.

`MessageMemory.owned` is the memory an interface's IP is built on: `memory::OwnedIp`, whose storages are blocks from any
allocator, or cut from octets the program lends. They are as long as the program gives. Each array but those of the addresses
has a block of its own too (`Boxed`), which is translated to the array. Only the octets of the messages may grow; in
`IpMemory.owned` they do not. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace Ip
namespace Calls

/-- The memory of the messages keeps a record of what it refuses, or never grows. -/
def Recorded {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  Machines.Storage.Recorded mem.MESSAGE_BYTES_GROW mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
    mem.coreconvertAsMutSelf_MessageBytesSliceU8Inst mem.more_message_bytes

/-- The requests for more octets that the memory of the messages refused so far, in order, by one record of it, any there is. One
that never grows is asked for nothing. -/
noncomputable def refused {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (bytes : Mb) : List Machines.Storage.Refusal :=
  Machines.Storage.refusals mem.MESSAGE_BYTES_GROW mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
    mem.coreconvertAsMutSelf_MessageBytesSliceU8Inst mem.more_message_bytes bytes

/-- If the memory keeps a record: since the state `s₀` a host in the relation `Rel` lost a message for each request that its memory
refused, with that very request and in that order, and no other. This reads one record, any there is; over any requests and writes
every two gain the same (`Machines.Storage.Reaches.same_gain`). -/
def LossesRefused {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 H : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (Rel : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List FictionetSpec.Ip.Host.Whole.Ev → H → Prop) : Prop :=
  Recorded mem → ∀ s l h, Rel s l h →
    refused mem s.host.icmp.bytes = refused mem s₀.host.icmp.bytes ++ l.filterMap FictionetSpec.Ip.Host.Whole.Ev.refusal

/-- With memory that never grows it loses none. -/
theorem LossesRefused.none {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 H : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s₀ s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {Rel : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List FictionetSpec.Ip.Host.Whole.Ev → H → Prop} (losses : LossesRefused mem s₀ Rel)
    (never : Machines.Storage.NeverGrows mem.MESSAGE_BYTES_GROW) {l : List FictionetSpec.Ip.Host.Whole.Ev} {h : H} (rel : Rel s l h) :
    l.filterMap FictionetSpec.Ip.Host.Whole.Ev.refusal = [] := by
  simpa [refused, never.refusals] using (losses never.recorded _ _ _ rel).symm

/-- The memory of the octets of the ICMP messages owed. It may grow, and may refuse to. Whoever makes one that grows owes its
law: a request is answered whole, or refused. -/
structure MessageMemory where
  MessageBytes : Type
  messageBytesRef : core.convert.AsRef MessageBytes (Slice U8)
  messageBytesMut : core.convert.AsMut MessageBytes (Slice U8)
  messageBytesLaw : Machines.Storage.SliceLawful messageBytesRef messageBytesMut
  /-- Whether it may grow. -/
  grows : Bool
  /-- `more octets len` asks for `len` octets at least. -/
  more : MessageBytes → Usize → Result MessageBytes
  answers : grows = true → Machines.Storage.GrowLawful messageBytesRef more

/-- IP's memory in an interface: three storages with their laws. -/
structure IpMemory extends MessageMemory where
  (M Reassembly Messages : Type)
  reassemblyRef : core.convert.AsRef Reassembly (Slice U8)
  reassemblyMut : core.convert.AsMut Reassembly (Slice U8)
  messagesRef : core.convert.AsRef Messages (Slice icmp.Message)
  messagesMut : core.convert.AsMut Messages (Slice icmp.Message)
  reassemblyLaw : Machines.Storage.SliceLawful reassemblyRef reassemblyMut
  messagesLaw : Machines.Storage.SliceLawful messagesRef messagesMut

/-- A block of octets that stays as long as it is. -/
abbrev MessageMemory.fixed : MessageMemory where
  MessageBytes := alloc.vec.Vec U8
  messageBytesRef := alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8
  messageBytesMut := alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8
  messageBytesLaw := Machines.Storage.sliceLawful_vec U8
  grows := false
  more octets _ := ok octets
  answers := nofun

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
  MESSAGE_BYTES_GROW := ok m.grows
  more_message_bytes := m.more

/-- The memory of the messages keeps a record of what it refuses, or never grows. -/
def Recorded : Prop := Calls.Recorded m.mem

/-- The requests that the memory of the host `ip` refused so far, by one record of it, any there is. -/
noncomputable def refused (ip : m.State) : List Machines.Storage.Refusal :=
  Calls.refused m.mem ip.host.icmp.bytes

end IpMemory

/-- `memory::OwnedIp` with the octets of the messages in `octets`, for every allocator: a block is translated to a vector. -/
abbrev MessageMemory.owned (octets : MessageMemory) : IpMemory where
  toMessageMemory := octets
  M := Unit
  Reassembly := alloc.vec.Vec U8
  Messages := alloc.vec.Vec icmp.Message
  reassemblyRef := alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8
  reassemblyMut := alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8
  messagesRef := alloc.vec.Vec.Insts.CoreConvertAsRefSlice icmp.Message
  messagesMut := alloc.vec.Vec.Insts.CoreConvertAsMutSlice icmp.Message
  reassemblyLaw := Machines.Storage.sliceLawful_vec U8
  messagesLaw := Machines.Storage.sliceLawful_vec icmp.Message

/-- `memory::OwnedIp` with all its blocks as long as they are. -/
abbrev IpMemory.owned : IpMemory := MessageMemory.fixed.owned

end Calls
end Ip
