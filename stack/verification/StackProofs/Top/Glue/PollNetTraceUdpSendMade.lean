import StackProofs.Top.Glue.PollPublicUdpSplitSendSource

/-! # What a standing reservation says -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

/-- The address is not the unspecified one of its family. -/
def udpNonzero : addresses.Address → Prop
  | .V4 a => core.num.U32.from_be_bytes a ≠ 0#u32
  | .V6 a => core.num.U128.from_be_bytes a ≠ 0#u128

/-- 0.0.0.0, which only the address acquisition permission lets a socket send from. -/
def UdpUnspecified4 (a : addresses.Address) : Prop := ∃ o, a = .V4 o ∧ core.num.U32.from_be_bytes o = 0#u32

/-- What `send_room` checked of the reservation `pending` on `row`. Whether its source is
still one of the host's is not part of it. -/
structure UdpRoomMade {U P : Type} (row : Socket U P) (pending : sockets.udp.Pending) : Prop where
  srcPort : row.port ≠ 0#u16
  dstPort : pending.port ≠ 0#u16
  family : udpSameFamily pending.local pending.remote
  remote : udpNonzero pending.remote
  check : pending.source = .Unchecked ∨ pending.source = .Held ∨
    pending.source = .Unspecified ∧ UdpUnspecified4 pending.local

/-- Every reservation that stands is on a row and says `UdpRoomMade`. One from 0.0.0.0
stands only in a memory that allows the permission. -/
def UdpRoomsMade {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (table : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop :=
  ∀ es (slot : Usize) entry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok es →
    es.val[slot.val]? = some entry → entry.pending.len ≠ core.num.Usize.MAX →
    ∃ row, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row table.udp.rows slot =
      ok (some row) ∧ UdpRoomMade row entry.pending ∧
        (entry.pending.source = .Unspecified →
          udp.fictionet_layer_udpmemoryMemoryInst.BOOTSTRAP = ok .Acquiring)

/-- A row's own checks are unchecked or held, as every recheck writes them. -/
def UdpRowPlain {U P : Type} (row : Socket U P) : Prop :=
  (row.checked4 = .Unchecked ∨ row.checked4 = .Held) ∧ (row.checked6 = .Unchecked ∨ row.checked6 = .Held)

/-- Both checks of every row are plain, and a row with the permission is there only in a
memory that allows it. -/
def UdpRowsPlain {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (table : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop :=
  ∀ i row, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row table.udp.rows i =
    ok (some row) → UdpRowPlain row ∧
      (row.bootstrap = .Acquiring → udp.fictionet_layer_udpmemoryMemoryInst.BOOTSTRAP = ok .Acquiring)

end StackGlue.Poll
