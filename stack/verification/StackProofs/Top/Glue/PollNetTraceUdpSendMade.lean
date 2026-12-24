import StackProofs.Top.Glue.PollPublicUdpSplitSendSource

/-! # What a standing place says, and what keeps it said -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

/-- The address is not the unspecified one of its family. -/
def udpNonzero : addresses.Address → Prop
  | .V4 a => core.num.U32.from_be_bytes a ≠ 0#u32
  | .V6 a => core.num.U128.from_be_bytes a ≠ 0#u128

/-- 0.0.0.0, which only the address acquisition permission lets a socket send from. -/
def UdpUnspecified4 (a : addresses.Address) : Prop := ∃ o, a = .V4 o ∧ core.num.U32.from_be_bytes o = 0#u32

/-- What stays true of the place `pending` on `row`. The row is bound. The call named a
remote, of the family of the address it named or, when it named none, of the row's own
address. A place marked `pending.bootstrap` is on a row that holds the permission, and
the call named 0.0.0.0. Which source the datagram gets, and whether the host holds it, is
not part of it: `send_written` finds that anew. -/
structure UdpRoomMade {U P : Type} (row : Socket U P) (pending : sockets.udp.Pending) : Prop where
  srcPort : row.port ≠ 0#u16
  dstPort : pending.to.remote.port ≠ 0#u16
  family : ∀ a, (pending.to.local = some a ∨ pending.to.local = none ∧ row.address = some a) →
    udpSameFamily a pending.to.remote.address
  remote : udpNonzero pending.to.remote.address
  mark : pending.bootstrap = true → row.bootstrap = .Acquiring ∧ ∃ a, pending.to.local = some a ∧ UdpUnspecified4 a

/-- Every place that stands is on a row and says `UdpRoomMade`. -/
def UdpRoomsMade {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (table : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop :=
  ∀ es (slot : Usize) entry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok es →
    es.val[slot.val]? = some entry → entry.pending.len ≠ core.num.Usize.MAX →
    ∃ row, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row table.udp.rows slot =
      ok (some row) ∧ UdpRoomMade row entry.pending

/-- What a place reads of its row stays: the port, the address and, for a marked place,
the permission. -/
structure UdpRoomRowKept {U P : Type} (row next : Socket U P) (pending : sockets.udp.Pending) : Prop where
  port : next.port = row.port
  address : next.address = row.address
  permit : pending.bootstrap = true → row.bootstrap = .Acquiring → next.bootstrap = .Acquiring

theorem UdpRoomRowKept.refl {U P : Type} (row : Socket U P) (pending : sockets.udp.Pending) :
    UdpRoomRowKept row row pending := ⟨rfl, rfl, fun _ held => held⟩

theorem UdpRoomMade.kept {U P : Type} {row next : Socket U P} {pending : sockets.udp.Pending}
    (made : UdpRoomMade row pending) (kept : UdpRoomRowKept row next pending) : UdpRoomMade next pending :=
  { made with
    srcPort := by rw [kept.port]; exact made.srcPort
    family := by rw [kept.address]; exact made.family
    mark := fun marked => ⟨kept.permit marked (made.mark marked).1, (made.mark marked).2⟩ }

/-- The frame of `UdpRoomsMade`: each place that stands after the call stood before it, and
its row keeps what the place reads. -/
theorem UdpRoomsMade.carried {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} (rooms : UdpRoomsMade udp before)
    (kept : ∀ new (slot : Usize) entry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok new →
      new.val[slot.val]? = some entry → entry.pending.len ≠ core.num.Usize.MAX →
      ∃ old was, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok old ∧
        old.val[slot.val]? = some was ∧ entry.pending = was.pending ∧
        ∀ row, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row before.udp.rows slot =
            ok (some row) → row.port ≠ 0#u16 →
          ∃ next, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row after.udp.rows
            slot = ok (some next) ∧ UdpRoomRowKept row next was.pending) : UdpRoomsMade udp after := by
  intro new slot entry read here stands
  obtain ⟨old, was, readOld, there, same_, rows⟩ := kept new slot entry read here stands
  obtain ⟨row, at_, made⟩ := rooms old slot was readOld there (by rw [← same_]; exact stands)
  obtain ⟨next, now, row_⟩ := rows row at_ made.srcPort
  exact ⟨next, now, by rw [same_]; exact made.kept row_⟩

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
