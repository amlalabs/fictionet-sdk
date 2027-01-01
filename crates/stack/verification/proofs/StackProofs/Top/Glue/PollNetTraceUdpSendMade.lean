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
address. Which source the datagram gets, and whether the host holds it, is not part of it:
`send_written` finds that anew. -/
structure UdpRoomMade {U P : Type} (row : Socket U P) (pending : sockets.udp.Pending) : Prop where
  srcPort : row.port ≠ 0#u16
  dstPort : pending.to.remote.port ≠ 0#u16
  family : ∀ a, (pending.to.local = some a ∨ pending.to.local = none ∧ row.address = some a) →
    udpSameFamily a pending.to.remote.address
  remote : udpNonzero pending.to.remote.address
  options : UdpOptionsFit pending.to.remote.address pending.options pending.len.val

/-- Every place that stands is on a row and says `UdpRoomMade`, and the options every entry is set to are whole words. -/
structure UdpRoomsMade {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (table : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop where
  words : ∀ es (slot : Usize) entry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok es →
    es.val[slot.val]? = some entry → OptionsCounted entry.ip_options
  stand : ∀ es (slot : Usize) entry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok es →
    es.val[slot.val]? = some entry → entry.pending.len ≠ core.num.Usize.MAX →
    ∃ row, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row table.udp.rows slot =
      ok (some row) ∧ UdpRoomMade row entry.pending

/-- A datagram a socket of the table queues has options that fit it. -/
theorem UdpRoomsMade.fit {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {lm : _root_.Link.Calls.LinkMemory} {im : _root_.Ip.Calls.IpMemory} {st : stackOn! lm im}
    {table : sockets.udp.UdpSockets UM UE U P Rows Addr} (rooms : UdpRoomsMade udp table) {handle : sockets.UdpHandle}
    {slot : Usize} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp table handle slot entry)
    {row : Socket U P} {to_ : sockets.udp.UdpTo} (go : UdpOptionsGo entry.ip_options to_.remote.address)
    {len : Usize} {ends : addresses.Address × SourceCheck}
    (found : udpSendEnds udp table st entry.df_mode row to_ (udpWhole entry len) = ok (.Ok ends)) :
    UdpOptionsFit to_.remote.address entry.ip_options.count (udpWhole entry len).val :=
  let ⟨es, read, here⟩ := selected.read
  (rooms.words es slot entry read here).fit go (by rw [udpWhole_val found]; exact Nat.le_add_left ..)

/-- What a place reads of its row stays: the port and the address. -/
structure UdpRoomRowKept {U P : Type} (row next : Socket U P) : Prop where
  port : next.port = row.port
  address : next.address = row.address

theorem UdpRoomRowKept.refl {U P : Type} (row : Socket U P) : UdpRoomRowKept row row := ⟨rfl, rfl⟩

theorem UdpRoomMade.kept {U P : Type} {row next : Socket U P} {pending : sockets.udp.Pending}
    (made : UdpRoomMade row pending) (kept : UdpRoomRowKept row next) : UdpRoomMade next pending :=
  { made with
    srcPort := by rw [kept.port]; exact made.srcPort
    family := by rw [kept.address]; exact made.family }

/-- The frame of `UdpRoomsMade`: an entry's options are the ones it had or are whole words, each place that stands
after the call stood before it, and its row keeps what the place reads. -/
theorem UdpRoomsMade.carried {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} (rooms : UdpRoomsMade udp before)
    (words : ∀ new (slot : Usize) entry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok new →
      new.val[slot.val]? = some entry → OptionsCounted entry.ip_options ∨
      ∃ old was, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok old ∧
        old.val[slot.val]? = some was ∧ entry.ip_options = was.ip_options)
    (kept : ∀ new (slot : Usize) entry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok new →
      new.val[slot.val]? = some entry → entry.pending.len ≠ core.num.Usize.MAX →
      ∃ old was, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok old ∧
        old.val[slot.val]? = some was ∧ entry.pending = was.pending ∧
        ∀ row, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row before.udp.rows slot =
            ok (some row) → row.port ≠ 0#u16 →
          ∃ next, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row after.udp.rows
            slot = ok (some next) ∧ UdpRoomRowKept row next) : UdpRoomsMade udp after := by
  refine ⟨fun new slot entry read here => ?_, fun new slot entry read here stands => ?_⟩
  · rcases words new slot entry read here with words | ⟨old, was, readOld, there, same_⟩
    · exact words
    · rw [same_]; exact rooms.words old slot was readOld there
  obtain ⟨old, was, readOld, there, same_, rows⟩ := kept new slot entry read here stands
  obtain ⟨row, at_, made⟩ := rooms.stand old slot was readOld there (by rw [← same_]; exact stands)
  obtain ⟨next, now, row_⟩ := rows row at_ made.srcPort
  exact ⟨next, now, by rw [same_]; exact made.kept row_⟩

end StackGlue.Poll
