import StackProofs.Top.Glue.PollPublicTcpSplitSendRows

/-! # What became of the caller's octets

After the loan they are in storage and no count holds them. A later `send_written`
that was taken holds its first ones. One that was refused, and zero, hold none. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)
open TcpLayerTopDataRing (ringBytes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- A lent room, whatever the caller left in it, adds no octet to any connection. -/
theorem TcpSendRoomCall.holds_nothing (laws : TcpStorageLaws TcpMem) {before after : TcpSocks}
    {handle : sockets.TcpHandle} {written first : Slice U8} (wf : TcpSendRingsWf laws before)
    (length : written.length = first.length)
    (call : TcpSendRoomCall tcp before handle written (.Ok first) after) {slot : Usize} {conn : conn.Conn B G}
    (read : (TcpRows).row after.host.rows slot = ok (some conn)) :
    ∃ conn', (TcpRows).row before.host.rows slot = ok (some conn') ∧
      ringBytes (bufLaw laws) conn.send_buffer = ringBytes (bufLaw laws) conn'.send_buffer ∧
      conn.send_buffer.len = conn'.send_buffer.len := by
  obtain ⟨at_, _, _, _, _, _, _, filled, _⟩ := call.filled laws wf length
  by_cases here : slot = at_
  · subst here
    obtain ⟨conn', buffer, was, now, ring⟩ := filled.row
    obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans read))
    exact ⟨conn', was, ring.held, by rw [ring.ring]⟩
  · exact ⟨conn, (filled.other slot here).symm.trans read, rfl, rfl⟩

/-- A refused `send_written` leaves every send buffer as it was, in storage too, and so
does zero. -/
theorem TcpSendWrittenCall.refused_holds_nothing (laws : TcpStorageLaws TcpMem) {before after : TcpSocks}
    {handle : sockets.TcpHandle} {count : Usize} {answer} (wf : TcpSendRingsWf laws before)
    (refused : count = 0#usize ∨ ∃ e, answer = .Err e)
    (call : TcpSendWrittenCall tcp before handle count answer after) {slot : Usize} {conn : conn.Conn B G}
    (read : (TcpRows).row after.host.rows slot = ok (some conn)) :
    ∃ conn', (TcpRows).row before.host.rows slot = ok (some conn') ∧ conn.send_buffer = conn'.send_buffer := by
  have positive : after.host = before.host ∨ count ≠ 0#usize := by
    cases call with
    | invalidHandle _ => exact .inl rfl
    | zero _ _ cleared | invalidCount _ _ _ cleared | noConnection _ _ _ _ _ cleared =>
      exact .inl (by rw [cleared.frame])
    | called _ positive _ _ _ _ _ _ => exact .inr positive
  rcases positive with same | positive
  · exact ⟨conn, same ▸ read, rfl⟩
  · obtain ⟨e, rfl⟩ := refused.resolve_left positive
    rcases call.host laws wf with same | ⟨at_, _, said, _, answered, wrote⟩
    · exact ⟨conn, same ▸ read, rfl⟩
    · by_cases here : slot = at_
      · subst here
        obtain ⟨conn', after', was, now, outcome⟩ := wrote.row
        obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans read))
        rcases outcome with ⟨taken, _⟩ | ⟨_, kept⟩
        · rw [taken] at answered
          cases answered
        · exact ⟨conn', was, by rw [kept]⟩
      · exact ⟨conn, (wrote.other slot here).symm.trans read, rfl⟩

/-- The two halves of one send. `send_room` left `lent`, any calls led to `found`, and
`send_written` was taken there. When those calls left the storage and the place of the
free room alone, the connection holds what it held when `send_written` came, then the
first `count` octets the caller wrote. With no call between, `found` is `lent`. -/
theorem tcp_split_send_holds_written (laws : TcpStorageLaws TcpMem) {before lent found after : TcpSocks}
    {handle : sockets.TcpHandle} {written first : Slice U8} {count : Usize}
    (wf : TcpSendRingsWf laws before) (wfFound : TcpSendRingsWf laws found)
    (length : written.length = first.length) (fits : count.val ≤ written.length) (positive : count ≠ 0#usize)
    (room : TcpSendRoomCall tcp before handle written (.Ok first) lent)
    (between : ∀ slot conn conn', slot.val = handle.row.val → (TcpRows).row lent.host.rows slot = ok (some conn) →
      (TcpRows).row found.host.rows slot = ok (some conn') →
      (bufLaw laws).view conn'.send_buffer.storage = (bufLaw laws).view conn.send_buffer.storage ∧
        (conn'.send_buffer.start.val + conn'.send_buffer.len.val) %
            ((bufLaw laws).view conn.send_buffer.storage).length =
          (conn.send_buffer.start.val + conn.send_buffer.len.val) %
            ((bufLaw laws).view conn.send_buffer.storage).length)
    (taken : TcpSendWrittenCall tcp found handle count (.Ok ()) after) :
    ∃ slot conn conn', slot.val = handle.row.val ∧ (TcpRows).row found.host.rows slot = ok (some conn) ∧
      (TcpRows).row after.host.rows slot = ok (some conn') ∧
      ringBytes (bufLaw laws) conn'.send_buffer =
        ringBytes (bufLaw laws) conn.send_buffer ++ written.val.take count.val := by
  obtain ⟨slot, _, _, selected, _, _, _, filled, _⟩ := room.filled laws wf length
  obtain ⟨slot', _, conn, conn', selected', read, read', _, counted⟩ := taken.accepted laws wfFound positive
  obtain rfl : slot' = slot := UScalar.eq_of_val_eq (selected'.row.trans selected.row.symm)
  obtain ⟨_, buffer, _, now, ring⟩ := filled.row
  obtain ⟨storage, place⟩ := between slot' _ _ selected'.row now read
  refine ⟨slot', conn, conn', selected'.row, read, read', ?_⟩
  rw [counted.accepted, ring.tail_of_kept (bufLaw laws) fits storage place]

end StackGlue.Poll
