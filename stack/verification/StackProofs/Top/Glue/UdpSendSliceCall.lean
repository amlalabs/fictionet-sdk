import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_slice
import StackProofs.Top.Glue.PollPublicUdpSplitSendTable
import StackProofs.Top.Glue.PollPublicUdpSplitSendSource
import UdpLayer.Top.SendQueue

/-! # What `UdpSockets.send_slice` does

A call that finds its socket takes the socket's reservation away, whatever it then answers. The
datagram is judged by `ends_now`, and pushed to the row's send queue when it may go. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

/-- The entry once `send_slice` took its reservation away. -/
abbrev udpEntryGivenUp (entry : sockets.UdpEntry) : sockets.UdpEntry :=
  udpEntryReserved entry { entry.pending with len := core.num.Usize.MAX, bootstrap := false }

/-- `Queue.push` of `data` on the row's send queue, for a datagram to `to_` from `loc`. -/
abbrev udpSlicePush (udp : sockets.UdpMemory UM UE U P Rows Addr) (row : Socket U P) (entry : sockets.UdpEntry)
    (to_ : sockets.udp.UdpTo) (loc rem : addresses.Address) (check : SourceCheck) (data : Slice U8) :
    Result (Bool × Queue U P) :=
  Queue.push (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
    (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
    row.tx loc rem to_.remote.port (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode) data

/-- What one `send_slice` answered, and the table it left. -/
inductive UdpSendSliceCall (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : UdpSocks)
    {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS) (handle : sockets.UdpHandle) (data : Slice U8)
    (to_ : sockets.udp.UdpTo) : core.result.Result Unit sockets.udp.UdpSendError → UdpSocks → Prop
  /-- No entry has the handle's tag on the handle's row. -/
  | invalidHandle (refused : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ())) :
      UdpSendSliceCall udp before st handle data to_ (.Err .InvalidHandle) before
  /-- Native code refuses the datagram now. No row changes. -/
  | refused {after : UdpSocks} {slot : Usize} {entry : sockets.UdpEntry} {why : sockets.udp.UdpSendError}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (now : UdpEndsNow udp before st slot entry.df_mode to_ (Slice.len data) (.Err why))
      (entries : UdpSplitEntryWritten udp before.entries after.entries slot entry (udpEntryGivenUp entry))
      (frame : after = { before with entries := after.entries }) :
      UdpSendSliceCall udp before st handle data to_ (.Err why) after
  /-- The send queue has no run for the octets, or no entry, free. The row is written back
  as it was. -/
  | full {after : UdpSocks} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P}
      {loc : addresses.Address} {check : SourceCheck} {rowBack : Option (Socket U P) → Rows}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (read : (rowsOf udp).row before.udp.rows slot = ok (some row))
      (found : udpSendEnds udp before st entry.df_mode row to_ (Slice.len data) =
        ok (.Ok (loc, to_.remote.address, check)))
      (goes : udpSourceRefused st row.bootstrap (loc, to_.remote.address, check) = ok false)
      (push : udpSlicePush udp row entry to_ loc to_.remote.address check data = ok (false, row.tx))
      (mutRow : (rowsOf udp).row_mut before.udp.rows slot = ok (some row, rowBack))
      (entries : UdpSplitEntryWritten udp before.entries after.entries slot entry (udpEntryGivenUp entry))
      (frame : after = { before with
        udp := { before.udp with rows := rowBack (some row) }, entries := after.entries }) :
      UdpSendSliceCall udp before st handle data to_ (.Err .WouldBlock) after
  /-- The datagram is queued, last in its row, with the octets of `data`. No other field of
  the row changes. -/
  | queued {after : UdpSocks} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P} {tx : Queue U P}
      {loc : addresses.Address} {check : SourceCheck}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (found : udpSendEnds udp before st entry.df_mode row to_ (Slice.len data) =
        ok (.Ok (loc, to_.remote.address, check)))
      (goes : udpSourceRefused st row.bootstrap (loc, to_.remote.address, check) = ok false)
      (push : udpSlicePush udp row entry to_ loc to_.remote.address check data = ok (true, tx))
      (rows : UdpSplitRowWritten udp before.udp.rows after.udp.rows slot row { row with tx := tx })
      (entries : UdpSplitEntryWritten udp before.entries after.entries slot entry (udpEntryGivenUp entry))
      (frame : after = { before with udp := { before.udp with rows := after.udp.rows }, entries := after.entries }) :
      UdpSendSliceCall udp before st handle data to_ (.Ok ()) after

section Runs

variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {before : sockets.udp.UdpSockets UM UE U P Rows Addr}
  {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo} {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}

/-- A handle that names no socket changes nothing. -/
theorem udpSockets_send_slice_of_stale
    (refused : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ())) :
    sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ =
      ok (.Err .InvalidHandle, before) := by
  unfold sockets.udp_calls.UdpSockets.send_slice
  rw [refused, Std.bind_ok]

variable {slot : Usize} {entry : sockets.UdpEntry} {es : Slice sockets.UdpEntry}
  {entriesBack : Slice sockets.UdpEntry → UE}

/-- A datagram native code refuses now writes the entry alone. -/
theorem udpSockets_send_slice_of_refused {why : sockets.udp.UdpSendError}
    (named : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
    (mutEs : udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut before.entries = ok (es, entriesBack))
    (here : es[slot]? = some entry)
    (now : UdpEndsNow udp before st slot entry.df_mode to_ (Slice.len data) (.Err why)) :
    sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ =
      ok (.Err why, { before with entries := entriesBack (es.set_opt slot (some (udpEntryGivenUp entry))) }) := by
  unfold sockets.udp_calls.UdpSockets.send_slice
  simp only [named, Std.bind_ok, mutEs, core.slice.Slice.get_mut, uncurry_apply_pair, here, ends_now_entries,
    ends_now_iff.2 now, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    Std.bind_tc_ok]
  rfl

/-- A datagram that may go is pushed, and the push decides the answer. -/
theorem udpSockets_send_slice_of_push {row : Socket U P} {rowBack : Option (Socket U P) → Rows}
    {loc rem : addresses.Address} {check : SourceCheck} {taken : Bool} {tx : Queue U P}
    (named : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
    (mutEs : udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut before.entries = ok (es, entriesBack))
    (here : es[slot]? = some entry)
    (now : UdpEndsNow udp before st slot entry.df_mode to_ (Slice.len data) (.Ok (loc, rem, check)))
    (mutRow : (rowsOf udp).row_mut before.udp.rows slot = ok (some row, rowBack))
    (push : udpSlicePush udp row entry to_ loc rem check data = ok (taken, tx)) :
    sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ =
      ok (if taken then .Ok () else .Err .WouldBlock, { before with
        udp := { before.udp with rows := rowBack (some { row with tx := tx }) },
        entries := entriesBack (es.set_opt slot (some (udpEntryGivenUp entry))) }) := by
  unfold sockets.udp_calls.UdpSockets.send_slice
  simp only [named, Std.bind_ok, mutEs, core.slice.Slice.get_mut, uncurry_apply_pair, here, ends_now_entries,
    ends_now_iff.2 now, core.result.Result.Insts.CoreOpsTry.branch, mutRow, push]
  cases taken <;> rfl

end Runs

theorem udpSockets_send_slice_call {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (rowsOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ = ok (answer, after)) :
    UdpSendSliceCall udp before st handle data to_ answer after := by
  have ran' := ran
  unfold sockets.udp_calls.UdpSockets.send_slice at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact .invalidHandle named
  | Ok slot =>
    dsimp only at ran
    obtain ⟨es, entriesBack, readEs, mutEs, keepEs⟩ := entriesLaw before.entries
    obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
    obtain ⟨_, readEs', at_⟩ := selected.read
    obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
    have here : es[slot]? = some entry := at_
    have entries := udpSplitEntryWritten_of_back readEs keepEs at_ (udpEntryGivenUp entry)
    simp only [mutEs, core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, here, ends_now_entries] at ran
    obtain ⟨judged, now, ran⟩ := Library.bind_ok_inv ran
    have now := ends_now_iff.1 now
    cases judged with
    | Err why =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj
        (ran'.symm.trans (udpSockets_send_slice_of_refused named mutEs here now)))
      exact .refused selected now entries rfl
    | Ok ends =>
      obtain ⟨loc, rem, check⟩ := ends
      cases now with
      | @taken row _ read found goes =>
        obtain rfl := (udpSplitEnds_source (udpSendEnds_taken found)).2.2.1
        obtain ⟨o, rowBack, readRow, mutRow⟩ := rows.1 before.udp.rows slot
        obtain rfl := Library.ok_inj (read.symm.trans readRow)
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, mutRow, uncurry_apply_pair] at ran
        obtain ⟨⟨taken, tx⟩, push, _⟩ := Library.bind_ok_inv ran
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (ran'.symm.trans
          (udpSockets_send_slice_of_push named mutEs here (.taken read found goes) mutRow push)))
        cases taken with
        | false =>
          obtain rfl := UdpLayerTop.push_refused _ _ _ _ push
          exact .full selected read found goes push mutRow entries rfl
        | true => exact .queued selected found goes push (udpSplitRowWritten_of_back rows mutRow _) entries rfl

end StackGlue.Poll
