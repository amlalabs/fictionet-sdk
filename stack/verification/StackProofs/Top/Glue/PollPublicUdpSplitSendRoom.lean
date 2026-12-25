import StackProofs.Top.Glue.PollPublicUdpSplitSendTable
import StackProofs.Top.Glue.PollPublicUdpSplitSendSource

/-! # The native results of `send_room`

Each literal call, with the octets its caller left in the run, is one that
`UdpSendRoomCall` describes. The body of `send_room` is read here only. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "entriesOf" udp => sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

/-- What goes back to the run when the loan ends with `returned`: the octets the caller left
there, or the ones `first` that were shown. -/
private def udpRoomLeft (first : Slice U8) : core.result.Result (Slice U8) sockets.udp.UdpSendError → Slice U8
  | .Ok written => written
  | .Err _ => first

/-- The native run of `send_room`, with the table for whatever goes back when the loan ends. -/
private inductive UdpSendRoomRun (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : UdpSocks)
    {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS) (handle : sockets.UdpHandle) (len : Usize)
    (to_ : sockets.udp.UdpTo) (back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks) :
    core.result.Result (Slice U8) sockets.udp.UdpSendError → Prop
  | invalidHandle (refused : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ()))
      (after : ∀ returned, back returned = before) :
      UdpSendRoomRun udp before st handle len to_ back (.Err .InvalidHandle)
  | refused {slot : Usize} {entry : sockets.UdpEntry} {why : sockets.udp.UdpSendError}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (now : UdpEndsNow udp before st slot entry.df_mode to_ len (.Err why))
      (after : ∀ returned, back returned = before) :
      UdpSendRoomRun udp before st handle len to_ back (.Err why)
  | full {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P}
      {ends : addresses.Address × addresses.Address × SourceCheck} {rowBack : Option (Socket U P) → Rows}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (read : (rowsOf udp).row before.udp.rows slot = ok (some row))
      (found : udpSendEnds udp before st entry.df_mode row to_ len = ok (.Ok ends))
      (mutRow : (rowsOf udp).row_mut before.udp.rows slot = ok (some row, rowBack))
      (none_ : udpSplitPlace udp row len = ok none)
      (after : ∀ returned, back returned =
        { before with udp := { before.udp with rows := rowBack (some row) } }) :
      UdpSendRoomRun udp before st handle len to_ back (.Err .WouldBlock)
  | room {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P} {loc : addresses.Address}
      {check : SourceCheck} {rowBack : Option (Socket U P) → Rows} {place last : Usize} {first old : Slice U8}
      {octetsBack : Slice U8 → P} {put : Slice U8 → Slice U8} {entries : UE}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (found : udpSendEnds udp before st entry.df_mode row to_ len = ok (.Ok (loc, to_.remote.address, check)))
      (goes : udpSourceRefused st row.bootstrap (loc, to_.remote.address, check) = ok false)
      (mutRow : (rowsOf udp).row_mut before.udp.rows slot = ok (some row, rowBack))
      (placed : udpSplitPlace udp row len = ok (some place)) (ends : place + len = ok last)
      (mutOld : (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst.as_mut row.tx.payload = ok (old, octetsBack))
      (cut : core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start := place, «end» := last } old =
        ok (first, put))
      (wrote : UdpSplitEntryWritten udp before.entries entries slot entry
        (udpEntryReserved entry ⟨to_, place, len⟩))
      (after : ∀ returned, back returned = { before with
        udp := { before.udp with rows := rowBack (some { row with
          tx := { row.tx with payload := octetsBack (put (udpRoomLeft first returned)) } }) }, entries := entries }) :
      UdpSendRoomRun udp before st handle len to_ back (.Ok first)

private theorem send_room_run {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (rowsOf udp)) (entriesLaw : EntriesLaw udp) {before : UdpSocks}
    {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_room udp before st handle len to_ = ok (answer, back)) :
    UdpSendRoomRun udp before st handle len to_ back answer := by
  unfold sockets.udp_calls.UdpSockets.send_room at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact .invalidHandle named fun _ => rfl
  | Ok slot =>
    dsimp only at ran
    obtain ⟨es, entriesBack, readEs, mutEs, keepEs⟩ := entriesLaw before.entries
    obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
    obtain ⟨_, readEs', at_⟩ := selected.read
    obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
    have here : es[slot]? = some entry := at_
    simp only [readEs, Std.bind_ok, core.slice.Slice.get, here] at ran
    obtain ⟨judged, now, ran⟩ := Library.bind_ok_inv ran
    have now := ends_now_iff.1 now
    cases judged with
    | Err why =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact .refused selected now fun _ => rfl
    | Ok ends =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
      obtain ⟨loc, rem, check⟩ := ends
      cases now with
      | @taken row _ read found goes =>
        obtain rfl := (udpSplitEnds_source (udpSendEnds_taken found)).2.2.1
        obtain ⟨o, rowBack, readRow, mutRow⟩ := rows.1 before.udp.rows slot
        obtain rfl := Library.ok_inj (read.symm.trans readRow)
        simp only [mutRow, Std.bind_ok, uncurry_apply_pair] at ran
        obtain ⟨placed, place_, ran⟩ := Library.bind_ok_inv ran
        cases placed with
        | none =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
          exact .full selected read found mutRow place_ fun _ => rfl
        | some place =>
          simp only [mutEs, core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, here] at ran
          obtain ⟨entries, stored, ran⟩ := Library.bind_ok_inv ran
          obtain rfl : entriesBack (es.set_opt slot
              (some (udpEntryReserved entry ⟨to_, place, len⟩))) = entries := Library.ok_inj stored
          obtain ⟨last, hlast, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨⟨old, octetsBack⟩, mutOld, ran⟩ := Library.bind_ok_inv ran
          simp only [uncurry_apply_pair] at ran
          obtain ⟨⟨first, put⟩, cut, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
          rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at cut
          exact .room selected found goes mutRow place_ hlast mutOld cut
            (udpSplitEntryWritten_of_back readEs keepEs at_ _) (fun returned => by cases returned <;> rfl)

theorem udpSockets_send_room_call {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before : UdpSocks}
    {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_room udp before st handle len to_ = ok (answer, back))
    (written : Slice U8) (length : ∀ first, answer = .Ok first → written.length = first.length) :
    UdpSendRoomCall udp before st handle len to_ written answer (back (udpRoomReturned answer written)) := by
  have same_ : UdpRoomRefused udp before before := ⟨rfl, rfl, fun _ => rfl⟩
  cases send_room_run storage.rows entriesLaw ran with
  | invalidHandle refused after => rw [after]; exact .invalidHandle refused
  | refused selected now after =>
    rw [after]
    cases now with
    | noRow _ missing => exact .noRow selected missing
    | ends read refused => exact .ends selected read refused same_
    | source read found refused => exact .source selected read found refused same_
  | full selected read found mutRow none_ after =>
    rw [after]
    exact .full selected read found none_ ⟨rfl, udpSplitRowsSame_of_back storage.rows mutRow⟩
  | @room slot entry row loc check rowBack place last first old octetsBack put entries selected found goes mutRow placed ends
      mutOld cut wrote after =>
    rw [after]
    obtain ⟨old', octetsBack', readOld, mutOld', keepOld⟩ := storage.payload row.tx.payload
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (mutOld.symm.trans mutOld'))
    have valLast := Library.add_val ends
    have inside : last.val ≤ old.length := by
      by_contra past
      unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at cut
      split at cut
      · rename_i h; exact past h.2
      · simp at cut
    obtain ⟨first', put', cut', shape⟩ := UdpLayerRfc.range_mut_spec
      ({ start := place, «end» := last } : core.ops.range.Range Usize) old
      (by show place.val ≤ last.val; omega) inside
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (cut'.symm.trans cut))
    have firstLen : first'.length = len.val := by
      rw [shape.length]; show last.val - place.val = _; omega
    have size : written.length = len.val := (length _ rfl).trans firstLen
    have written_ : (put' written).val = old.val.setSlice! place.val written.val := by
      rw [shape.write, Slice.setSlice!_val]
    exact .room selected found placed readOld
      ⟨by
        rw [shape.val]
        show old.val.slice place.val last.val = _
        rw [List.slice, valLast, Nat.add_sub_cancel_left]; rfl, firstLen⟩
      ⟨rfl, old, put' written, readOld, keepOld (put' written)
          (by show (put' written).val.length = old.val.length; rw [written_, List.length_setSlice!]),
        by omega, written_⟩
      (udpSplitRowWritten_of_back storage.rows mutRow _) wrote rfl goes

/-- A refusal gives nothing to fill: the table does not depend on what goes back. And a caller
that gives a refusal back for a run leaves the octets that were shown there. -/
theorem udpSockets_send_room_back {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (rowsOf udp)) (entriesLaw : EntriesLaw udp) {before : UdpSocks}
    {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_room udp before st handle len to_ = ok (answer, back)) :
    (∀ why, answer = .Err why → ∀ one other, back one = back other) ∧
      ∀ first, answer = .Ok first → ∀ why, back (.Err why) = back (.Ok first) := by
  cases send_room_run rows entriesLaw ran with
  | invalidHandle _ after | refused _ _ after | full _ _ _ _ _ after =>
    exact ⟨fun _ _ one other => (after one).trans (after other).symm, fun _ is => nomatch is⟩
  | room _ _ _ _ _ _ _ _ _ after =>
    refine ⟨fun _ is => (nomatch is), fun _ is why => ?_⟩
    cases is
    rw [after, after]
    rfl

/-- The writes, for whatever goes back, a run of another length too: none that is read, or the
octets of the socket's own row and its reservation. -/
theorem udpSockets_send_room_writes {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (rowsOf udp)) (entriesLaw : EntriesLaw udp) {before : UdpSocks}
    {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_room udp before st handle len to_ = ok (answer, back))
    (returned : core.result.Result (Slice U8) sockets.udp.UdpSendError) :
    UdpRoomRefused udp before (back returned) ∨
      ∃ (slot : Usize) (entry : sockets.UdpEntry) (row : Socket U P) (payload : P) (place : Usize)
        (loc : addresses.Address) (check : SourceCheck),
        UdpSplitEntryAt udp before handle slot entry ∧
        udpSendEnds udp before st entry.df_mode row to_ len = ok (.Ok (loc, to_.remote.address, check)) ∧
        UdpSplitRowWritten udp before.udp.rows (back returned).udp.rows slot row
          { row with tx := { row.tx with payload := payload } } ∧
        UdpSplitEntryWritten udp before.entries (back returned).entries slot entry
          (udpEntryReserved entry ⟨to_, place, len⟩) ∧
        back returned = { before with
          udp := { before.udp with rows := (back returned).udp.rows }, entries := (back returned).entries } := by
  cases send_room_run rows entriesLaw ran with
  | invalidHandle _ after | refused _ _ after => rw [after]; exact .inl ⟨rfl, rfl, fun _ => rfl⟩
  | full _ _ _ mutRow _ after => rw [after]; exact .inl ⟨rfl, udpSplitRowsSame_of_back rows mutRow⟩
  | room selected found _ mutRow _ _ _ _ wrote after =>
    rw [after]
    exact .inr ⟨_, _, _, _, _, _, _, selected, found, udpSplitRowWritten_of_back rows mutRow _, wrote, rfl⟩

/-- Where a row written back as it was is the same storage, a refusal leaves the same table. -/
theorem udpSockets_send_room_refused_eq {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : ∀ t i o back, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t i
      = ok (o, back) → back o = t)
    {before : sockets.udp.UdpSockets UM UE U P Rows Addr} {handle : sockets.UdpHandle} {len : Usize}
    {to_ : sockets.udp.UdpTo} {why : sockets.udp.UdpSendError}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → sockets.udp.UdpSockets UM UE U P Rows Addr}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_room udp before st handle len to_ = ok (.Err why, back)) (returned) :
    back returned = before := by
  unfold sockets.udp_calls.UdpSockets.send_room at ran
  obtain ⟨r, _, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); rfl
  | Ok slot =>
    dsimp only at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨entry?, _, ran⟩ := Library.bind_ok_inv ran
    cases entry? with
    | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); rfl
    | some entry =>
      obtain ⟨judged, _, ran⟩ := Library.bind_ok_inv ran
      cases judged with
      | Err _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); rfl
      | Ok ends =>
        obtain ⟨loc, rem, check⟩ := ends
        obtain ⟨⟨o, rowBack⟩, mutRow, ran⟩ := Library.bind_ok_inv ran
        have same_ : { before with udp := { before.udp with rows := rowBack o } } = before := by
          rw [rows _ _ _ _ mutRow]
        simp only [uncurry_apply_pair] at ran
        cases o with
        | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); exact same_
        | some row =>
          obtain ⟨placed, _, ran⟩ := Library.bind_ok_inv ran
          cases placed with
          | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); exact same_
          | some place =>
            dsimp only at ran
            obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
            simp only [uncurry_apply_pair] at ran
            obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
            simp only [uncurry_apply_pair] at ran
            obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
            simp only [uncurry_apply_pair] at ran
            obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
            simp only [uncurry_apply_pair] at ran
            cases (Prod.mk.inj (Library.ok_inj ran)).1

/-- A handle that names no socket gets no run, and the table stays. -/
theorem udpSockets_send_room_of_stale {udp : sockets.UdpMemory UM UE U P Rows Addr} {before : UdpSocks}
    {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (refused : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ())) :
    ∃ back, sockets.udp_calls.UdpSockets.send_room udp before st handle len to_ = ok (.Err .InvalidHandle, back) ∧
      ∀ returned, back returned = before := by
  refine ⟨fun _ => before, ?_, fun _ => rfl⟩
  unfold sockets.udp_calls.UdpSockets.send_room
  rw [refused, Std.bind_ok]

/-- A datagram native code refuses now gets no run. -/
theorem udpSockets_send_room_of_refused {udp : sockets.UdpMemory UM UE U P Rows Addr} (entriesLaw : EntriesLaw udp)
    {before : UdpSocks} {handle : sockets.UdpHandle} {slot len : Usize} {to_ : sockets.udp.UdpTo}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS} {entry : sockets.UdpEntry} {why : sockets.udp.UdpSendError}
    (selected : UdpSplitEntryAt udp before handle slot entry)
    (now : UdpEndsNow udp before st slot entry.df_mode to_ len (.Err why)) :
    ∃ back, sockets.udp_calls.UdpSockets.send_room udp before st handle len to_ = ok (.Err why, back) := by
  obtain ⟨es, _, readEs, _, _⟩ := entriesLaw before.entries
  obtain ⟨_, readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : es[slot]? = some entry := at_
  unfold sockets.udp_calls.UdpSockets.send_room
  simp only [selected.selected, Std.bind_ok, readEs, core.slice.Slice.get, here, ends_now_iff.2 now]
  exact ⟨_, rfl⟩

/-- A datagram that may go gets no run when the queue has none. -/
theorem udpSockets_send_room_of_full {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (rowsOf udp))
    (entriesLaw : EntriesLaw udp) {before : UdpSocks} {handle : sockets.UdpHandle} {slot len : Usize}
    {row : Socket U P} {to_ : sockets.udp.UdpTo} {ends : addresses.Address × addresses.Address × SourceCheck}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS} {entry : sockets.UdpEntry}
    (selected : UdpSplitEntryAt udp before handle slot entry)
    (read : (rowsOf udp).row before.udp.rows slot = ok (some row))
    (now : UdpEndsNow udp before st slot entry.df_mode to_ len (.Ok ends))
    (none_ : udpSplitPlace udp row len = ok none) :
    ∃ back, sockets.udp_calls.UdpSockets.send_room udp before st handle len to_ = ok (.Err .WouldBlock, back) := by
  obtain ⟨es, _, readEs, _, _⟩ := entriesLaw before.entries
  obtain ⟨_, readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : es[slot]? = some entry := at_
  obtain ⟨o, rowBack, readRow, mutRow⟩ := rows.1 before.udp.rows slot
  obtain rfl := Library.ok_inj (read.symm.trans readRow)
  unfold sockets.udp_calls.UdpSockets.send_room
  simp only [selected.selected, Std.bind_ok, readEs, core.slice.Slice.get, here, ends_now_iff.2 now, mutRow,
    uncurry_apply_pair, none_]
  exact ⟨_, rfl⟩

/-- Every refusal leaves the entries as the same storage, an earlier reservation
among them, and every row as it read, octets included. -/
theorem UdpSendRoomCall.refused {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo} {written : Slice U8}
    {why : sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS} (call : UdpSendRoomCall udp before st handle len to_ written (.Err why) after) : UdpRoomRefused udp before after := by
  cases call with
  | invalidHandle | noRow => exact ⟨rfl, rfl, fun _ => rfl⟩
  | ends _ _ _ kept | source _ _ _ _ kept | full _ _ _ _ kept => exact kept

/-- `send_room` gives a run whenever the addresses and the size are taken and the queue
has one, whatever was refused or reserved before. -/
theorem udpSockets_send_room_of_fits {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before : UdpSocks}
    {handle : sockets.UdpHandle} {slot place len : Usize} {row : Socket U P} {to_ : sockets.udp.UdpTo}
    {ends : addresses.Address × addresses.Address × SourceCheck} {es : List Meta} {met : Slice Meta}
    {octets : Slice U8} (read : (rowsOf udp).row before.udp.rows slot = ok (some row))
    (view : UdpQueue.View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met octets) {RS MS : Std.Usize}
    {st : fictionet_stack.Stack RS MS} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp before handle slot entry)
    (found : udpSendEnds udp before st entry.df_mode row to_ len = ok (.Ok ends))
    (goes : udpSourceRefused st row.bootstrap ends = ok false)
    (placed : udpSplitPlace udp row len = ok (some place)) :
    ∃ first back, sockets.udp_calls.UdpSockets.send_room udp before st handle len to_ = ok (.Ok first, back) := by
  obtain ⟨es', entriesBack, readEs, mutEs, _⟩ := entriesLaw before.entries
  obtain ⟨_, readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : es'[slot]? = some entry := at_
  obtain ⟨o, rowBack, readRow, mutRow⟩ := storage.rows.1 before.udp.rows slot
  obtain rfl := Library.ok_inj (read.symm.trans readRow)
  obtain ⟨old, octetsBack, readOld, mutOld, _⟩ := storage.payload row.tx.payload
  obtain rfl := Library.ok_inj (view.hpay.symm.trans readOld)
  have fits := (udpPlace_placement view placed).fits
  obtain ⟨last, hlast, valLast⟩ := Library.ok_of_spec (Usize.add_spec (x := place) (y := len)
    (by have := view.fitsP; omega))
  obtain ⟨first, put_, hfirst, _⟩ := UdpLayerRfc.range_mut_spec
    ({ start := place, «end» := last } : core.ops.range.Range Usize) octets
    (by show place.val ≤ last.val; omega) (by show last.val ≤ octets.length; omega)
  obtain ⟨loc, rem, check⟩ := ends
  unfold sockets.udp_calls.UdpSockets.send_room
  cases check <;>
  · simp only [selected.selected, Std.bind_ok, readEs, core.slice.Slice.get, here,
      ends_now_iff.2 (.taken read found goes), mutRow, uncurry_apply_pair, placed, mutEs, core.slice.Slice.get_mut,
      hlast, mutOld, Slice.index_mut_SliceIndexRangeUsizeSliceInst, hfirst]
    exact ⟨_, _, rfl⟩

end StackGlue.Poll
