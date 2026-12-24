import StackProofs.Top.Glue.PollEgressState
import StackProofs.Top.Glue.PollPublicUdpSplitSendRun

/-! # The public `send_room` and `send_written` of a UDP socket

Each is one call on the socket table. The interface, the device and the TCP sockets
are not its arguments. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

/-- One public `send_room` or one public `send_written`, with its arguments, its answer
and the native call that gave it. `room` is the call and the loan: the table is the
caller's again once `written`, of the length given, lies in the run. -/
inductive NativeUdpSplitSend (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : State) : Type where
  | room (handle : sockets.UdpHandle) (len : Usize) (to_ : sockets.udp.UdpTo)
      (answer : core.result.Result (Slice U8) sockets.udp.UdpSendError)
      (back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks) (written : Slice U8)
      {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
      (ran : sockets.udp_calls.UdpSockets.send_room udp before.sockets.udp st handle len to_ = ok (answer, back))
      (length : ∀ first, answer = .Ok first → written.length = first.length)
      (returned : after.sockets.udp = back (udpRoomReturned answer written))
      (rest : after = { before with sockets := { before.sockets with udp := after.sockets.udp } }) :
      NativeUdpSplitSend udp before after
  | written (handle : sockets.UdpHandle) (answer : core.result.Result Unit sockets.udp.UdpSendError)
      {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
      (ran : sockets.udp_calls.UdpSockets.send_written udp before.sockets.udp st handle =
        ok (answer, after.sockets.udp))
      (rest : after = { before with sockets := { before.sockets with udp := after.sockets.udp } }) :
      NativeUdpSplitSend udp before after

/-- What the call did to the table. -/
def NativeUdpSplitSend.Observation {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : State}
    (call : NativeUdpSplitSend udp before after) : Prop :=
  match call with
  | .room (st := st) handle len to_ answer _ octets _ _ _ _ =>
    UdpSendRoomCall udp before.sockets.udp st handle len to_ octets answer after.sockets.udp
  | .written (st := st) handle answer _ _ =>
    UdpSendWrittenCall udp before.sockets.udp st handle answer after.sockets.udp

/-- What either call keeps, whatever it answers. The interface holds the clock, Link
and IP. The layer keeps everything but its rows: the sources, the sizes, the turn, the
owed error and the deferral. Every handle names what it named. -/
structure UdpSplitSendKeeps (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : State) : Prop where
  state : after = { before with sockets := { before.sockets with udp := after.sockets.udp } }
  ifaceState : after.ifaceState = before.ifaceState
  dev : after.dev = before.dev
  tcp : after.sockets.tcp = before.sockets.tcp
  config : after.sockets.config_gen = before.sockets.config_gen
  table : after.sockets.udp = { before.sockets.udp with
    udp := { before.sockets.udp.udp with rows := after.sockets.udp.udp.rows }, entries := after.sockets.udp.entries }
  rowCount : (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.count after.sockets.udp.udp.rows =
    (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.count before.sockets.udp.udp.rows
  /-- Only a row's send queue can change: never its port, address, checks, lookup,
  deferral or receive queue. -/
  rows : ∀ i row, (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row before.sockets.udp.udp.rows i =
      ok (some row) → ∃ tx, (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row
        after.sockets.udp.udp.rows i = ok (some { row with tx := tx })
  noRows : ∀ i, (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row before.sockets.udp.udp.rows i = ok none →
    (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row after.sockets.udp.udp.rows i = ok none
  /-- Only an entry's reservation can change. -/
  entries : ∃ old new : Slice sockets.UdpEntry,
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.sockets.udp.entries = ok old ∧
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.sockets.udp.entries = ok new ∧
    new.length = old.length ∧ ∀ (i : Nat) entry, old.val[i]? = some entry →
      ∃ pending, new.val[i]? = some (udpEntryReserved entry pending)
  handles : ∀ handle, sockets.udp.UdpSockets.row_of udp after.sockets.udp handle =
    sockets.udp.UdpSockets.row_of udp before.sockets.udp handle

/-- What either call keeps of the socket table alone. -/
structure UdpSplitTableKept (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) : Prop where
  table : after = { before with udp := { before.udp with rows := after.udp.rows }, entries := after.entries }
  rowCount : (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.count after.udp.rows =
    (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.count before.udp.rows
  rows : ∀ i row, (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row before.udp.rows i = ok (some row) →
    ∃ tx, (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row after.udp.rows i = ok (some { row with tx := tx })
  noRows : ∀ i, (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row before.udp.rows i = ok none →
    (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row after.udp.rows i = ok none
  entries : ∃ old new : Slice sockets.UdpEntry,
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok old ∧
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok new ∧
    new.length = old.length ∧ ∀ (i : Nat) entry, old.val[i]? = some entry →
      ∃ pending, new.val[i]? = some (udpEntryReserved entry pending)

/-- Entries that are the same storage. -/
theorem udpEntries_same {udp : sockets.UdpMemory UM UE U P Rows Addr} (entriesLaw : EntriesLaw udp) (entries : UE) :
    ∃ old new : Slice sockets.UdpEntry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref entries = ok old ∧
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref entries = ok new ∧ new.length = old.length ∧
      ∀ (i : Nat) entry, old.val[i]? = some entry → ∃ pending, new.val[i]? = some (udpEntryReserved entry pending) := by
  obtain ⟨es, _, read, _, _⟩ := entriesLaw entries
  exact ⟨es, es, read, read, rfl, fun _ entry h => ⟨entry.pending, h⟩⟩

/-- Entries with one reservation written. -/
theorem UdpSplitEntryWritten.reserves {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UE}
    {slot : Usize} {entry : sockets.UdpEntry} {pending : sockets.udp.Pending}
    (written : UdpSplitEntryWritten udp before after slot entry (udpEntryReserved entry pending)) :
    ∃ old new : Slice sockets.UdpEntry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before = ok old ∧
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after = ok new ∧ new.length = old.length ∧
      ∀ (i : Nat) entry, old.val[i]? = some entry → ∃ pending, new.val[i]? = some (udpEntryReserved entry pending) := by
  obtain ⟨old, new, readOld, readNew, at_, isNew⟩ := written
  refine ⟨old, new, readOld, readNew, by simp only [Slice.length, isNew, List.length_set], fun i e here => ?_⟩
  by_cases same_ : slot.val = i
  · subst same_
    obtain rfl := Option.some.inj (at_.symm.trans here)
    exact ⟨pending, by rw [isNew]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 at_).1⟩
  · exact ⟨e.pending, by rw [isNew, List.getElem?_set_ne same_]; exact here⟩

/-- A row with another send queue. -/
theorem UdpSplitRowWritten.sends {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : Rows} {slot : Usize}
    {row : Socket U P} {tx : Queue U P} (written : UdpSplitRowWritten udp before after slot row { row with tx := tx }) :
    (∀ i old, (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok (some old) →
      ∃ tx, (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some { old with tx := tx })) ∧
    ∀ i, (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok none →
      (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok none := by
  refine ⟨fun i old here => ?_, fun i here => ?_⟩
  · by_cases same_ : i = slot
    · subst same_
      obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans written.read))
      exact ⟨tx, written.wrote⟩
    · exact ⟨old.tx, (written.other i same_).trans here⟩
  · by_cases same_ : i = slot
    · subst same_
      cases Library.ok_inj (here.symm.trans written.read)
    · exact (written.other i same_).trans here

theorem UdpSplitTableKept.of_same_rows {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    (table : after = { before with udp := { before.udp with rows := after.udp.rows }, entries := after.entries })
    (rows : UdpSplitRowsSame udp before.udp.rows after.udp.rows)
    (entries : ∃ old new : Slice sockets.UdpEntry,
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok old ∧
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok new ∧
      new.length = old.length ∧ ∀ (i : Nat) entry, old.val[i]? = some entry →
        ∃ pending, new.val[i]? = some (udpEntryReserved entry pending)) : UdpSplitTableKept udp before after :=
  ⟨table, rows.count, fun i row here => ⟨row.tx, (rows.rows i).trans here⟩, fun i here => (rows.rows i).trans here,
    entries⟩

theorem UdpSendRoomCall.table {udp : sockets.UdpMemory UM UE U P Rows Addr} (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo} {written : Slice U8}
    {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS} (call : UdpSendRoomCall udp before st handle len to_ written answer after) : UdpSplitTableKept udp before after := by
  cases call with
  | invalidHandle | noRow => exact .of_same_rows rfl ⟨rfl, fun _ => rfl⟩ (udpEntries_same entriesLaw _)
  | ends _ _ _ kept | unheld _ _ _ _ _ kept | full _ _ _ _ kept =>
    have same_ : after.entries = before.entries := by rw [kept.frame]
    exact .of_same_rows (by rw [same_]; exact kept.frame) kept.rows
      (by rw [same_]; exact udpEntries_same entriesLaw _)
  | room _ _ _ _ _ _ rows entries frame _ =>
    exact ⟨frame, rows.count, rows.sends.1, rows.sends.2, entries.reserves⟩

theorem UdpSendWrittenCall.table {udp : sockets.UdpMemory UM UE U P Rows Addr} (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (call : UdpSendWrittenCall udp before st handle answer after) : UdpSplitTableKept udp before after := by
  cases call with
  | invalidHandle => exact .of_same_rows rfl ⟨rfl, fun _ => rfl⟩ (udpEntries_same entriesLaw _)
  | noRoom _ _ entries frame | noRow _ _ _ entries frame =>
    have same_ : after.udp = before.udp := by rw [frame]
    exact .of_same_rows (by rw [same_]; exact frame) (by rw [same_]; exact ⟨rfl, fun _ => rfl⟩) entries.reserves
  | moved _ _ _ _ _ rows entries frame | refused _ _ _ _ _ rows entries frame => exact .of_same_rows frame rows entries.reserves
  | queued _ _ _ _ _ rows entries frame =>
    exact ⟨frame, rows.count, rows.sends.1, rows.sends.2, entries.reserves⟩

theorem NativeUdpSplitSend.observed {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : State}
    (call : NativeUdpSplitSend udp before after) : call.Observation := by
  cases call with
  | @room handle len to_ answer back written _ _ st ran length returned =>
    show UdpSendRoomCall udp before.sockets.udp st handle len to_ written answer after.sockets.udp
    rw [returned]
    exact udpSockets_send_room_call storage entriesLaw ran written length
  | written handle answer ran => exact udpSockets_send_written_call storage entriesLaw ran

theorem NativeUdpSplitSend.keeps {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : State}
    (call : NativeUdpSplitSend udp before after) : UdpSplitSendKeeps udp before after := by
  have state : after = { before with sockets := { before.sockets with udp := after.sockets.udp } } := by
    cases call with
    | room _ _ _ _ _ _ _ _ _ rest | written _ _ _ rest => exact rest
  obtain ⟨table, rowCount, rows, noRows, entries⟩ :
      UdpSplitTableKept udp before.sockets.udp after.sockets.udp := by
    have seen := call.observed storage entriesLaw
    cases call with
    | room => exact UdpSendRoomCall.table entriesLaw seen
    | written => exact UdpSendWrittenCall.table entriesLaw seen
  refine ⟨state, by rw [state], by rw [state], by rw [state], by rw [state], table, rowCount, rows, noRows, entries,
    fun handle => ?_⟩
  obtain ⟨old, new, readOld, readNew, size, each⟩ := entries
  rw [udpRow_of_eq readOld, udpRow_of_eq readNew]
  cases h : old.val[handle.row.val]? with
  | none =>
    have : new.val[handle.row.val]? = none := by
      rw [List.getElem?_eq_none_iff] at h ⊢
      have size' : new.val.length = old.val.length := size
      omega
    rw [this]
  | some entry =>
    obtain ⟨pending, now⟩ := each _ _ h
    rw [now]
    rfl

/-- Each is a step of `UdpSplitRun`. -/
theorem NativeUdpSplitSend.step {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : State}
    (call : NativeUdpSplitSend udp before after) :
    UdpSplitStep udp before.sockets.udp after.sockets.udp := by
  cases call with
  | room handle len to_ answer back written ran length returned =>
    exact .room handle len to_ answer back written ran length returned
  | written handle answer ran => exact .written handle answer ran

end StackGlue.Poll
