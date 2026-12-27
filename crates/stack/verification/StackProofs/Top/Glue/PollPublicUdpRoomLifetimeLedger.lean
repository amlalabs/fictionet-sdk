import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeEffect
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimePlace
import StackProofs.Top.Glue.PollPublicUdpSplitSendSource

/-! # One UDP reservation through a history of public calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- Every send queue reads as a ring of datagrams. -/
def UdpSendQueuesRead (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (table : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop :=
  ∀ i row, (rowsOf udp).row table.udp.rows i = ok (some row) → ∃ es met pay,
    UdpQueue.View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay

/-- What one public call does to a room that stands. Unless the call is in `Ends` or
gives the handle another room, the same room stands after it, with the same octets, and
the row has only aged. A call in `Ends` leaves none. -/
theorem NativeUdpRoomCall.room (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : State} (call : NativeUdpRoomCall driver tcp udp before after) (minted : call.Minted)
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before.sockets.udp capacity) {handle : sockets.UdpHandle}
    (named : handle.tag ≠ 0#u64) {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending} {written : Slice U8}
    (live : UdpRoomLive udp before.sockets.udp handle slot row pending written) :
    (¬ call.Ends handle → (∀ w, ¬ call.Gives handle w) →
      ∃ next, UdpRowAged (memOf udp) row next ∧
        UdpRoomLive udp after.sockets.udp handle slot next pending written) ∧
    (call.Ends handle → UdpRoomOver udp after.sockets.udp handle) := by
  obtain ⟨stays, ended⟩ := (call.effect storage entriesLaw minted table).room table named live
  exact ⟨fun no none_ => stays no fun h => h.elim none_, ended⟩

/-- A handle without a room gets one only from an accepted `send_room`. -/
theorem NativeUdpRoomCall.over (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : State} (call : NativeUdpRoomCall driver tcp udp before after) (minted : call.Minted)
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before.sockets.udp capacity) {handle : sockets.UdpHandle}
    (over : UdpRoomOver udp before.sockets.udp handle)
    (none_ : ∀ w, ¬ call.Gives handle w) : UdpRoomOver udp after.sockets.udp handle := by
  exact (call.effect storage entriesLaw minted table).over entriesLaw over fun h => h.elim none_

/-- The accepted `send_room` itself, on a table whose queues read back: its room stands
when it returns, whatever room or none it had before, and is where the queue puts such a datagram now. -/
theorem NativeUdpRoomCall.given (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : State} (call : NativeUdpRoomCall driver tcp udp before after)
    (queues : UdpSendQueuesRead udp before.sockets.udp) {handle : sockets.UdpHandle} {written : Slice U8}
    (gives : call.Gives handle written) :
    ∃ slot row pending, UdpRoomLive udp after.sockets.udp handle slot row pending written ∧
      udpTxPlace (memOf udp) row.tx pending.len = ok (some pending.place) := by
  have some_ : 0 < Usize.max := by scalar_tac
  cases call with
  | table | read | permit | endPermit | poll | pollEgress | pollIngress | sync | maintenance | beside =>
    exact gives.elim
  | splitSend call =>
    have seen := call.observed storage entriesLaw
    cases call with
    | written => exact gives.elim
    | room h len to_ answer back octets ran length returned rest =>
      obtain ⟨rfl, rfl, first, rfl⟩ := gives
      change UdpSendRoomCall udp before.sockets.udp _ h len to_ octets (.Ok first) after.sockets.udp at seen
      have size : octets.length = len.val := by
        cases seen with
        | room _ _ _ _ shown => exact (length _ rfl).trans shown.2
      cases seen with
      | @room _ slot entry row tx loc check place _ old selected found placed readOld shown filled rows entries =>
        obtain ⟨es, met, pay, view⟩ := queues slot row rows.read
        obtain ⟨pay', view', _⟩ := filled.keeps size view placed
        have now : udpTxPlace (memOf udp) tx len = ok (some place) := (filled.place len).trans placed
        obtain ⟨fits, inside⟩ := filled.inside view'.hpay
        rw [size] at fits inside
        have count : len ≠ core.num.Usize.MAX := by
          have most := view'.fitsP
          rintro rfl
          rw [show (core.num.Usize.MAX).val = Usize.max from rfl] at fits
          omega
        exact ⟨slot, { row with tx := tx }, ⟨to_, place, len⟩,
          ⟨⟨⟨_, entries.selects selected rfl, rfl⟩, count, size, rows.wrote, ⟨pay', view'.hpay, fits, inside⟩⟩,
          (udpSplitEnds_source (udpSendEnds_taken found)).1, tx, es, met, pay', view', now, .refl _⟩, now⟩

/-- The table of entries stays well formed through every public call. -/
theorem NativeUdpRoomCall.occupied (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : State} (call : NativeUdpRoomCall driver tcp udp before after) (minted : call.Minted)
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before.sockets.udp capacity) :
    UdpSocketOccupiedTable udp after.sockets.udp capacity := by
  exact (call.effect storage entriesLaw minted table).occupied storage.rows table

/-- No call makes a reservation but an accepted `send_room`: each is a step of lane
165's `UdpSplitRun`. -/
theorem NativeUdpRoomCall.step (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : State} (call : NativeUdpRoomCall driver tcp udp before after) (minted : call.Minted)
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before.sockets.udp capacity) :
    UdpSplitStep udp before.sockets.udp after.sockets.udp := by
  have other : (∀ h w, ¬ call.Gives h w) → UdpSplitStep udp before.sockets.udp after.sockets.udp := fun no =>
    .other ((call.effect storage entriesLaw minted table).reservations entriesLaw storage.rows
      fun h gives => gives.elim (no h))
  cases call with
  | splitSend call => exact call.step
  | table | read | permit | endPermit | poll | pollEgress | pollIngress | sync | maintenance | beside =>
    exact other fun _ _ h => h

/-- The room a handle has after a history, read from the calls in order. -/
inductive UdpRoomLedger (handle : sockets.UdpHandle) {start : State} :
    {last : State} → NativeUdpRoomCalls driver tcp udp start last → Option (Usize × sockets.udp.Pending × Slice U8) → Prop
  | nil : UdpRoomLedger handle .nil none
  | gave {middle last : State} {calls : NativeUdpRoomCalls driver tcp udp start middle}
      {call : NativeUdpRoomCall driver tcp udp middle last} {had slot pending written} {row : Socket U P}
      (ledger : UdpRoomLedger handle calls had) (gives : call.Gives handle written)
      (stands : UdpRoomLive udp last.sockets.udp handle slot row pending written) :
      UdpRoomLedger handle (calls.step call) (some (slot, pending, written))
  | kept {middle last : State} {calls : NativeUdpRoomCalls driver tcp udp start middle}
      {call : NativeUdpRoomCall driver tcp udp middle last} {slot pending written}
      (ledger : UdpRoomLedger handle calls (some (slot, pending, written))) (none_ : ∀ w, ¬ call.Gives handle w)
      (keeps : ¬ call.Ends handle) : UdpRoomLedger handle (calls.step call) (some (slot, pending, written))
  | ended {middle last : State} {calls : NativeUdpRoomCalls driver tcp udp start middle}
      {call : NativeUdpRoomCall driver tcp udp middle last} {slot pending written}
      (ledger : UdpRoomLedger handle calls (some (slot, pending, written))) (ends : call.Ends handle) :
      UdpRoomLedger handle (calls.step call) none
  | still {middle last : State} {calls : NativeUdpRoomCalls driver tcp udp start middle}
      {call : NativeUdpRoomCall driver tcp udp middle last} (ledger : UdpRoomLedger handle calls none)
      (none_ : ∀ w, ¬ call.Gives handle w) : UdpRoomLedger handle (calls.step call) none

/-- The send queues read back wherever the history gives a room. -/
def NativeUdpRoomCalls.GivesFrom {start : State} {last : State} (calls : NativeUdpRoomCalls driver tcp udp start last) : Prop :=
  calls.All fun {b _} call => ∀ h w, call.Gives h w → UdpSendQueuesRead udp b.sockets.udp

/-- What a ledger says of the table: the room in it stands, or there is none. -/
def UdpRoomLedgerHolds (udp : sockets.UdpMemory UM UE U P Rows Addr) (handle : sockets.UdpHandle) (last : State) :
    Option (Usize × sockets.udp.Pending × Slice U8) → Prop
  | some (slot, pending, written) => ∃ row, UdpRoomLive udp last.sockets.udp handle slot row pending written
  | none => UdpRoomOver udp last.sockets.udp handle

/-- Every history has a ledger for every handle, and it is true of the state the history
ends in. `UdpRoomLive.commit` and `UdpRoomOver.written` give the answer of the next
`send_written`. -/
theorem udp_room_ledger (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {start last : State}
    (calls : NativeUdpRoomCalls driver tcp udp start last) (minted : calls.All fun call => call.Minted)
    (queues : calls.GivesFrom) {capacity : Usize} (table : UdpSocketOccupiedTable udp start.sockets.udp capacity)
    {handle : sockets.UdpHandle} (named : handle.tag ≠ 0#u64) (fresh : UdpRoomOver udp start.sockets.udp handle) :
    UdpSocketOccupiedTable udp last.sockets.udp capacity ∧
      UdpSplitRun udp start.sockets.udp last.sockets.udp ∧
      ∃ room, UdpRoomLedger handle calls room ∧ UdpRoomLedgerHolds udp handle last room := by
  induction calls with
  | nil => exact ⟨table, .nil, none, .nil, fresh⟩
  | @step middle last calls call ih =>
    obtain ⟨before_, run, room, ledger, holds⟩ := ih minted.1 queues.1
    refine ⟨call.occupied storage entriesLaw minted.2 before_, run.step (call.step storage entriesLaw minted.2 before_), ?_⟩
    by_cases gives : ∃ w, call.Gives handle w
    · obtain ⟨w, gives⟩ := gives
      obtain ⟨slot, row, pending, live, -⟩ := call.given storage entriesLaw (queues.2 handle w gives) gives
      exact ⟨some (slot, pending, w), .gave ledger gives live, row, live⟩
    · have none_ : ∀ w, ¬ call.Gives handle w := fun w h => gives ⟨w, h⟩
      cases room with
      | none => exact ⟨none, .still ledger none_, call.over storage entriesLaw minted.2 before_ holds none_⟩
      | some loan =>
        obtain ⟨slot, pending, written⟩ := loan
        obtain ⟨row, live⟩ := holds
        obtain ⟨stays, ended⟩ := call.room storage entriesLaw minted.2 before_ named live
        by_cases ends : call.Ends handle
        · exact ⟨none, .ended ledger ends, ended ends⟩
        · obtain ⟨next, _, live'⟩ := stays ends none_
          exact ⟨some (slot, pending, written), .kept ledger none_ ends, next, live'⟩

end StackGlue.Poll
