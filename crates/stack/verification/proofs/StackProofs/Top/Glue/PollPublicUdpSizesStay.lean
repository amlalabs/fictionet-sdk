import StackProofs.Top.Glue.PollNetTraceUdpSendSlice
import StackProofs.Top.Glue.PollPublicSocketObservationsUdpState
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeEffect
import UdpLayer.Top.SizesKept

/-! # The sizes of the queues of a UDP socket

`UdpSizesStay udp before after`: the queues of a socket that a handle names before and after have the sizes they had. Where
rows keep their queues, so do those of every other row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open Machines.Storage StackEffect.StorageSliceVec
open UdpLayerSim (SameMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory}

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {handle : sockets.UdpHandle}

structure UdpSizesStay (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) : Prop where
  some_ : ∀ slot row, (udpRowsOf udp).row before.udp.rows slot = ok (some row) →
    (udp.AT_OPEN = ok false ∨ ∃ handle entry entry', handle.tag ≠ 0#u64 ∧ UdpSplitEntryAt udp before handle slot entry ∧
      UdpSplitEntryAt udp after handle slot entry') →
    ∃ next, (udpRowsOf udp).row after.udp.rows slot = ok (some next) ∧ SameMemory (memOf udp) row next
  none_ : udp.AT_OPEN = ok false → ∀ slot, (udpRowsOf udp).row before.udp.rows slot = ok none →
    (udpRowsOf udp).row after.udp.rows slot = ok none

theorem UdpSizesStay.of_rows (each : ∀ slot row, (udpRowsOf udp).row before.udp.rows slot = ok (some row) →
    ∃ next, (udpRowsOf udp).row after.udp.rows slot = ok (some next) ∧ SameMemory (memOf udp) row next)
    (none_ : ∀ slot, (udpRowsOf udp).row before.udp.rows slot = ok none → (udpRowsOf udp).row after.udp.rows slot = ok none) :
    UdpSizesStay udp before after := ⟨fun slot row read _ => each slot row read, fun _ => none_⟩

theorem UdpSizesStay.same (rows : ∀ i, (udpRowsOf udp).row after.udp.rows i = (udpRowsOf udp).row before.udp.rows i) :
    UdpSizesStay udp before after := .of_rows (fun slot row read => ⟨row, (rows slot).trans read, .refl _⟩)
    fun slot => (rows slot).trans

/-- One row is written. -/
theorem UdpSizesStay.written {slot : Usize} {row next : Socket U P}
    (wrote : UdpSplitRowWritten udp before.udp.rows after.udp.rows slot row next)
    (sizes : SameMemory (memOf udp) row next) : UdpSizesStay udp before after := by
  refine .of_rows (fun i old read => ?_) fun i none_ => ?_ <;> by_cases is : i = slot
  · subst is
    cases Library.ok_inj (read.symm.trans wrote.read)
    exact ⟨next, wrote.wrote, sizes⟩
  · exact ⟨old, (wrote.other i is).trans read, .refl _⟩
  · subst is
    cases Library.ok_inj (none_.symm.trans wrote.read)
  · exact (wrote.other i is).trans none_

variable (storage : UdpStorageLaws (memOf udp))
include storage

private theorem metas : UdpLayerRfc.Lawful (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst := .of_chain storage.metas

private theorem payloads : UdpLayerRfc.Lawful (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
    (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst := .of_chain storage.payload

theorem UdpTableSteady.sizes (kept : UdpTableSteady udp before after) {slot : Usize} {row : Socket U P}
    (read : (udpRowsOf udp).row before.udp.rows slot = ok (some row)) :
    ∃ next, (udpRowsOf udp).row after.udp.rows slot = ok (some next) ∧ SameMemory (memOf udp) row next :=
  (kept.some_ slot row read).imp fun _ next =>
    ⟨next.1, next.2.rxSizes (metas storage) (payloads storage), next.2.tx.sizes (metas storage) (payloads storage)⟩

/-- Closed sockets left their rows, or one more was opened. -/
theorem UdpTableAdded.sizes {mid : UdpSocks} (kept : UdpTableSteady udp before mid) (added : UdpTableAdded udp mid after)
    {capacity : Usize} (table : UdpSocketOccupiedTable udp mid capacity) : UdpSizesStay udp before after := by
  refine ⟨fun slot row read why => ?_, fun keeps slot none_ => (added.none_ slot (kept.none_ slot none_)).resolve_right
    fun gives => nomatch Library.ok_inj (keeps.symm.trans gives.1)⟩
  obtain ⟨between, now, sizes⟩ := kept.sizes storage read
  rcases why with keeps | ⟨_, _, _, minted, selected, -⟩
  · obtain ⟨next, last, reused⟩ := added.some_ slot between now
    refine ⟨next, last, ?_⟩
    cases reused with
    | same => exact sizes
    | settled => exact sizes.trans {}
    | refit gives => exact nomatch Library.ok_inj (keeps.symm.trans gives)
  · obtain ⟨_, selected, -⟩ := kept.selects selected
    obtain ⟨entries, there, found⟩ := selected.read
    exact ⟨between, (added.named entries there slot _ found (selected.named table minted)).trans now, sizes⟩

theorem UdpSizesStay.close {capacity : Usize} (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (memory : UdpMemoryLaws udp)
    (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64)
    {answer : core.result.Result Unit sockets.InvalidHandle}
    (ran : sockets.udp_calls.UdpSockets.close udp before handle = ok (answer, after)) : UdpSizesStay udp before after := by
  obtain ⟨_, closed⟩ := udpSockets_close_outcome storage entriesLaw memory table minted ran
  cases answer with
  | Err => exact .same fun _ => by rw [closed.2]
  | Ok =>
    obtain ⟨at_, entries, entry, held, closed⟩ := closed
    refine ⟨fun slot row read why => ?_, fun _ slot none_ => ?_⟩ <;> by_cases is : slot = at_
    · subst is
      cases Library.ok_inj (read.symm.trans closed.priorRow)
      obtain ⟨next, now, reused⟩ := closed.here row rfl
      have emptied : SameMemory (memOf udp) row (UdpQueue.closed row) := { rx := ⟨.refl _, .refl _⟩ }
      refine ⟨next, now, ?_⟩
      cases reused with
      | same => exact emptied
      | settled => exact emptied.trans {}
      | refit gives =>
        obtain keeps | ⟨_, _, _, minted, _, selected⟩ := why
        · exact nomatch Library.ok_inj (keeps.symm.trans gives)
        obtain ⟨_, again, found⟩ := selected.read
        cases Library.ok_inj (closed.entriesAfter.symm.trans again)
        rw [Slice.set_opt_val_eq, list_set_opt_some,
          List.getElem?_set_self (List.getElem?_eq_some_iff.mp closed.selected).1] at found
        cases Option.some.inj found
        exact absurd selected.tag.symm minted
    · exact ⟨row, (closed.others slot is).trans read, .refl _⟩
    · subst is
      exact closed.none_ (Library.ok_inj (closed.priorRow.symm.trans none_))
    · exact (closed.others slot is).trans none_

theorem UdpSizesStay.sendSlice {st : stackOn! lm im} {data : Slice U8}
    {to_ : sockets.udp.UdpTo} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (call : UdpSendSliceCall udp before st handle data to_ answer after) : UdpSizesStay udp before after := by
  cases call with
  | invalidHandle => exact .same fun _ => rfl
  | refused _ _ _ frame => exact .same fun _ => by rw [frame]
  | full _ _ _ _ _ mutRow _ frame => exact .same (by rw [frame]; exact (udpSplitRowsSame_of_back storage.rows mutRow).rows)
  | queued _ _ _ push rows => exact .written rows (.pushed (metas storage) (payloads storage) push)

omit storage in
theorem UdpSizesStay.sendRoom {st : stackOn! lm im} {len : Usize} {to_ : sockets.udp.UdpTo}
    {written : Slice U8} {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    (call : UdpSendRoomCall udp before st handle len to_ written answer after) : UdpSizesStay udp before after := by
  cases call with
  | invalidHandle | noRow => exact .same fun _ => rfl
  | ends _ _ _ kept | source _ _ _ _ kept | full _ _ _ _ kept => exact .same kept.rows.rows
  | room _ _ _ _ _ filled rows =>
    obtain ⟨_, _, was, now, -, is⟩ := filled.bytes
    refine .written rows { tx := ⟨by rw [filled.queue]; exact .refl _, ⟨fun read => ⟨_, now, ?_⟩⟩⟩ }
    cases Library.ok_inj (was.symm.trans read)
    simp [Slice.length, is]

omit storage in
theorem UdpSizesStay.sendWritten (read : UdpQueuesRead udp before) {st : stackOn! lm im}
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (call : UdpSendWrittenCall udp before st handle answer after) : UdpSizesStay udp before after := by
  cases call with
  | invalidHandle => exact .same fun _ => rfl
  | noRoom _ _ _ frame | noRow _ _ _ _ frame => exact .same fun _ => by rw [frame]
  | moved _ _ _ _ _ rows | refused _ _ _ _ _ rows => exact .same rows.rows
  | queued _ _ _ _ appended rows =>
    obtain ⟨_, _, _, _, view⟩ := read _ _ rows.read
    obtain ⟨_, _, _, now, octets, _, _, places, _⟩ := appended.view view
    exact .written rows { tx := .of_reads view.hmeta view.hpay now.hmeta now.hpay places octets }

end StackGlue.Poll
