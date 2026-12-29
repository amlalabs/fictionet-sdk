import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeEffect
import StackProofs.Top.Glue.PollPublicUdpSplitSendSource

/-! # One UDP reservation through a history of public calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr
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
  | table | read | permit | endPermit | poll | pollEgress | pollIngress | beside =>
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
          (udpSplitEnds_source (udpSendEnds_taken found)).1, .of_place view' now⟩, now⟩

end StackGlue.Poll
