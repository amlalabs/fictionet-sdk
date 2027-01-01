import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeEffect
import StackProofs.Top.Glue.PollPublicUdpSplitSendSource

/-! # One UDP reservation through a history of public calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {UM UE U P Rows Addr : Type}
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)

variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- Every send queue reads as a ring of datagrams. -/
def UdpSendQueuesRead (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (table : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop :=
  ∀ i row, (rowsOf udp).row table.udp.rows i = ok (some row) → ∃ es met pay,
    UdpQueue.View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay

/-- The accepted `send_room` itself, on a table whose queues read back: its room stands
when it returns, whatever room or none it had before, and is where the queue puts such a datagram now. In it are the
socket's options for this remote, and behind them the octets that the caller wrote. -/
theorem UdpSendRoomCall.given {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {st : stackOn! lm im}
    {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo} {written first : Slice U8}
    (call : UdpSendRoomCall udp before st handle len to_ written (.Ok first) after) (length : written.length = first.length)
    (queues : UdpSendQueuesRead udp before) :
    ∃ slot entry row place unit, UdpSplitEntryAt udp before handle slot entry ∧
      unit.val = udpFront entry.ip_options entry.ip_options.count ++ written.val ∧
      UdpRoomLive udp after handle slot row ⟨to_, place, udpWhole entry len, entry.ip_options.count⟩ unit ∧
      udpTxPlace (memOf udp) row.tx (udpWhole entry len) = ok (some place) := by
  cases call with
  | @room _ slot entry row tx _ _ place _ old unit selected found placed readOld shown octets front filled rows entries =>
    obtain ⟨es, met, pay, view⟩ := queues slot row rows.read
    have size : unit.length = (udpWhole entry len).val := by
      rw [Slice.length, octets, List.length_append, front, udpWhole_val found, ← shown.2, ← length]; exact Nat.add_comm _ _
    obtain ⟨pay', view', _⟩ := filled.keeps size view placed
    have now : udpTxPlace (memOf udp) tx (udpWhole entry len) = ok (some place) := (filled.place _).trans placed
    obtain ⟨fits, inside⟩ := filled.inside view'.hpay
    rw [size] at fits inside
    exact ⟨slot, entry, { row with tx := tx }, place, unit, selected, octets,
      ⟨⟨⟨_, entries.selects selected rfl, rfl⟩, udpEnds_counted found, size, rows.wrote, ⟨pay', view'.hpay, fits, inside⟩⟩,
      (udpSplitEnds_source (udpSendEnds_taken found)).1, .of_place view' now⟩, now⟩

#print axioms UdpSendRoomCall.given

end StackGlue.Poll
