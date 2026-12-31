import StackProofs.Top.Accept.MemoryOnRecord
import StackProofs.Top.Glue.PollTcpMemoryCame

/-! # What new memory of a place on record is for

It is on record only where a row takes its memory at an open. It has the size asked for, for the new socket of the call, or it
has no place, for a row that a socket left, in this call or before (`MemoryFrom`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec (memoryPlaces)
open StackGlue.Poll
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State}

inductive MemoryFrom (call : PublicCall p before after) (slot : Nat) (memory : RowPlaces) : Prop
  | fresh {h : sockets.TcpHandle} {buffers : sockets.layout.TcpBuffers} {places : sockets.layout.TcpPlaces}
      (made : (shownBy call).newTcp = some h) (row : h.row.val = slot) (wanted : tcpBuffersAsked (shownBy call) = some buffers)
      (asked : sockets.layout.TcpPlaces.at_open buffers = ok places) (is : memory = memoryPlaces places)
  | gone {h : sockets.TcpHandle} (left : (shownBy call).goneTcp = some h) (row : h.row.val = slot) (none_ : ¬ memory.HasMemory)
  | left {es : Slice sockets.TcpEntry} {e : sockets.TcpEntry} (up : call.handsUp = true)
      (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es)
      (here : es.val[slot]? = some e) (leaving : e.state = .Leaving) (none_ : ¬ memory.HasMemory)

theorem _root_.StackGlue.Poll.PublicCall.Saw.memory_from {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} (saw : call.Saw m next seen) (reached : PublicReached p before m)
    (follows : m.Follows seen next) (there : PublicReached p after next)
    (sized : StackEffect.TcpTableSized p.tcp before.sockets.tcp) (seated : TcpSeated p.tcp after.sockets.tcp)
    {e : TcpLayerTopJoin.TcpSettleEv} (member : e ∈ PublicObservation.tcpSteps seen) {slot : Nat} {memory : RowPlaces}
    (fitted : e.fitted slot = some memory) : p.tcp.AT_OPEN = ok true ∧ MemoryFrom call slot memory := by
  obtain ⟨at_, rfl, -, ⟨calls, has, came⟩ | ⟨up, came⟩⟩ := saw.fitted reached follows there seated member fitted
  · refine (has.came sized came).imp_right ?_
    rintro (⟨h, gone, rfl, none_⟩ | ⟨h, _, _, made, rfl, wanted, asked, is⟩)
    · exact .gone gone (u32_cast_usize_val _).symm none_
    · exact .fresh made (u32_cast_usize_val _).symm wanted asked is
  · obtain ⟨es, _, read, -⟩ := p.storage.tcpEntries before.sockets.tcp.entries
    obtain ⟨-, -, -, brings, -⟩ := (saw.handed_up up).1.tcpReports es read
    obtain ⟨gives, none_, e, here, leaving⟩ := brings at_ memory came
    exact ⟨gives, .left up read here leaving none_⟩

/-- The memory of a new socket is on record, where a row takes it at an open. -/
theorem _root_.StackGlue.Poll.PublicCall.Saw.memory_brought {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} (saw : call.Saw m next seen)
    (sized : StackEffect.TcpTableSized p.tcp before.sockets.tcp) (gives : p.tcp.AT_OPEN = ok true) {h : sockets.TcpHandle}
    (made : (shownBy call).newTcp = some h) :
    ∃ e ∈ PublicObservation.tcpSteps seen, ∃ memory, e.fitted h.row.val = some memory := by
  cases saw with
  | tcp _ calls named steps _ _ onRecord =>
    obtain ⟨memory, came⟩ := named.brings sized gives made
    obtain ⟨e, member, fitted⟩ := onRecord.fits _ _ came
    exact ⟨e, by rwa [tcpRanSeen_tcpSteps], memory, u32_cast_usize_val h.row ▸ fitted⟩
  | receiveLimit | taken => cases made
  | nothing _ free => cases call <;> first | cases made | cases free
  | poll _ polls => cases call <;> first | cases made | cases polls
  | udp _ _ _ named | setting _ _ _ _ named | made _ _ _ _ named =>
    cases call <;> first | cases made | exact (named : False).elim

end StackAccept
