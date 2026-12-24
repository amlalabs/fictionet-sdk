import StackProofs.Top.Glue.PollNetTraceUdpSaw
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFacade

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- A close finishes no datagram: the ones still queued leave later. -/
theorem udpCloseCalls_finish {U P : Type} (slot : Usize) (row : Option (fictionet_layer_udp.Socket U P)) :
    UdpFinishNothing (udpCloseCalls slot row) := by
  cases row with
  | none => exact fun _ here => nomatch here
  | some _ =>
    intro item here
    rcases List.mem_pair.mp here with rfl | rfl <;> rfl

/-- The closed entry loses its reservation, and no other row or entry changes. -/
theorem UdpCloseOutcome.rooms_made {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {h : sockets.UdpHandle} {slot : Usize}
    {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry} {row : Option (fictionet_layer_udp.Socket U P)}
    (closed : UdpCloseOutcome udp before after h slot entries entry row) (rooms : UdpRoomsMade udp before) :
    UdpRoomsMade udp after := by
  refine rooms.carried fun new i found read here stands => ?_
  obtain rfl := Library.ok_inj (closed.entriesAfter.symm.trans read)
  have value : (entries.set_opt slot (some (udpEntryAfterClose entry row))).val =
      entries.val.set slot.val (udpEntryAfterClose entry row) := by
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some]
  rw [value] at here
  have selected : entries.val[slot.val]? = some entry := by rw [← slice_getElem?_eq_val]; exact closed.selected
  by_cases same_ : slot.val = i.val
  · rw [← same_, List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1] at here
    obtain rfl := Option.some.inj here
    exact absurd (by simp only [udpEntryAfterClose, udpClosingEntry, sockets.udp.Pending.NONE]) stands
  · rw [List.getElem?_set_ne same_] at here
    refine ⟨entries, found, closed.priorEntries, here, rfl, fun old at_ => ⟨old, ?_, rfl⟩⟩
    have apart : i ≠ slot := fun eq => same_ (by rw [eq])
    rw [closed.rows i, ite_eq_right apart]; exact at_

/-- A native close of a UDP row, for any call that made it: the step is the record of the close. -/
theorem PublicCall.StepsSaw.udpClosed {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} (minted : handle.tag ≠ 0#u64) {answer : core.result.Result Unit
      sockets.InvalidHandle} {next : p.UdpTable}
    (ran : sockets.udp_calls.UdpSockets.close p.udp before.sockets.udp handle = ok (answer, next))
    {call : PublicCall p before (before.withUdp next)} (device : call.DeviceCalls [])
    (named : ∀ record, UdpCloseRecord p.udp before.sockets.udp handle answer record → call.UdpCallsOf model record)
    (ip : call.IpSteps [] := by exact rfl) : call.StepsSaw model := by
  have rows := p.storage.udpLayer.rows
  obtain ⟨table, outcome⟩ :=
    udpSockets_close_outcome rows p.storage.udpEntries reached.udp.carrier.table minted ran
  cases answer with
  | Err _ =>
    obtain ⟨_, rfl⟩ := outcome
    exact .udpStays device reached (named _ rfl) ip
  | Ok _ =>
    obtain ⟨slot, _, _, row, closed⟩ := outcome
    exact .udpRan (passes := udpCloseCalls_finish slot row) (ip := ip) device reached
      (named _ ⟨slot, row, closed.lookup, closed.priorRow, rfl⟩) (udpCloseCalls_host slot row) table
      (closed.rooms_made reached.udp.rooms)
      (by rw [closed.fields]; exact ⟨rfl, rfl⟩) fun _ _ st => closed.source_state rows st

/-- `closeUdp` moves a reached state to a reached state. -/
theorem PublicCall.closeUdp_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result Unit
      sockets.InvalidHandle} {next : p.UdpTable}
      (ran : sockets.udp_calls.UdpSockets.close p.udp before.sockets.udp handle = ok (answer, next)) :
    (PublicCall.closeUdp (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withUdp next)).StepsSaw model :=
  .udpClosed reached minted ran rfl fun _ named => named

#print axioms PublicCall.StepsSaw.udpClosed
#print axioms PublicCall.closeUdp_steps

end StackGlue.Poll
