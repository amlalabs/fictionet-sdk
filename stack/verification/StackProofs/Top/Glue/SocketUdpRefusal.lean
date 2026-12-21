import StackProofs.Top.Glue.SocketUdpNotes
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_take_error

/-! # A refused datagram's reason reaches the program

IP refuses a queued datagram, UDP hands the refusal up with the datagram's row, and the socket layer keeps
it. `take_error` then answers it once. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSet" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "UdpTakes" =>
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple

/-- The handle names the row: the native `row_of` compares the tags, and the entry is a named socket's. -/
structure UdpRowNamed (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : UdpSet) (h : sockets.UdpHandle)
    (row : Usize) (entry : sockets.UdpEntry) : Prop where
  place : UScalar.cast .Usize h.row = row
  held : ∃ entries, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref s.entries = ok entries ∧
    entries[row]? = some entry
  tag : entry.tag = h.tag
  named : entry.state = .Named

/-- `take_error` answers the entry's error and clears it. -/
theorem udp_take_error_of_named
    (law : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s : UdpSet} {h : sockets.UdpHandle} {row : Usize} {entry : sockets.UdpEntry}
    (at_ : UdpRowNamed udp s h row entry) :
    ∃ s', sockets.udp_calls.UdpSockets.take_error udp s h = ok (.Ok entry.error, s') ∧
      UdpRowNamed udp s' h row { entry with error := none } := by
  obtain ⟨rfl, ⟨entries, read, hit⟩, tag, named⟩ := at_
  obtain ⟨again, back, read', edit, view⟩ := law s.entries
  obtain rfl := Library.ok_inj (read'.symm.trans read)
  have rowRead : sockets.udp.UdpSockets.row_of udp s h = ok (.Ok (UScalar.cast .Usize h.row)) := by
    unfold sockets.udp.UdpSockets.row_of
    simp only [lift, Std.bind_ok, read, core.slice.Slice.get, hit, tag, ↓reduceIte]
  refine ⟨{ s with entries := back (again.set_opt (UScalar.cast .Usize h.row) (some { entry with error := none })) },
    ?_, rfl, ⟨_, view _ (by simp [Slice.length, Slice.set_opt_val_eq]), ?_⟩, tag, named⟩
  · unfold sockets.udp_calls.UdpSockets.take_error
    rw [rowRead, Std.bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, edit, uncurry_apply_pair,
      core.slice.Slice.get_mut, hit, core.option.Option.take]
  · exact Poll.slice_set_opt_some_getElem?_self _ _ _ (List.getElem?_eq_some_iff.mp hit).1

/-- **A refusal of a named socket's datagram is that socket's error, once.** -/
theorem udp_refusal_taken_once
    (law : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s : UdpSet} {u : fictionet_layer_udp.Udp UM U P Rows Addr} {now : U64} {h : sockets.UdpHandle} {row : Usize}
    {entry : sockets.UdpEntry} {why : fictionet_interface_datagrams.SendRefusal}
    (at_ : UdpRowNamed udp s h row entry)
    (pull : (UdpTakes udp.fictionet_layer_udpmemoryMemoryInst).pull s.udp now =
      ok (.Up (.IpResult (some row) (.Refused why)), u)) :
    ∃ pulled taken again, sockets.udp.UdpSockets.pull_once udp s now = ok (true, pulled) ∧
      sockets.udp_calls.UdpSockets.take_error udp pulled h = ok (.Ok (some (udpRefusalError why)), taken) ∧
      sockets.udp_calls.UdpSockets.take_error udp taken h = ok (.Ok none, again) := by
  obtain ⟨pulled, once, noted⟩ := pull_once_of_pull law s pull
  obtain ⟨entries, back, read, note, view⟩ := socket_note_error_eq udp law { s with udp := u } row (udpRefusalError why)
  obtain ⟨rfl, ⟨entries', read', hit⟩, tag, named⟩ := at_
  obtain rfl := Library.ok_inj (read'.symm.trans read)
  have written : pulled = _ := Library.ok_inj ((by simpa [UdpSetAfter, udpNoted, udpReportNotes, pulledReports] using noted :
    sockets.udp.UdpSockets.note_error udp { s with udp := u } (UScalar.cast .Usize h.row) (udpRefusalError why) =
      ok pulled).symm.trans note)
  have at_' : UdpRowNamed udp pulled h (UScalar.cast .Usize h.row) { entry with error := some (udpRefusalError why) } := by
    rw [written]
    refine ⟨rfl, ⟨_, view, ?_⟩, tag, named⟩
    have wrote := Poll.slice_set_opt_some_getElem?_self entries' (UScalar.cast .Usize h.row)
      { entry with error := some (udpRefusalError why) } (List.getElem?_eq_some_iff.mp hit).1
    simpa only [hit, Option.map_some, named] using wrote
  obtain ⟨taken, first, cleared⟩ := udp_take_error_of_named law at_'
  obtain ⟨again, second, _⟩ := udp_take_error_of_named law cleared
  exact ⟨pulled, taken, again, once, first, second⟩

#print axioms udp_refusal_taken_once

end StackGlue
