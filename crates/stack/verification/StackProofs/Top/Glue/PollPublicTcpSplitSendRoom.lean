import StackProofs.Top.Glue.PollPublicTcpSplitSendState
import StackProofs.Top.Glue.PollPublicTcpReportReads

/-! # The native results of `send_room`

Each literal call, with the octets its caller left in the room, is one that
`TcpSendRoomCall` describes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The entry that a row lookup read. -/
theorem TcpEntryAt.of_row_of {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    (ran : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot)) :
    ∃ entry, TcpEntryAt tcp table handle slot entry := by
  obtain ⟨entries, entry, read, rfl, at_, tag⟩ := tcpSockets_row_of_ok_iff.mp ran
  exact ⟨entry, ran, u32_cast_usize_val _, ⟨entries, read, at_⟩, tag⟩

/-- The connection that `send_name` read in a selected entry, or its refusal. -/
theorem tcpSockets_send_name_at {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} (selected : TcpEntryAt tcp table handle slot entry) {answer}
    (ran : sockets.tcp_calls.TcpSockets.send_name tcp table slot = ok answer) :
    answer = .Err .InvalidState ∨
      ∃ connection, answer = .Ok connection ∧ TcpSendNamed tcp table slot entry connection := by
  obtain ⟨entries, read, at_⟩ := selected.read
  have run := ran
  unfold sockets.tcp_calls.TcpSockets.send_name sockets.tcp.TcpSockets.name_at at run
  simp only [read, Std.bind_ok, core.slice.Slice.get, at_] at run
  cases opened : entry.opened with
  | none =>
    simp only [opened, Std.bind_ok] at run
    exact .inl (Library.ok_inj run).symm
  | some generation =>
    simp only [opened, Std.bind_ok] at run
    obtain ⟨status, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain rfl := Library.ok_inj run
      exact .inr ⟨_, rfl, ran, rfl, opened⟩
    · exact .inl (Library.ok_inj run).symm

/-- A literal `send_room`, and what its caller left in the room. -/
theorem TcpSendRoomCall.of_run (law : SliceLawful EntriesRef EntriesMut) {table : TcpSocks}
    {handle : sockets.TcpHandle} {answer} {back} {written : Slice U8}
    (ran : sockets.tcp_data.TcpSockets.send_room tcp table handle = ok (answer, back)) :
    TcpSendRoomCall tcp table handle written answer (back (tcpRoomReturned answer written)) := by
  unfold sockets.tcp_data.TcpSockets.send_room at ran
  obtain ⟨found, lookup, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .invalidHandle lookup
  | Ok slot =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of lookup
    obtain ⟨lookedUp, named, ran⟩ := Library.bind_ok_inv ran
    rcases tcpSockets_send_name_at selected named with rfl | ⟨connection, rfl, names⟩
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact .noConnection selected named
    · obtain ⟨may, state, ran⟩ := Library.bind_ok_inv ran
      cases may with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
        exact .notSending selected names state
      | true =>
        simp only [↓reduceIte] at ran
        obtain ⟨⟨runs, hostBack⟩, lent, ran⟩ := Library.bind_ok_inv ran
        simp only [uncurry_apply_pair] at ran
        cases runs with
        | none =>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
          exact .full selected names state lent (fun _ _ none => by cases none)
        | some pair =>
          obtain ⟨first, second⟩ := pair
          obtain ⟨isEmpty, sized, ran⟩ := Library.bind_ok_inv ran
          have emptyEq : isEmpty = decide (first.length = 0) := by
            unfold core.slice.Slice.is_empty at sized
            have := Library.ok_inj sized
            rw [← this]
          cases isEmpty with
          | true =>
            simp only [↓reduceIte] at ran
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
            refine .full selected names state lent (fun _ _ same => ?_)
            cases same
            exact of_decide_eq_true emptyEq.symm
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at ran
            obtain ⟨entries, entriesBack, write, at_, written'⟩ :=
              tcpEntry_write law selected (tcpEntryRoom entry (Slice.len first) table.epoch)
            simp only [write, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut, at_] at ran
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
            refine .room selected names state lent ?_ rfl written'
            have := of_decide_eq_false emptyEq.symm
            omega

/-- A refused call changes no entry and no mark: an earlier room stands as it was. -/
theorem TcpSendRoomCall.refused_keeps {before after : TcpSocks} {handle : sockets.TcpHandle}
    {written : Slice U8} {e : sockets.tcp.SendError}
    (call : TcpSendRoomCall tcp before handle written (.Err e) after) :
    after = { before with host := after.host } := by
  cases call <;> rfl

end StackGlue.Poll
