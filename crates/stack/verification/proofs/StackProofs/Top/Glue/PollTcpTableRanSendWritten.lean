import StackProofs.Top.Glue.PollTcpTableRan
import TcpLayer.Top.Calls.MemoryMut
import StackProofs.Top.Glue.PollPublicTcpSplitSendWritten
import StackProofs.Top.Glue.PollPublicTcpSplitSendReplay
import StackProofs.Top.Glue.PollPublicTcpSplitSendRows

/-! # `send_written` as the host's SEND -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open TcpLayerTopInv (RingWf bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "RowsOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

variable (tcp) in
/-- The host calls of `send_written`, read off its own path: none for a handle the table does not hold, a
count of zero, a count past the room lent at this poll count, or a row with no name to send on; else one SEND
of the row's name, of the octets that lie in the free room, with the answer the host gave. -/
noncomputable def tcpSendWrittenCalls (laws : TcpLayerTopInv.TcpStorageLaws TcpMem) (ts : TcpSocks)
    (h : sockets.TcpHandle) (count : Usize) :
    Result (List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)) := do
  let found ← sockets.tcp.TcpSockets.row_of tcp ts h
  match found with
  | .Err _ => ok []
  | .Ok at_ =>
    if count = 0#usize then ok []
    else
      let room ← sockets.tcp_data.TcpSockets.room_at tcp ts at_
      if room.2 ≠ ts.epoch ∨ room.1.val < count.val then ok []
      else
        let named ← sockets.tcp_calls.TcpSockets.send_name tcp ts at_
        match named with
        | .Err _ => ok []
        | .Ok connection =>
          let place ← layer.Rows.row RowsOps ts.host.rows at_
          match place with
          | none => ok []
          | some row =>
            let said ← Tcp.host_call TcpMem ts.host ts.now (.SendWritten connection count false)
            ok [(.inl (.SendWritten connection count false, tcpWrittenOctets (bufLaw laws) row.send_buffer count),
              .inl (said.1, []))]

/-- What a `send_written` did on the host: nothing, or one SEND on the connection of its socket. -/
inductive TcpSendWrittenCase (laws : TcpLayerTopInv.TcpStorageLaws TcpMem) (ts : TcpSocks) (h : sockets.TcpHandle)
    (count : Usize) (host' : Tcp TM B G C O) : core.result.Result Unit sockets.tcp.SendError →
      List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer) → Prop
  | unknown (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) (same : host' = ts.host) :
      TcpSendWrittenCase laws ts h count host' (.Err .InvalidHandle) []
  | zero {slot : Usize} {entry : sockets.TcpEntry} (selected : TcpEntryAt tcp ts h slot entry)
      (none_ : count = 0#usize) (same : host' = ts.host) : TcpSendWrittenCase laws ts h count host' (.Ok ()) []
  | short {slot : Usize} {entry : sockets.TcpEntry} (selected : TcpEntryAt tcp ts h slot entry)
      (positive : count ≠ 0#usize) (past : entry.room_epoch ≠ ts.epoch ∨ entry.room.val < count.val)
      (same : host' = ts.host) : TcpSendWrittenCase laws ts h count host' (.Err .InvalidCount) []
  | noConnection {slot : Usize} {entry : sockets.TcpEntry} (selected : TcpEntryAt tcp ts h slot entry)
      (positive : count ≠ 0#usize) (current : entry.room_epoch = ts.epoch) (fits : count.val ≤ entry.room.val)
      (same : host' = ts.host) : TcpSendWrittenCase laws ts h count host' (.Err .InvalidState) []
  | called {slot : Usize} {entry : sockets.TcpEntry} {connection : fictionet_interface_streams.tcp.TcpName}
      {said : fictionet_interface_streams.tcp.TcpHostAnswer} {row : conn.Conn B G}
      (selected : TcpEntryAt tcp ts h slot entry) (positive : count ≠ 0#usize)
      (current : entry.room_epoch = ts.epoch) (fits : count.val ≤ entry.room.val)
      (named : TcpSendNamed tcp ts slot entry connection)
      (read : layer.Rows.row RowsOps ts.host.rows slot = ok (some row))
      (ran : Tcp.host_call TcpMem ts.host ts.now (.SendWritten connection count false) = ok (said, host')) :
      TcpSendWrittenCase laws ts h count host' (tcpWrittenAnswer said)
        [(.inl (.SendWritten connection count false, tcpWrittenOctets (bufLaw laws) row.send_buffer count),
          .inl (said, []))]

theorem tcp_send_written_cases {laws : TcpLayerTopInv.TcpStorageLaws TcpMem}
    (entries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {h : sockets.TcpHandle} {count : Usize} {answer : core.result.Result Unit sockets.tcp.SendError}
    (run : sockets.tcp_data.TcpSockets.send_written tcp ts h count = ok (answer, ts')) :
    ∃ calls, tcpSendWrittenCalls tcp laws ts h count = ok calls ∧
      TcpSendWrittenCase laws ts h count ts'.host answer calls := by
  cases TcpSendWrittenCall.of_run entries run with
  | invalidHandle refused => exact ⟨[], by simp only [tcpSendWrittenCalls, refused, Std.bind_ok], .unknown refused rfl⟩
  | zero selected none_ cleared =>
    exact ⟨[], by simp only [tcpSendWrittenCalls, selected.selected, Std.bind_ok, none_, ↓reduceIte],
      .zero selected none_ (by rw [cleared.frame])⟩
  | invalidCount selected positive past cleared =>
    exact ⟨[], by simp only [tcpSendWrittenCalls, selected.selected, Std.bind_ok, positive, ↓reduceIte,
      tcpSockets_room_at_at selected, past], .short selected positive past (by rw [cleared.frame])⟩
  | noConnection selected positive current fits unnamed cleared =>
    have held : ¬ (_ ∨ _) := not_or.mpr ⟨not_not.mpr current, Nat.not_lt.mpr fits⟩
    exact ⟨[], by simp only [tcpSendWrittenCalls, selected.selected, Std.bind_ok, positive, ↓reduceIte,
      tcpSockets_room_at_at selected, held, unnamed],
      .noConnection selected positive current fits (by rw [cleared.frame])⟩
  | called selected positive current fits named called _ _ =>
    have held : ¬ (_ ∨ _) := not_or.mpr ⟨not_not.mpr current, Nat.not_lt.mpr fits⟩
    obtain ⟨_, read, _⟩ := named.owner laws
    exact ⟨_, by simp only [tcpSendWrittenCalls, selected.selected, Std.bind_ok, positive, ↓reduceIte,
      tcpSockets_room_at_at selected, held, named.ran, read, called],
      .called selected positive current fits named read called⟩

/-- `send_written` makes the host calls `tcpSendWrittenCalls` names. -/
theorem public_tcp_send_written_calls {laws : TcpLayerTopInv.TcpStorageLaws TcpMem} {mtu : U32} {opens : Usize → Prop}
 (entries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (buffers : TcpTop.BufferAsRefInjective tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    {ts ts' : TcpSocks}
    (rings : ∀ at_ row, layer.Rows.row RowsOps ts.host.rows at_ = ok (some row) → row.orphaned = false →
      RingWf (bufLaw laws) row.send_buffer)
    {h : sockets.TcpHandle} {count : Usize} {answer : core.result.Result Unit sockets.tcp.SendError}
    (run : sockets.tcp_data.TcpSockets.send_written tcp ts h count = ok (answer, ts')) :
    ∃ calls, tcpSendWrittenCalls tcp laws ts h count = ok calls ∧
      TcpTableRanCalls tcp mtu opens ts calls ts' := by
  have clock := ((StackEffect.Kept.send_written_leaves (StackEffect.Kept.TableKept.refl _)).of_run run).clock
  obtain ⟨calls, made, case_⟩ := tcp_send_written_cases (laws := laws) entries run
  refine ⟨calls, made, ?_⟩
  cases case_ with
  | unknown _ same | zero _ _ same | short _ _ _ same | noConnection _ _ _ _ same => exact .of_host same clock
  | @called _ _ connection _ _ _ _ _ _ named read called =>
    have called' := any_mtu_ran (TcpTop.host_call_any_mtu ts.now (.SendWritten connection count false) nofun) called mtu
    obtain ⟨rows, _, _, replay, agree, _⟩ := tcp_send_written_replay laws buffers (host := tcpAtMtu ts.host mtu)
      (.refl _ _) (rings _) (named.row ▸ read) called'
    refine ⟨.call (memoryOf := fun _ => none) (next := { tcpAtMtu ts'.host mtu with rows }) trivial nofun ?_
        (.lent (TcpTop.memory_mut_eq _ _) agree (.nil _)),
      .inl (tcp_host_call_keeps_mtu called), clock⟩
    dsimp only [TcpLayerTopJoin.tcpHostApiWithSettleOn]
    rw [replay]
    simp only [Std.bind_ok, uncurry_apply_pair]

#print axioms tcp_send_written_cases
#print axioms public_tcp_send_written_calls

end StackGlue.Poll
