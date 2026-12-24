import StackProofs.Top.Glue.PollNetTraceTcpSendMtu
import StackProofs.Top.Glue.PollTcpTableRan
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

/-- `send_written` makes the host calls `tcpSendWrittenCalls` names. -/
theorem public_tcp_send_written_calls {laws : TcpLayerTopInv.TcpStorageLaws TcpMem} {mtu : U32} {opens : Usize → Prop}
    {timed : Bool} (entries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (buffers : BufferAsRefInjective tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    {ts ts' : TcpSocks}
    (rings : ∀ at_ row, layer.Rows.row RowsOps ts.host.rows at_ = ok (some row) → RingWf (bufLaw laws) row.send_buffer)
    {h : sockets.TcpHandle} {count : Usize} {answer : core.result.Result Unit sockets.tcp.SendError}
    (run : sockets.tcp_data.TcpSockets.send_written tcp ts h count = ok (answer, ts')) :
    ∃ calls, tcpSendWrittenCalls tcp laws ts h count = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
  have clock := ((StackEffect.Kept.send_written_leaves (StackEffect.Kept.TableKept.refl _)).of_run run).clock
  cases TcpSendWrittenCall.of_run entries run with
  | invalidHandle refused => exact ⟨[], by simp only [tcpSendWrittenCalls, refused, Std.bind_ok], .refl _⟩
  | zero selected none_ cleared =>
    exact ⟨[], by simp only [tcpSendWrittenCalls, selected.selected, Std.bind_ok, none_, ↓reduceIte],
      .of_host (by rw [cleared.frame]) clock⟩
  | invalidCount selected positive past cleared =>
    exact ⟨[], by simp only [tcpSendWrittenCalls, selected.selected, Std.bind_ok, positive, ↓reduceIte,
      tcpSockets_room_at_at selected, past], .of_host (by rw [cleared.frame]) clock⟩
  | noConnection selected positive current fits unnamed cleared =>
    have held : ¬ (_ ∨ _) := not_or.mpr ⟨not_not.mpr current, Nat.not_lt.mpr fits⟩
    exact ⟨[], by simp only [tcpSendWrittenCalls, selected.selected, Std.bind_ok, positive, ↓reduceIte,
      tcpSockets_room_at_at selected, held, unnamed], .of_host (by rw [cleared.frame]) clock⟩
  | @called _ _ _ connection said selected positive current fits named called _ _ =>
    have held : ¬ (_ ∨ _) := not_or.mpr ⟨not_not.mpr current, Nat.not_lt.mpr fits⟩
    obtain ⟨conn, read, _⟩ := named.owner laws
    obtain ⟨mtu_, called'⟩ := tcp_host_call_send_ignores_device_mtu called mtu
    obtain ⟨rows, _, _, replay, agree, _⟩ := tcp_send_written_replay laws buffers (host := tcpAtMtu ts.host mtu)
      (.refl _ _) (fun conn at_ => rings _ conn at_) (named.row ▸ read) called'
    refine ⟨[(.inl (.SendWritten connection count false, tcpWrittenOctets (bufLaw laws) conn.send_buffer count),
        .inl (said, []))],
      by simp only [tcpSendWrittenCalls, selected.selected, Std.bind_ok, positive, ↓reduceIte,
        tcpSockets_room_at_at selected, held, named.ran, read, called],
      .call (next := { tcpAtMtu ts'.host mtu with rows }) trivial nofun ?_ (.rows agree (.nil _)), .inl mtu_, clock⟩
    dsimp only [TcpLayerTopJoin.tcpHostApiWithSettleOn]
    rw [replay]
    simp only [Std.bind_ok, uncurry_apply_pair]

#print axioms public_tcp_send_written_calls

end StackGlue.Poll
