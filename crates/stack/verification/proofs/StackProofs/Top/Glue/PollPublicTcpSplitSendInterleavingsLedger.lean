import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicClockContextObservationsSequence
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsCommit
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsPolls
import StackProofs.Effect.Sockets.Close
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEnd

/-! # Every history has a ledger, and what it says at `send_written` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)
open TcpLayerTopDataRing (ringBytes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {deviceMtu : U32}
local notation "State" => EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- A room cannot both stand and be over. -/
theorem TcpRoomOver.not_stands {laws : TcpStorageLaws TcpMem} {loan : TcpRoomLoan} {table : TcpSocks}
    (over : TcpRoomOver tcp loan table) : ¬ TcpRoomStands tcp laws loan table := by
  intro stands
  obtain ⟨entry, selected, _, length, count⟩ := stands.entry
  have same : ∀ {slot' entry'}, TcpEntryAt tcp table loan.handle slot' entry' → entry' = entry := by
    intro slot' entry' other
    obtain rfl : slot' = loan.slot := UScalar.eq_of_val_eq (other.row.trans selected.row.symm)
    obtain ⟨_, one, at_⟩ := selected.read
    obtain ⟨_, two, at_'⟩ := other.read
    obtain rfl := Library.ok_inj (one.symm.trans two)
    exact Option.some.inj (at_'.symm.trans at_)
  cases over with
  | refused row => cases Library.ok_inj (row.symm.trans selected.selected)
  | noRoom other none =>
    obtain rfl := same other
    obtain ⟨_, _, _, _, _, run⟩ := stands.row
    have positive := run.nonempty
    rw [← length, none] at positive
    exact absurd positive (by decide)
  | pollEnded _ _ next => exact u64_next_ne _ (next.symm.trans stands.epoch)

/-- `close` knows the handle of a socket that is in the set. -/
theorem tcpSockets_close_known {table after : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    (found : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot))
    (ran : sockets.tcp_calls.TcpSockets.close tcp table handle = ok (.Err .InvalidHandle, after)) : False := by
  cases StackEffect.close_to_run ran with
  | stale row => rw [found] at row; cases Library.ok_inj row

theorem tcpSockets_abort_refused {table after : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {e}
    (found : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot))
    (ran : sockets.tcp_calls.TcpSockets.abort tcp table handle = ok (.Err e, after)) : False := by
  unfold sockets.tcp_calls.TcpSockets.abort at ran
  rw [found, Std.bind_ok] at ran
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨⟨_, reset⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  cases reset with
  | true =>
    simp only [↓reduceIte, sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at ran
    cases (Library.ok_pair_inj ran).1
  | false => cases (Library.ok_pair_inj ran).1

/-- `abort` refuses only a handle the lookup refuses, and then leaves the table. -/
theorem tcpSockets_abort_err_spec {table after : TcpSocks} {handle : sockets.TcpHandle} {e}
    (ran : sockets.tcp_calls.TcpSockets.abort tcp table handle = ok (.Err e, after)) :
    sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Err ()) ∧ after = table := by
  have run := ran
  unfold sockets.tcp_calls.TcpSockets.abort at run
  obtain ⟨r, found, run⟩ := Library.bind_ok_inv run
  cases r with
  | Ok slot => exact (tcpSockets_abort_refused found ran).elim
  | Err u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact ⟨found, ((Library.ok_pair_inj run).2).symm⟩

end StackGlue.Poll
