import StackProofs.Top.Glue.PollTcpTableRanCloseEntries
import TcpLayer.Top.Answers.CloseAt

/-! # What `close` asks of the host at the row of its handle

One CLOSE at the place of the row. At a CLOSED row `close` is refused, and so is the CLOSE. At a row that is not CLOSED
and not released the CLOSE is on the connection of the row (RFC 9293 3.10.4). The room the socket had is taken back
(`public_tcp_close_entries`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {ts ts' : sockets.tcp.TcpSockets TM TE B G C O} {h : sockets.TcpHandle}
  {answer : core.result.Result Unit sockets.tcp.CloseError} {calls : List (TcpSettleCall × TcpSettleAnswer)}
  {at_ : Usize} {row : conn.Conn B G}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- `close` finds no row and changes nothing, or it finds one. -/
theorem tcp_close_row (run : sockets.tcp_calls.TcpSockets.close tcp ts h = ok (answer, ts')) :
    (answer = .Err .InvalidHandle ∧ ts' = ts ∧ sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) ∨
      ∃ at_, sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_) := by
  cases StackEffect.close_to_run run with
  | stale row => exact .inl ⟨rfl, rfl, row⟩
  | gone row | taken row => exact .inr ⟨_, row⟩

/-- At `h`'s row `room := 0`; every other row, the clock and the count of polls are as they were. -/
theorem public_tcp_close_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.close tcp ts h = ok (answer, ts'))
    (slot : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[at_]? = some e → es'[at_]? = some { e with room := 0#usize }) ∧
      (∀ j, j ≠ at_ → es'[j]? = es[j]?) := by
  cases StackEffect.close_to_run run with
  | stale row => cases Library.ok_inj (slot.symm.trans row)
  | gone row drop | taken row drop =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (slot.symm.trans row))
    exact (tcp_drop_room_entries entriesLaw drop read).2.2

private theorem close_at_row (run : sockets.tcp_calls.TcpSockets.close tcp ts h = ok (answer, ts'))
    (slot : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_)) :
    ∃ res, stream.Tcp.close_at TcpMem ts.host ts.now at_ = ok (res, ts'.host) ∧
      (answer = .Err .InvalidState ∧ StackEffect.NoConnection res ∨
        answer = .Ok () ∧ ¬ StackEffect.NoConnection res) := by
  cases StackEffect.close_to_run run with
  | stale row => cases Library.ok_inj (slot.symm.trans row)
  | gone row drop close left =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (slot.symm.trans row))
    rw [tcp_drop_room_host drop, ((StackEffect.Kept.drop_room_leaves (.refl _)).of_run drop).clock] at close
    exact ⟨_, close, .inl ⟨rfl, left⟩⟩
  | taken row drop close left =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (slot.symm.trans row))
    rw [tcp_drop_room_host drop, ((StackEffect.Kept.drop_room_leaves (.refl _)).of_run drop).clock] at close
    exact ⟨_, close, .inr ⟨rfl, left⟩⟩

private theorem close_call {res host} (named : tcpCloseCalls tcp ts h = ok calls)
    (slot : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
    (read : layer.Rows.row TcpRows ts.host.rows at_ = ok (some row))
    (close : stream.Tcp.close_at TcpMem ts.host ts.now at_ = ok (res, host)) :
    calls = [(.inl (.Close (tcpPlaceName at_ (some row)), tcpNoOctets), .inl (TcpEffect.closeSaid res, []))] := by
  simp only [tcpCloseCalls, slot, Std.bind_ok] at named
  obtain ⟨_, drop, named⟩ := Library.bind_ok_inv named
  rw [tcp_drop_room_host drop, ((StackEffect.Kept.drop_room_leaves (.refl _)).of_run drop).clock] at named
  simp only [tcpCloseAtCall, read, close, Std.bind_ok] at named
  exact (Library.ok_inj named).symm

/-- `close` at a CLOSED row. -/
theorem public_tcp_close_closed (law : RowsLawful TcpRows)
    (run : sockets.tcp_calls.TcpSockets.close tcp ts h = ok (answer, ts')) (named : tcpCloseCalls tcp ts h = ok calls)
    (slot : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
    (read : layer.Rows.row TcpRows ts.host.rows at_ = ok (some row)) (closed : row.incarnation.state = .Closed) :
    answer = .Err .InvalidState ∧
      ∃ who, calls = [(.inl (.Close who, tcpNoOctets), .inl (.Refused .ConnectionDoesNotExist, []))] := by
  obtain ⟨_, close, outcome⟩ := close_at_row run slot
  obtain rfl := TcpLayerAnswers.close_at_closed_answer law read closed close
  exact ⟨(outcome.resolve_right fun is => is.2 trivial).1, _, close_call named slot read close⟩

/-- `close` at a row that is not CLOSED and that the program holds. -/
theorem public_tcp_close_open (law : RowsLawful TcpRows)
    (run : sockets.tcp_calls.TcpSockets.close tcp ts h = ok (answer, ts')) (named : tcpCloseCalls tcp ts h = ok calls)
    (slot : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
    (read : layer.Rows.row TcpRows ts.host.rows at_ = ok (some row)) (open_ : row.incarnation.state ≠ .Closed)
    (owned : row.orphaned = false) :
    ∃ said, calls = [(.inl (.Close ⟨at_, row.generation⟩, tcpNoOctets), .inl (said, []))] ∧
      Tcp.host_call TcpMem ts.host ts.now (.Close ⟨at_, row.generation⟩) = ok (said, ts'.host) ∧
      (answer = .Ok () ∨ said = .Refused .ConnectionDoesNotExist) := by
  obtain ⟨res, close, outcome⟩ := close_at_row run slot
  refine ⟨_, tcpPlaceName_open open_ owned ▸ close_call named slot read close,
    TcpLayerAnswers.close_at_open law read open_ close, outcome.symm.imp And.left fun ⟨_, none_⟩ => ?_⟩
  unfold StackEffect.NoConnection at none_
  split at none_ <;> first | rfl | exact none_.elim


end StackGlue.Poll
