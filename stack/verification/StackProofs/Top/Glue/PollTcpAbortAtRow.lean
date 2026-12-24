import StackProofs.Top.Glue.PollTcpTableRanClose

/-! # The name an ABORT at a place is asked on

`tcpPlaceName` names the connection of the row, unless the row is CLOSED or released: then no row has the name, and
the ABORT is refused. `abort` and `remove_tcp` begin with this ABORT, on the host the table has. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {ts : sockets.tcp.TcpSockets TM TE B G C O}
  {h : sockets.TcpHandle} {calls : List (TcpSettleCall × TcpSettleAnswer)} {at_ : Usize}

local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

theorem tcpAbortAtCall_name (law : RowsLawful TcpRows) {host : Tcp TM B G C O} {now : U64}
    {call : TcpSettleCall × TcpSettleAnswer} (asked : tcpAbortAtCall tcp host now at_ = ok call)
    {row : conn.Conn B G} (read : layer.Rows.row TcpRows host.rows at_ = ok (some row)) :
    ∃ who data answer, call = (.inl (.Abort who, data), answer) ∧
      (who = ⟨at_, row.generation⟩ ∨ row.incarnation.state = .Closed ∨ row.orphaned = true) := by
  unfold tcpAbortAtCall at asked
  obtain ⟨⟨_, _⟩, place, asked⟩ := Library.bind_ok_inv asked
  obtain ⟨_, _, asked⟩ := Library.bind_ok_inv asked
  obtain rfl := Library.ok_inj asked
  obtain ⟨_, _, seen, lent⟩ := law.1 host.rows at_
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (lent.symm.trans place)
  obtain rfl := Library.ok_inj (seen.symm.trans read)
  refine ⟨_, _, _, rfl, ?_⟩
  dsimp only [tcpPlaceName]
  split
  · cases state : row.incarnation.state <;> simp_all [tcpStateClosed]
  · exact .inl rfl

theorem tcpAbortCalls_first (named : tcpAbortCalls tcp ts h = ok calls)
    (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_)) :
    ∃ call, calls = [call] ∧ tcpAbortAtCall tcp ts.host ts.now at_ = ok call := by
  simp only [tcpAbortCalls, row, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at named
  obtain ⟨dropped, drop, named⟩ := Library.bind_ok_inv named
  obtain ⟨call, asked, named⟩ := Library.bind_ok_inv named
  have clock : dropped.now = ts.now := ((StackEffect.ClockKept.drop_room_leaves (.refl _)).of_run drop).1
  rw [tcp_drop_room_host drop, clock] at asked
  exact ⟨call, (Library.ok_inj named).symm, asked⟩

theorem tcpRemoveTcpCalls_first (named : tcpRemoveTcpCalls tcp ts h = ok calls)
    (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_)) :
    ∃ call rest, calls = call :: rest ∧ tcpAbortAtCall tcp ts.host ts.now at_ = ok call := by
  simp only [tcpRemoveTcpCalls, tcpRemoveCalls, row, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at named
  obtain ⟨call, asked, named⟩ := Library.bind_ok_inv named
  obtain ⟨_, _, named⟩ := Library.bind_ok_inv named
  obtain ⟨_, _, named⟩ := Library.bind_ok_inv named
  obtain ⟨rest, _, named⟩ := Library.bind_ok_inv named
  exact ⟨call, rest, (Library.ok_inj named).symm, asked⟩

end StackGlue.Poll
