import FictionetStack.Groups.sockets_tcp_data_TcpSockets_read_into
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_listens
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_empty
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_none
import Library
import TcpLayer.Top.Calls.RowReads

/-! # A receive with no octet ready

A listening row has no connection, so the table refuses its reads itself. Any other row answers as TCP does. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {table : sockets.tcp.TcpSockets TM TE B G C O} {at_ : Usize}

/-- The table asks TCP whether a row is there and listens. -/
theorem tcp_listens_eq {found : Option (conn.Conn B G)}
    (place : layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      table.host.rows at_ = ok found) :
    ∃ listens, sockets.tcp_data.TcpSockets.listens tcp table at_ = ok listens ∧
      (listens = true ↔ ∃ row, found = some row ∧ row.incarnation.state = .Listen) := by
  obtain ⟨state, read, listens⟩ := TcpTop.row_state_listen (mem := tcp.fictionet_layer_tcpmemoryMemoryInst) place
  unfold sockets.tcp_data.TcpSockets.listens
  rw [read, Std.bind_ok, ← listens]
  rcases state with _ | state
  · simp
  · cases state <;> simp

theorem tcp_listens_true {row : conn.Conn B G}
    (place : layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      table.host.rows at_ = ok (some row)) (heard : row.incarnation.state = .Listen) :
    sockets.tcp_data.TcpSockets.listens tcp table at_ = ok true := by
  obtain ⟨listens, asked, named⟩ := tcp_listens_eq place
  rw [asked, named.mpr ⟨row, rfl, heard⟩]

theorem tcp_listens_false {row : conn.Conn B G}
    (place : layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      table.host.rows at_ = ok (some row)) (other : row.incarnation.state ≠ .Listen) :
    sockets.tcp_data.TcpSockets.listens tcp table at_ = ok false := by
  obtain ⟨listens, asked, named⟩ := tcp_listens_eq place
  refine asked.trans (congrArg ok (Bool.eq_false_iff.mpr fun yes => ?_))
  obtain ⟨_, same, heard⟩ := named.mp yes
  cases same
  exact other heard

/-- `recv_empty`: the table's own refusal in LISTEN, else TCP's, if it has one. -/
theorem tcp_recv_empty_eq {listens : Bool} {refusal : Option fictionet_interface_streams.tcp.TcpError}
    {nm : fictionet_interface_streams.tcp.TcpName}
    (asked : sockets.tcp_data.TcpSockets.listens tcp table nm.row = ok listens)
    (read : stream.Tcp.read_refusal tcp.fictionet_layer_tcpmemoryMemoryInst table.host nm = ok refusal) :
    sockets.tcp_data.TcpSockets.recv_empty tcp table nm =
      (if listens then ok (.Err .InvalidState)
      else match (generalizing := false) refusal with
        | none => ok (.Ok ())
        | some error => do
          let said ← sockets.tcp_data.recv_error error
          ok (.Err said) : Result (core.result.Result Unit sockets.tcp.RecvError)) := by
  unfold sockets.tcp_data.TcpSockets.recv_empty
  rw [asked, Std.bind_ok, read, Std.bind_ok]
  cases refusal <;> rfl

theorem tcp_recv_none_eq {listens : Bool} (out : Slice U8)
    (asked : sockets.tcp_data.TcpSockets.listens tcp table at_ = ok listens) :
    sockets.tcp_data.TcpSockets.recv_none tcp table at_ out =
      if listens then ok (.Err .InvalidState, table, out)
      else sockets.tcp_data.TcpSockets.read_into tcp table at_ out := by
  unfold sockets.tcp_data.TcpSockets.recv_none
  rw [asked, Std.bind_ok]

/-- With no octet ready the table is left as it was, or TCP reads the row. -/
theorem tcp_recv_none_cases {after : sockets.tcp.TcpSockets TM TE B G C O} {out written : Slice U8} {answer}
    (run : sockets.tcp_data.TcpSockets.recv_none tcp table at_ out = ok (answer, after, written)) :
    (sockets.tcp_data.TcpSockets.listens tcp table at_ = ok true ∧ answer = .Err .InvalidState ∧ after = table ∧
        written = out) ∨
      (sockets.tcp_data.TcpSockets.listens tcp table at_ = ok false ∧
        sockets.tcp_data.TcpSockets.read_into tcp table at_ out = ok (answer, after, written)) := by
  obtain ⟨listens, asked, _⟩ := Library.bind_ok_inv run
  rw [tcp_recv_none_eq out asked] at run
  cases listens with
  | true =>
    obtain ⟨rfl, rest⟩ := Library.ok_pair_inj run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    exact .inl ⟨asked, rfl, rfl, rfl⟩
  | false => exact .inr ⟨asked, run⟩

end StackGlue.Poll
