import FictionetLayerTcp.Groups.Tcp_may_open_from
import Library
import StorageLaws

/-! # `Tcp::may_open_from`, the one place proofs read it

Whether a connection may open at the row that a segment is for: it listens or is in TIME-WAIT. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}

/-- It always answers. -/
theorem Tcp.may_open_from_total
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (found : Option Usize) :
    ∃ opens, fictionet_layer_tcp.Tcp.may_open_from mem s found = ok opens := by
  cases found with
  | none => exact ⟨false, rfl⟩
  | some at_ =>
    obtain ⟨row, _, read, -⟩ := rows.1 s.rows at_
    simp only [fictionet_layer_tcp.Tcp.may_open_from, read, bind_ok]
    cases row with
    | none => exact ⟨false, rfl⟩
    | some row => dsimp only; split <;> exact ⟨_, rfl⟩

/-- A connection may open at a row that listens or is in TIME-WAIT. -/
theorem Tcp.may_open_from_of_row {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {i : Usize}
    {row : fictionet_layer_tcp.conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (state : row.incarnation.state = .Listen ∨ row.incarnation.state = .TimeWait) :
    fictionet_layer_tcp.Tcp.may_open_from mem s (some i) = ok true := by
  simp only [fictionet_layer_tcp.Tcp.may_open_from, read, bind_ok]
  rcases state with is | is <;> rw [is]

end TcpEffect
