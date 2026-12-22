import StorageLaws
import FictionetLayerTcp.Groups.stream_Tcp_row_state
import TcpLayer.Effect.Tcp.TcpStateOf

/-! # What the reads by place read

`Tcp::row_state` of a place, from what the place holds. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {slot : Usize}

/-- The answer is LISTEN exactly when a row is there and listens. -/
theorem row_state_listen {found : Option (conn.Conn Bf Rn)}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok found) :
    ∃ state, stream.Tcp.row_state mem s slot = ok state ∧
      (state = some .Listen ↔ ∃ row, found = some row ∧ row.incarnation.state = .Listen) := by
  unfold stream.Tcp.row_state
  rw [read, Std.bind_ok]
  cases found with
  | none => exact ⟨_, rfl, by simp⟩
  | some row =>
    dsimp only
    rw [TcpEffect.tcp_state_of_eq]
    cases at_ : row.incarnation.state <;> simp [at_]

/-- A CLOSED row has no state to tell. -/
theorem row_state_closed {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok (some row))
    (closed : row.incarnation.state = .Closed) : stream.Tcp.row_state mem s slot = ok none := by
  unfold stream.Tcp.row_state
  rw [read, Std.bind_ok]
  dsimp only
  rw [closed, TcpEffect.tcp_state_of_eq]

end TcpTop
