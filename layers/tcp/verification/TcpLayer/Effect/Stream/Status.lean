import FictionetLayerTcp.Groups.stream_Tcp_status
import TcpLayer.Effect.Conn.MatchesName

/-! STATUS reads a row with the requested generation.
`stream_status_eq` is the only proof that unfolds `stream.Tcp.status`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem stream_status_eq {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName) :
    stream.Tcp.status mem s slot = (do
      let found ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot.row
      (found.filter fun row => decide (row.orphaned = false ∧ row.generation = slot.generation)).elim (ok none) fun row =>
        tcp_status_of mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst row) := by
  unfold stream.Tcp.status
  congr 1
  funext found
  cases found with
  | none => rfl
  | some row =>
    cases owner : row.orphaned <;> by_cases current : row.generation = slot.generation <;>
      simp [conn.Conn.matches_name_eq, Option.filter, owner, current]

end TcpEffect
