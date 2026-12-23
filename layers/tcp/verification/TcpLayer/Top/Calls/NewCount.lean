import StorageLaws
import TcpLayer.Effect.Memory.ResetRows
import TcpLayer.Effect.Tcp.New

/-! # Row count of a host from `Tcp::new`

When `Tcp::new` gives a host, the row arena answered its count and holds at least
`config.connections` places (`new_rows_count`), with no `Counts` premise. Under lawful row
storage, the host's own row table keeps that same count (`new_rows_count_kept`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

/-- When `Tcp::new` gives a host, the row arena answered its count and holds at least
`config.connections` places. -/
theorem new_rows_count {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config}
    {arenas : memory.Arenas M Bf Rn Rw Ow} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow}
    (made : Tcp.new mem config arenas key = ok (some s)) :
    ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok n ∧
      config.connections.val ≤ n.val := by
  obtain ⟨-, -, ⟨n, counted, enough⟩, -⟩ := (TcpEffect.Tcp.new_some _ _ _ _ _).mp made
  exact ⟨n, counted, enough⟩

private theorem reset_rows_loop_count {B E R : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}
    (law : Machines.Storage.RowsLawful rowsI) {count start : Usize} {rows out : R}
    (fold : TcpEffect.ResetRowsLoopRun bR bM eR eM rowsI count start rows out) :
    rowsI.count out = rowsI.count rows := by
  induction fold with
  | done => rfl
  | step _ st _ _ ih =>
    cases st with
    | empty read => exact ih.trans (congrArg rowsI.count (law.2.2.2 _ _ _ read))
    | present read _ => exact ih.trans (law.2.1 _ _ _ _ read _).1

/-- Under lawful row storage, the host `Tcp::new` gives keeps the row arena's count, which is at
least `config.connections`. -/
theorem new_rows_count_kept {mem : memory.Memory M Bf Rn Rw Ow}
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow}
    (made : Tcp.new mem config arenas key = ok (some s)) :
    ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok n ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n ∧
      config.connections.val ≤ n.val := by
  obtain ⟨-, -, ⟨n, counted, enough⟩, -, -, ⟨_, reset, rfl⟩⟩ :=
    (TcpEffect.Tcp.new_some _ _ _ _ _).mp made
  cases TcpEffect.reset_rows_effect.mp reset with
  | reset _ fold =>
    exact ⟨n, counted, (reset_rows_loop_count rows fold).trans counted, enough⟩

end TcpTop
