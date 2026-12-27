import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Tcp.TimeWaitHandoff
import TcpLayer.Effect.RowKept.Output.Tick
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask

/-! # The row runs `Fixed`'s proofs read, keeping the row

A row ticked for a segment (`TickRun`), and a row finished after a TIME-WAIT
hand-off (`FinishHandoff`), keep the row (`RowKept`). Named as the
`TcpRowKept` lemmas of the relations, so `kept_facts` reads them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «TcpLayerTickRowForTake.TickRun» {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {now : U64} {row1 : conn.Conn B E}
    (run : TcpLayerTickRowForTake.TickRun bR bM eR eM row now row1) :
    RowKept row1 row := by
  unfold TcpLayerTickRowForTake.TickRun at run
  dsimp only at run
  split at run
  · exact («fictionet_layer_tcp.output.Conn.tick» run).trans (.same rfl rfl rfl)
  · exact run ▸ .same rfl rfl rfl

theorem «TcpLayerTakeGeneral.FinishHandoff» {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {prevMax : Option U64} {row1 row2 : conn.Conn Bf Rn}
    (finish : TcpLayerTakeGeneral.FinishHandoff mem prevMax row1 row2) :
    RowKept row2 row1 := by
  cases finish with
  | none => exact .same rfl rfl rfl
  | other => exact .same rfl rfl rfl
  | synRecv _ _ _ refresh =>
    exact («fictionet_layer_tcp.conn.Conn.refresh_cold_mask» refresh).trans (.same rfl rfl rfl)

end TcpRowKept
