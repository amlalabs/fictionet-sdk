import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Tcp.TimeWaitHandoff
import TcpLayer.Effect.SendStore.Output.Tick
import TcpLayer.Effect.SendStore.Conn.RefreshColdMask

/-! # The row runs `Fixed`'s proofs read, keeping the send buffer's storage

A row ticked for a segment (`TickRun`), and a row finished after a TIME-WAIT
hand-off (`FinishHandoff`), keep their send buffer's storage. Named as the
`TcpSendStore` lemmas of the relations, so `store_facts` reads them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «TcpLayerTickRowForTake.TickRun» {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {now : U64} {row1 : conn.Conn B E}
    (run : TcpLayerTickRowForTake.TickRun bR bM eR eM row now row1) :
    row1.send_buffer.storage = row.send_buffer.storage := by
  unfold TcpLayerTickRowForTake.TickRun at run
  dsimp only at run
  split at run
  · have := «fictionet_layer_tcp.output.Conn.tick» run
    exact this
  · rw [run]

theorem «TcpLayerTakeGeneral.FinishHandoff» {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {prevMax : Option U64} {row1 row2 : conn.Conn Bf Rn}
    (finish : TcpLayerTakeGeneral.FinishHandoff mem prevMax row1 row2) :
    row2.send_buffer.storage = row1.send_buffer.storage := by
  cases finish with
  | none => rfl
  | other => rfl
  | synRecv _ _ _ refresh =>
    have := «fictionet_layer_tcp.conn.Conn.refresh_cold_mask» refresh
    exact this

end TcpSendStore
