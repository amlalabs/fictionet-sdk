import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.RowKept.Output.Tick

/-! # A row ticked for a segment keeps the row

Named as the `TcpRowKept` lemma of its relation (`TickRun`), so `kept_facts` reads it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «TcpLayerTickRowForTake.TickRun» {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {now : U64} {row1 : conn.Conn B E}
    {seat : Seat} (run : TcpLayerTickRowForTake.TickRun bR bM eR eM row now row1) :
    RowKept eM seat row1 row := by
  unfold TcpLayerTickRowForTake.TickRun at run
  dsimp only at run
  split at run
  · exact («fictionet_layer_tcp.output.Conn.tick» run).trans (.same rfl rfl rfl)
  · exact run ▸ .same rfl rfl rfl

end TcpRowKept
