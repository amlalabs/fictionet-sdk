import TcpLayer.Effect.Assemble.Places
import TcpLayer.Effect.Assemble.RunsClear

/-! # What the functions of a table of runs keep: its places

Named like the lemmas on rows, so that the walk (`Walk.lean`) finds them. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect (runsPlaces)

set_option autoImplicit false

namespace TcpRowKept

variable {E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {table next : assemble.Runs E}

theorem «fictionet_layer_tcp.assemble.Runs.add» {start stop : U64} {added : Bool}
    (h : assemble.Runs.add eR eM table start stop = ok (added, next)) :
    runsPlaces eM next.rows = runsPlaces eM table.rows := TcpEffect.runs_add_places h

theorem «fictionet_layer_tcp.assemble.Runs.prune_below» {ack : U64} (h : assemble.Runs.prune_below eR eM table ack = ok next) :
    runsPlaces eM next.rows = runsPlaces eM table.rows := TcpEffect.runs_prune_below_places h

theorem «fictionet_layer_tcp.assemble.Runs.clear» (h : assemble.Runs.clear eR eM table = ok next) :
    runsPlaces eM next.rows = runsPlaces eM table.rows := by
  rw [TcpEffect.runs_clear_eq] at h
  obtain rfl := Library.ok_inj h
  rfl

end TcpRowKept
