import FictionetLayerTcp.Groups.memory_RowMemory
import TcpLayer.Effect.Assemble.RunsNew
import TcpLayer.Effect.Flight.New
import TcpLayer.Effect.Ring.New

/-! # `Conn::set_memory`, the one place proofs read it: a cleared row gets other memory -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `row` on the memory `replacement`, with nothing in it. -/
def withMemory {B E : Type} (row : conn.Conn B E) (replacement : memory.RowMemory B E) : conn.Conn B E :=
  { row with
    recv_buffer := { storage := replacement.receive, start := 0#usize, len := 0#usize }
    send_buffer := { storage := replacement.send, start := 0#usize, len := 0#usize }
    early := { rows := replacement.early, len := 0#usize, dropped := 0#u64 }
    sacked := { rows := replacement.scoreboard, len := 0#usize, dropped := 0#u64 }
    flight := flightNew (some replacement.flights) }

theorem set_memory_eq {B E : Type} (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (replacement : memory.RowMemory B E) :
    conn.Conn.set_memory bR bM eR eM row replacement = ok (withMemory row replacement) := by
  simp only [conn.Conn.set_memory, ring_new_eq, runs_new_eq, flight_new_eq, bind_ok, withMemory]

end TcpEffect
