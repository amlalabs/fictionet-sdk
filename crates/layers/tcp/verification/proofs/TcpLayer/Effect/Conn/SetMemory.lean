import FictionetLayerTcp.Groups.memory_RowMemory
import TcpLayer.Effect.Assemble.RunsNew
import TcpLayer.Effect.Flight.New
import TcpLayer.Effect.Conn.Rests
import TcpLayer.Effect.Ring.Reset

/-! # `Conn::set_memory`, the one place proofs read it: a row that needs no memory gets other memory -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `r` on `storage`, of `size` octets: a ring whose row `rests` keeps its numbers, any other holds nothing. -/
def onStorage {B : Type} (rests : Prop) [Decidable rests] (r : ring.Ring B) (storage : B) (size : Usize) : ring.Ring B :=
  if rests then { r with storage } else { storage, size, start := 0#usize, len := 0#usize }

theorem onStorage_storage {B : Type} (rests : Prop) [Decidable rests] (r : ring.Ring B) (storage : B) (size : Usize) :
    (onStorage rests r storage size).storage = storage := by
  unfold onStorage; split <;> rfl

/-- `row` on the memory `replacement`, whose buffers are of `receive` and `send` octets, with nothing in the tables. -/
def withMemory {B E : Type} (row : conn.Conn B E) (replacement : memory.RowMemory B E) (receive send : Usize) :
    conn.Conn B E :=
  { row with
    recv_buffer := onStorage (Rests row) row.recv_buffer replacement.receive receive
    send_buffer := onStorage (Rests row) row.send_buffer replacement.send send
    early := { rows := replacement.early, len := 0#usize, dropped := 0#u64 }
    sacked := { rows := replacement.scoreboard, len := 0#usize, dropped := 0#u64 }
    flight := flightNew (some replacement.flights) }

theorem set_memory_eq {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {replacement : memory.RowMemory B E} {receive send : Slice U8}
    (readReceive : bR.as_ref replacement.receive = ok receive) (readSend : bR.as_ref replacement.send = ok send) :
    conn.Conn.set_memory bR bM eR eM row replacement =
      ok (withMemory row replacement (Slice.len receive) (Slice.len send)) := by
  have same (recv_buffer send_buffer : ring.Ring B) : Rests { row with recv_buffer, send_buffer } = Rests row := rfl
  simp only [conn.Conn.set_memory, rests_eq, runs_new_eq, flight_new_eq, bind_ok, withMemory, onStorage, same]
  by_cases rests : Rests row
  · simp only [rests, decide_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
  · simp only [rests, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair,
      ring_reset_eq bR bM (r := { row.recv_buffer with storage := replacement.receive }) readReceive,
      ring_reset_eq bR bM (r := { row.send_buffer with storage := replacement.send }) readSend]

end TcpEffect
