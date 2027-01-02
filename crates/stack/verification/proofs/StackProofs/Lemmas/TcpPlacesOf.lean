import FictionetStack
import Library
import TcpLayer.Top.Limits

/-! # `TcpPlaces::of` and `TcpPlaces::at_open`: the places of a row on the buffers asked for -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

theorem tcpPlaces_of (asked : sockets.layout.TcpBuffers) : ∃ scoreboard flights,
    sockets.layout.TcpPlaces.of asked =
        ok ⟨asked.receive_bytes, asked.send_bytes, asked.early_runs.getD 256#usize, scoreboard, flights⟩ ∧
      scoreboard.val = asked.send_bytes.val / 1072 + 1 ∧ flights.val = 2 * (asked.send_bytes.val / 17 + 2) := by
  obtain ⟨scoreboard, scoreboardRun, scoreboardIs⟩ := TcpLayerTop.runs_for_val asked.send_bytes
  obtain ⟨flights, flightsRun, flightsIs⟩ := TcpTop.flight_runs_for_val asked.send_bytes
  refine ⟨scoreboard, flights, ?_, scoreboardIs, flightsIs⟩
  cases runs : asked.early_runs <;> simp only [sockets.layout.TcpPlaces.of, runs, fictionet_layer_tcp.memory.EARLY_RUNS, scoreboardRun, flightsRun, bind_ok,
    Option.getD]

/-- What a row takes at an open. Its first table of sent packets is no longer than the one of `tcpPlaces_of`. -/
theorem tcpPlaces_at_open (asked : sockets.layout.TcpBuffers) : ∃ scoreboard flights,
    sockets.layout.TcpPlaces.at_open asked =
        ok ⟨asked.receive_bytes, asked.send_bytes, asked.early_runs.getD 256#usize, scoreboard, flights⟩ ∧
      scoreboard.val = asked.send_bytes.val / 1072 + 1 ∧
      flights.val = min (2 * (asked.send_bytes.val / 501 + 7)) (2 * (asked.send_bytes.val / 17 + 2)) := by
  obtain ⟨scoreboard, _, ofRun, scoreboardIs, -⟩ := tcpPlaces_of asked
  obtain ⟨flights, flightsRun, flightsIs⟩ := TcpTop.first_flight_runs_for_val asked.send_bytes
  refine ⟨scoreboard, flights, ?_, scoreboardIs, flightsIs⟩
  simp only [sockets.layout.TcpPlaces.at_open, ofRun, flightsRun, bind_ok]

end StackEffect
