import FictionetStack
import Library
import TcpLayer.Top.Limits

/-! # `TcpPlaces::of`: the places of a row on the buffers asked for -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

theorem tcpPlaces_of (asked : sockets.layout.TcpBuffers) : ∃ scoreboard flights,
    sockets.layout.TcpPlaces.of asked = ok ⟨asked.receive_bytes, asked.send_bytes, asked.early_runs, scoreboard, flights⟩ ∧
      scoreboard.val = asked.send_bytes.val / 1072 + 1 ∧ flights.val = 2 * (asked.send_bytes.val / 17 + 2) := by
  obtain ⟨scoreboard, scoreboardRun, scoreboardIs⟩ := TcpLayerTop.runs_for_val asked.send_bytes
  obtain ⟨flights, flightsRun, flightsIs⟩ := TcpTop.flight_runs_for_val asked.send_bytes
  refine ⟨scoreboard, flights, ?_, scoreboardIs, flightsIs⟩
  simp only [sockets.layout.TcpPlaces.of, scoreboardRun, flightsRun, bind_ok]

end StackEffect
