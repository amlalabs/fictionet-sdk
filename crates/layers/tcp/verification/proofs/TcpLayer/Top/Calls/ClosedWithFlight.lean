import TcpLayer.Effect.Assemble.RunsNew
import TcpLayer.Effect.Congestion.New
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.IncarnationEmpty
import TcpLayer.Effect.Conn.ResetClosedInPlace
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Flight.Clear
import TcpLayer.Effect.Ring.Reset
import TcpLayer.Effect.Flight.New
import TcpLayer.Effect.Flight.PacketRunEmpty
import TcpLayer.Effect.Ring.New

/-! # `Conn::closed_with_flight`: a CLOSED row on the buffers given

The one place its body, and that of `with_flight_arena`, is opened. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- A row whose rings and run tables lie on the buffers given. -/
structure RowOn {B E : Type} (rx tx : B) (early sacked : E) (row : conn.Conn B E) : Prop where
  receive : row.recv_buffer.storage = rx
  send : row.send_buffer.storage = tx
  early : row.early.rows = early
  sacked : row.sacked.rows = sacked

/-- The row that `Conn::closed_with_flight` makes: on the buffers given, with the table given for the
boundaries of its sent packets. -/
private theorem closed_with_flight_made {B E : Type} {bR : core.convert.AsRef B (Slice U8)}
    (bM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) {rx tx : B} (early sacked flights : E) {receive send : Slice U8}
    (readReceive : bR.as_ref rx = ok receive) (readSend : bR.as_ref tx = ok send) :
    ∃ row, conn.Conn.closed_with_flight bR bM eR eM rx tx early sacked flights = ok row ∧
      RowOn rx tx early sacked row ∧ row.flight.arena = some flights ∧ row.orphaned = false ∧
      conn.Conn.reset_closed_in_place bR bM eR eM row = ok row := by
  have initial : congestion.initial_window conn.DEFAULT_MSS_V4 = ok 2144#u64 := by
    rw [conn.DEFAULT_MSS_V4_eq]
    unfold congestion.initial_window
    rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
    rfl
  have cwnd := Congestion.new_of_iw initial
  let rto : U128 := UScalar.cast .U128 fictionet_core.rtt.TcpConfig.DEFAULT.initial_rto
  have rtt : fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT =
      ok { estimate := none, rto := rto, backoffs := 0#u8, short_syn_timeout := false } := by
    unfold fictionet_core.rtt.Tcp.new
    simp [lift, rto]
  unfold conn.Conn.closed_with_flight conn.Conn.with_flight_arena
  simp only [ring_new_eq _ _ readReceive, ring_new_eq _ _ readSend, runs_new_eq, flight_new_eq, conn.Incarnation.EMPTY_eq,
    cwnd, rtt, bind_ok]
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
  simp only [conn.Conn.reset_closed_in_place_eq, ring.Ring.reset, readReceive, readSend, ring_clear_eq, runs_clear_eq,
    flight_clear_eq, conn.Incarnation.EMPTY_eq, cwnd, rtt, bind_ok, flightNew, flight.PacketRun.EMPTY_eq]

/-- `Conn::closed_with_flight` makes a row, on the buffers given, when these can be read. -/
theorem closed_with_flight_on {B E : Type} {bR : core.convert.AsRef B (Slice U8)}
    (bM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) {rx tx : B} (early sacked flights : E) {receive send : Slice U8}
    (readReceive : bR.as_ref rx = ok receive) (readSend : bR.as_ref tx = ok send) :
    ∃ row, conn.Conn.closed_with_flight bR bM eR eM rx tx early sacked flights = ok row ∧
      RowOn rx tx early sacked row :=
  let ⟨row, made, on, _⟩ := closed_with_flight_made bM eR eM early sacked flights readReceive readSend
  ⟨row, made, on⟩

/-- It read the two buffers. -/
private theorem closed_with_flight_read {B E : Type} {bR : core.convert.AsRef B (Slice U8)}
    {bM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {rx tx : B} {early sacked flights : E} {row : conn.Conn B E}
    (made : conn.Conn.closed_with_flight bR bM eR eM rx tx early sacked flights = ok row) :
    ∃ receive send, bR.as_ref rx = ok receive ∧ bR.as_ref tx = ok send := by
  unfold conn.Conn.closed_with_flight conn.Conn.with_flight_arena ring.Ring.new at made
  obtain ⟨_, sends, made⟩ := Library.bind_ok_inv made
  obtain ⟨_, receives, -⟩ := Library.bind_ok_inv made
  obtain ⟨send, readSend, -⟩ := Library.bind_ok_inv sends
  obtain ⟨receive, readReceive, -⟩ := Library.bind_ok_inv receives
  exact ⟨receive, send, readReceive, readSend⟩

/-- The table of its sent packets' boundaries is the one given. -/
theorem closed_with_flight_flights {B E : Type} {bR : core.convert.AsRef B (Slice U8)}
    {bM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {rx tx : B} {early sacked flights : E} {row : conn.Conn B E}
    (made : conn.Conn.closed_with_flight bR bM eR eM rx tx early sacked flights = ok row) :
    row.flight.arena = some flights := by
  obtain ⟨_, _, readReceive, readSend⟩ := closed_with_flight_read made
  obtain ⟨_, ran, -, given, -⟩ := closed_with_flight_made bM eR eM early sacked flights readReceive readSend
  cases Library.ok_inj (ran.symm.trans made)
  exact given

/-- The row belongs to a program, and a clearing leaves it as it is. -/
theorem closed_with_flight_clear {B E : Type} {bR : core.convert.AsRef B (Slice U8)}
    {bM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {rx tx : B} {early sacked flights : E} {row : conn.Conn B E}
    (made : conn.Conn.closed_with_flight bR bM eR eM rx tx early sacked flights = ok row) :
    row.orphaned = false ∧ conn.Conn.reset_closed_in_place bR bM eR eM row = ok row := by
  obtain ⟨_, _, readReceive, readSend⟩ := closed_with_flight_read made
  obtain ⟨_, ran, -, -, owned, clear⟩ := closed_with_flight_made bM eR eM early sacked flights readReceive readSend
  cases Library.ok_inj (ran.symm.trans made)
  exact ⟨owned, clear⟩

end TcpEffect
