import TcpLayer.Lemmas.Flight.SentTrace
import TcpWork.Calls.FlightFlightRecord
import TcpWork.Calls.FlightFlightRepaired
import TcpWork.Calls.FlightFlightRetransmitted

/-! # The groups a sent segment adds

`Conn::sent` writes the flight table by a repair or a resend, a FIN and the new text
(`sent_flight_trace`): at most six groups more. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem sent_packets {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {before after : conn.Conn B E} {built : output.Built} {now : U64}
    (run : _root_.fictionet_layer_tcp.output.Conn.sent iR iM eR eM before built now = ok after) :
    after.flight.len.val ≤ before.flight.len.val + 6 := by
  obtain ⟨stored, finished, mid, _, _, -, -, repair, fin, same, -, -, record, -⟩ :=
    (TcpLayerFlight.sent_flight_trace iR iM eR eM run).writes
  have old : stored.len.val ≤ before.flight.len.val + 5 := by
    cases repair with
    | repaired _ _ call =>
      obtain ⟨_, call⟩ := (flight.Flight.repaired.erase eR eM _ _ _ _ _ _).mp call
      exact flight.Flight.repaired_len eR eM _ _ _ _ _ call
    | retransmitted _ _ _ _ _ call =>
      obtain ⟨_, call⟩ := (flight.Flight.retransmitted.erase eR eM _ _ _ _ _).mp call
      exact flight.Flight.retransmitted_len eR eM _ _ _ _ call
    | skip _ => exact Nat.le_add_right _ _
  have kept : finished.len.val ≤ stored.len.val := by
    cases fin with
    | none _ => exact Nat.le_refl _
    | recorded _ _ call =>
      obtain ⟨_, call⟩ := (flight.Flight.record_fin.erase eR eM _ _ _ _ _).mp call
      exact (flight.Flight.record_fin_len eR eM _ _ _ _ call).le
  rw [← same] at kept
  generalize after.flight = done at record ⊢
  cases record with
  | kept _ => omega
  | recorded _ _ call =>
    obtain ⟨_, call⟩ := (flight.Flight.record.erase eR eM _ _ _ _ _ _).mp call
    have := flight.Flight.record_len eR eM _ _ _ _ _ call
    omega

end fictionet_layer_tcp.Counted
