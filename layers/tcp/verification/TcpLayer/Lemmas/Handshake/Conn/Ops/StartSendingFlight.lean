import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.User.OpenActive
import TcpLayer.Effect.User.ResetSettings
import TcpLayer.Effect.Flight.Clear

/-! # The flight table of a row that starts sending

`start_sending` clears the flight table (`self.flight.clear()`, `user.rs`), and
nothing after it in `accept_syn` (a SYN in LISTEN) or `open_active` (an active
OPEN) touches the table again: the row each leaves holds
`Flight::clear` of the table it started from.

* `agree_keeps_flight`: `agree` keeps the table.
* `start_sending_flight`, `accept_syn_flight`, `open_active_flight`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeConnOps

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `agree` keeps the flight table. -/
theorem agree_keeps_flight {row row' : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {stamps : Option (U32 × U32)} {sack : fictionet_proto_tcp.segment.Permitted} {shift : U8}
    (run : arrive.Conn.agree bR bM eR eM row mss ws stamps sack shift = ok row') :
    row'.flight = row.flight := by
  cases (TcpEffect.agree_effect bR bM eR eM row mss ws stamps sack shift row').mp run with
  | agreed _ _ _ _ href =>
    obtain ⟨_, mask, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
    rw [mask] at href
    cases TcpLayerArrive.ok_inj href
    rfl

/-- `start_sending` clears the flight table. -/
theorem start_sending_flight {row row' : conn.Conn Bf Rn}
    (run : user.Conn.start_sending bR bM eR eM row = ok row') :
    row'.flight = TcpEffect.flightCleared row.flight := by
  cases TcpEffect.start_sending_to_run bR bM eR eM run with
  | started seatIss _ _ clearFlight _ _ _ _ _ _ settleIdle startIdle refreshColdMask =>
    obtain ⟨_, _, seated, -, -⟩ := TcpLayerTopHandshakeConnSpecs.seat_iss_spec bR bM eR eM row 0#u32
    rw [seated] at seatIss
    cases TcpLayerArrive.ok_inj seatIss
    rw [TcpEffect.flight_clear_eq] at clearFlight
    cases TcpLayerArrive.ok_inj clearFlight
    rw [settle_idle_spec] at settleIdle
    cases TcpLayerArrive.ok_inj settleIdle
    obtain ⟨_, _, _, _, idled, -⟩ := TcpLayerTopHandshakeConnSpecs.start_idle_spec bR bM eR eM _
    rw [idled] at startIdle
    cases TcpLayerArrive.ok_inj startIdle
    obtain ⟨_, mask, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
    rw [mask] at refreshColdMask
    cases TcpLayerArrive.ok_inj refreshColdMask
    rfl

/-- A SYN taken in LISTEN (`accept_syn`) leaves the row's flight table cleared. -/
theorem accept_syn_flight {row row' : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (run : user.Conn.accept_syn bR bM eR eM row mss ws sack seg ends now = ok row') :
    row'.flight = TcpEffect.flightCleared row.flight := by
  simp only [TcpEffect.accept_syn_eq, TcpEffect.synRow, TcpEffect.synReceivedRow] at run
  simp only [lift, bind_ok] at run
  iterate 4 (obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run)
  obtain ⟨_, starting, run⟩ := TcpLayerArrive.bind_ok_inv run
  have started := start_sending_flight starting
  iterate 4 (obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run)
  obtain ⟨_, negotiated, run⟩ := TcpLayerArrive.bind_ok_inv run
  have agreed := agree_keeps_flight negotiated
  iterate 4 (obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run)
  obtain ⟨_, mask, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
  rw [mask, bind_ok] at run
  obtain ⟨_, window, run⟩ := TcpLayerArrive.bind_ok_inv run
  cases (TcpEffect.offer_syn_window_effect bR bM eR eM _ _).mp window with
  | offer _ _ _ =>
    cases TcpLayerArrive.ok_inj run
    exact agreed.trans started

/-- An active OPEN that is taken leaves the row's flight table cleared. -/
theorem open_active_flight {row row' : conn.Conn Bf Rn} {ends : conn.Ends} {now generation : U64}
    (run : user.Conn.open_active bR bM eR eM row ends now generation = ok (.Ok (), row')) :
    row'.flight = TcpEffect.flightCleared row.flight := by
  cases (TcpEffect.open_active_effect bR bM eR eM row ends now generation _).mp run with
  | opened _ resetSettings _ _ _ _ startSending _ _ refreshColdMask =>
    rw [TcpEffect.reset_settings_eq] at resetSettings
    cases TcpLayerArrive.ok_inj resetSettings
    have started := start_sending_flight startSending
    obtain ⟨_, mask, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
    rw [mask] at refreshColdMask
    cases TcpLayerArrive.ok_inj refreshColdMask
    exact started

end TcpLayerTopHandshakeConnOps
