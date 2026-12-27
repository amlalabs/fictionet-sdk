import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.User.AcceptSyn
import TcpLayer.Effect.Alive.StartIdle
import TcpLayer.Effect.Arrive.Agree
import TcpLayer.Effect.Arrive.OfferSynWindow
import TcpLayer.Effect.Flight.Clear
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.PathRetry.Keeps

/-! # The table of a newly seated row

`Conn::start_sending` seats the ISS with nothing outstanding (SND.UNA =
SND.MAX) and clears the flight table (`Flight::clear`); `Conn::accept_syn`
starts sending the same way and changes neither afterwards. Such a row meets
`RowPathRetry` against any log (`RowPathRetry.of_cleared`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `start_sending` clears the table and leaves nothing outstanding. -/
theorem start_sending_flight {self r : conn.Conn B E}
    (h : user.Conn.start_sending iR iM eR eM self = ok r) :
    r.flight = TcpEffect.flightCleared self.flight ∧ r.send.una = r.send.max := by
  cases TcpEffect.start_sending_to_run iR iM eR eM h with
  | started seatIss _ _ clearFlight _ _ _ _ _ _ settleIdle startIdle refreshColdMask =>
    obtain ⟨start, urg, hseat, -, -⟩ :=
      TcpLayerTopHandshakeConnSpecs.seat_iss_spec iR iM eR eM self 0#u32
    rw [hseat] at seatIss
    cases Library.ok_inj seatIss
    rw [TcpEffect.flight_clear_eq] at clearFlight
    cases Library.ok_inj clearFlight
    rw [TcpLayerTopHandshakeConnOps.settle_idle_spec] at settleIdle
    cases Library.ok_inj settleIdle
    rw [TcpEffect.start_idle_eq] at startIdle
    cases Library.ok_inj startIdle
    obtain ⟨mask, refresh, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM _
    rw [refresh] at refreshColdMask
    cases Library.ok_inj refreshColdMask
    exact ⟨rfl, rfl⟩

/-- `accept_syn` clears the table and leaves nothing outstanding. -/
theorem accept_syn_flight {self r : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (h : user.Conn.accept_syn iR iM eR eM self mss ws sack seg ends now = ok r) :
    r.flight = TcpEffect.flightCleared self.flight ∧ r.send.una = r.send.max := by
  cases (TcpEffect.accept_syn_effect iR iM eR eM self mss ws sack seg ends now r).mp h with
  | accepted _ _ _ _ startSending _ _ _ _ agree _ _ refreshColdMask offerSynWindow =>
    obtain ⟨cleared, unsent⟩ := start_sending_flight iR iM eR eM startSending
    cases (TcpEffect.agree_effect iR iM eR eM _ _ _ _ _ _ _).mp agree with
    | agreed _ _ _ _ refreshAgreed =>
      obtain ⟨mask, refresh, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM _
      rw [refresh] at refreshAgreed
      cases Library.ok_inj refreshAgreed
      obtain ⟨mask', refresh', -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM _
      rw [refresh'] at refreshColdMask
      cases Library.ok_inj refreshColdMask
      cases TcpEffect.offer_syn_window_to_run iR iM eR eM offerSynWindow with
      | offer _ _ _ =>
        exact ⟨cleared, unsent⟩

end TcpLayerPathRetry
