import TcpLayer.Lemmas.Handshake.Conn.Ops.StartSendingFlight
import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Effect.User.AcceptSyn

/-! # A row that starts sending has counted no segment

`start_sending` puts `SendCold::EMPTY` in the row, so no segment of the initial window (RFC 5681 section
3.1) is counted, and nothing after it in `accept_syn_with_mtu` or `open_active` raises the count. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeConnOps

variable {B E : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `start_sending` leaves no segment counted. -/
theorem start_sending_none_counted {row row' : conn.Conn B E}
    (run : user.Conn.start_sending bR bM eR eM row = ok row') :
    row'.send_cold.iw_sent = 0#u64 := by
  match TcpEffect.start_sending_to_run bR bM eR eM run with
  | .started (settled := settled) (idled := started) (settleIdle := settle) (startIdle := start)
      (refreshColdMask := masking) .. =>
    obtain ⟨_, mask, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM started
    cases Library.ok_inj (masking.symm.trans mask)
    obtain ⟨_, _, _, _, idle, -⟩ := TcpLayerTopHandshakeConnSpecs.start_idle_spec bR bM eR eM settled
    cases Library.ok_inj (start.symm.trans idle)
    rw [settle_idle_spec] at settle
    cases Library.ok_inj settle
    show conn.SendCold.EMPTY.iw_sent = 0#u64
    rw [conn.SendCold.EMPTY_eq]

/-- `agree` keeps the count. -/
theorem agree_keeps_count {row row' : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {stamps : Option (U32 × U32)} {sack : fictionet_proto_tcp.segment.Permitted} {shift : U8}
    (run : arrive.Conn.agree bR bM eR eM row mss ws stamps sack shift = ok row') :
    row'.send_cold.iw_sent = row.send_cold.iw_sent := by
  cases (TcpEffect.agree_effect bR bM eR eM row mss ws stamps sack shift row').mp run with
  | agreed _ _ _ _ href =>
    obtain ⟨_, mask, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
    cases Library.ok_inj (href.symm.trans mask)
    rfl

/-- A SYN taken at any device MTU leaves no segment counted. -/
theorem accept_syn_with_mtu_none_counted {row row' : conn.Conn B E} {mss : Option U16}
    {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg}
    {ends : conn.Ends} {now : U64} {mtu : U32}
    (run : user.Conn.accept_syn_with_mtu bR bM eR eM row mss ws sack seg ends now mtu = ok row') :
    row'.send_cold.iw_sent = 0#u64 := by
  match (TcpEffect.accept_syn_with_mtu_effect bR bM eR eM row mss ws sack seg ends now mtu row').mp
      run with
  | .accepted (startSending := start) (agree := agree) (refreshColdMask := masking)
      (offerSynWindow := offer) .. =>
    obtain ⟨_, mask, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
    cases Library.ok_inj (masking.symm.trans mask)
    cases (TcpEffect.offer_syn_window_effect bR bM eR eM _ _).mp offer with
    | offer _ _ _ =>
      have started := start_sending_none_counted start
      exact (agree_keeps_count agree).trans started

/-- An active OPEN leaves no segment counted. -/
theorem open_active_none_counted {row row' : conn.Conn B E} {ends : conn.Ends} {now generation : U64}
    (run : user.Conn.open_active bR bM eR eM row ends now generation = ok (.Ok (), row')) :
    row'.send_cold.iw_sent = 0#u64 := by
  cases (TcpEffect.open_active_effect bR bM eR eM row ends now generation _).mp run with
  | opened _ _ _ _ _ _ startSending _ _ refreshColdMask =>
    have started := start_sending_none_counted startSending
    obtain ⟨_, mask, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
    cases Library.ok_inj (refreshColdMask.symm.trans mask)
    exact started

end TcpLayerTopHandshakeConnOps
