import TcpLayer.Lemmas.Handshake.Conn.Ops.StartSendingFlight
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.FullSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.User.AcceptSyn

/-! # The highest edge of a row that starts sending

`start_sending` puts SND.UNA in `send.edge`: the peer has offered no window yet (RFC 9293 section
3.10.7.2: the window of a SYN counts from our ISS, which the ACK of our SYN confirms). Nothing after it
in `accept_syn_with_mtu` or `open_active` moves the edge. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeConnOps

variable {B E : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `start_sending` leaves the edge at the first sequence number and no window taken. -/
theorem start_sending_edge {row row' : conn.Conn B E}
    (run : user.Conn.start_sending bR bM eR eM row = ok row') : row'.send.edge = seq.CYCLE ∧ row'.send.taken = 0#u64 := by
  match TcpEffect.start_sending_to_run bR bM eR eM run with
  | .started (settled := settled) (idled := started) (seatIss := seatIss) (settleIdle := settle)
      (startIdle := start) (refreshColdMask := masking) .. =>
    obtain ⟨first, _, seated, value, -⟩ := TcpLayerTopHandshakeConnSpecs.seat_iss_spec bR bM eR eM row 0#u32
    have cycle : first = seq.CYCLE := UScalar.eq_of_val_eq value
    rw [seated] at seatIss
    cases Library.ok_inj seatIss
    obtain ⟨_, mask, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM started
    cases Library.ok_inj (masking.symm.trans mask)
    obtain ⟨_, _, _, _, idle, -⟩ := TcpLayerTopHandshakeConnSpecs.start_idle_spec bR bM eR eM settled
    cases Library.ok_inj (start.symm.trans idle)
    rw [settle_idle_spec] at settle
    cases Library.ok_inj settle
    exact ⟨cycle, rfl⟩

/-- `agree` keeps the edge. -/
theorem agree_keeps_edge {row row' : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {stamps : Option (U32 × U32)} {sack : fictionet_proto_tcp.segment.Permitted} {shift : U8}
    (run : arrive.Conn.agree bR bM eR eM row mss ws stamps sack shift = ok row') :
    row'.send.edge = row.send.edge := by
  cases (TcpEffect.agree_effect bR bM eR eM row mss ws stamps sack shift row').mp run with
  | agreed _ _ _ _ href =>
    obtain ⟨_, mask, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
    cases Library.ok_inj (href.symm.trans mask)
    rfl

/-- A SYN taken at any device MTU offers no edge. -/
theorem accept_syn_with_mtu_edge {row row' : conn.Conn B E} {mss : Option U16}
    {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg}
    {ends : conn.Ends} {now : U64} {mtu : U32}
    (run : user.Conn.accept_syn_with_mtu bR bM eR eM row mss ws sack seg ends now mtu = ok row') :
    row'.send.edge.val = 4294967296 := by
  match (TcpEffect.accept_syn_with_mtu_effect bR bM eR eM row mss ws sack seg ends now mtu row').mp
      run with
  | .accepted (startSending := start) (agree := agree) (refreshColdMask := masking)
      (offerSynWindow := offer) .. =>
    obtain ⟨_, mask, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
    cases Library.ok_inj (masking.symm.trans mask)
    cases (TcpEffect.offer_syn_window_effect bR bM eR eM _ _).mp offer with
    | offer _ _ _ =>
      have started := start_sending_edge start
      exact (congrArg UScalar.val ((agree_keeps_edge agree).trans started.1)).trans seq.CYCLE_val

/-- The window of a SYN taken at any device MTU is the one of its header, which has 16 bits. -/
theorem accept_syn_with_mtu_taken {row row' : conn.Conn B E} {mss : Option U16}
    {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg}
    {ends : conn.Ends} {now : U64} {mtu : U32}
    (run : user.Conn.accept_syn_with_mtu bR bM eR eM row mss ws sack seg ends now mtu = ok row') :
    row'.send.taken.val ≤ 65535 := by
  match (TcpEffect.accept_syn_with_mtu_effect bR bM eR eM row mss ws sack seg ends now mtu row').mp
      run with
  | .accepted (refreshColdMask := masking) (offerSynWindow := offer) .. =>
    obtain ⟨_, mask, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
    cases Library.ok_inj (masking.symm.trans mask)
    cases (TcpEffect.offer_syn_window_effect bR bM eR eM _ _).mp offer with
    | offer _ _ _ =>
      show (UScalar.cast .U64 seg.window).val ≤ 65535
      have bound := seg.window.hBounds
      rw [UScalar.cast_val_mod_pow_greater_numBits_eq .U64 seg.window (by decide)]
      scalar_tac

/-- An active OPEN has taken no window. -/
theorem open_active_mtu_taken {row row' : conn.Conn B E} {ends : conn.Ends} {now generation : U64}
    {mtu : U32}
    (run : user.Conn.open_active_with_mtu bR bM eR eM row ends now generation mtu = ok (.Ok (), row')) :
    row'.send.taken = 0#u64 := by
  obtain ⟨c0, cg, opened, -, rfl⟩ := TcpLayerTopHandshakeOpenMtu.open_active_with_mtu_frame bR bM eR eM run
  cases (TcpEffect.open_active_effect bR bM eR eM row ends now generation _).mp opened with
  | opened _ _ _ _ _ _ startSending _ _ refreshColdMask =>
    obtain ⟨_, mask, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
    cases Library.ok_inj (refreshColdMask.symm.trans mask)
    exact (start_sending_edge startSending).2

/-- An active OPEN has no edge offered. -/
theorem open_active_mtu_edge {row row' : conn.Conn B E} {ends : conn.Ends} {now generation : U64}
    {mtu : U32}
    (run : user.Conn.open_active_with_mtu bR bM eR eM row ends now generation mtu = ok (.Ok (), row')) :
    row'.send.edge.val = 4294967296 := by
  obtain ⟨c0, cg, opened, -, rfl⟩ := TcpLayerTopHandshakeOpenMtu.open_active_with_mtu_frame bR bM eR eM run
  cases (TcpEffect.open_active_effect bR bM eR eM row ends now generation _).mp opened with
  | opened _ _ _ _ _ _ startSending _ _ refreshColdMask =>
    have started := start_sending_edge startSending
    obtain ⟨_, mask, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
    cases Library.ok_inj (refreshColdMask.symm.trans mask)
    exact (congrArg UScalar.val started.1).trans seq.CYCLE_val

end TcpLayerTopHandshakeConnOps
