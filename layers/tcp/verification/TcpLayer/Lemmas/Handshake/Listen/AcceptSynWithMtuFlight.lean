import TcpLayer.Lemmas.Handshake.Conn.Ops.StartSendingCount
import TcpLayer.Effect.User.AcceptSyn

/-! # The flight table of a row that takes a SYN at a device MTU

`accept_syn_with_mtu` clears the flight table through `start_sending`, and
nothing after it touches the table again. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerListenMtu

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- A SYN taken at any device MTU leaves the row's flight table cleared and no segment of the initial
window counted. -/
theorem accept_syn_with_mtu_flight {row row' : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends} {now : U64} {mtu : U32}
    (run : user.Conn.accept_syn_with_mtu bR bM eR eM row mss ws sack seg ends now mtu = ok row') :
    row'.flight = TcpEffect.flightCleared row.flight ∧ row'.send_cold.iw_sent = 0#u64 := by
  refine ⟨?_, TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_none_counted run⟩
  simp only [TcpEffect.accept_syn_with_mtu_eq, TcpEffect.synRow, TcpEffect.synReceivedRow] at run
  simp only [lift, bind_ok] at run
  iterate 4 (obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run)
  obtain ⟨_, starting, run⟩ := TcpLayerArrive.bind_ok_inv run
  have started := TcpLayerTopHandshakeConnOps.start_sending_flight starting
  iterate 4 (obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run)
  obtain ⟨_, negotiated, run⟩ := TcpLayerArrive.bind_ok_inv run
  have agreed := TcpLayerTopHandshakeConnOps.agree_keeps_flight negotiated
  iterate 4 (obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run)
  obtain ⟨_, mask, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
  rw [mask, bind_ok] at run
  obtain ⟨_, window, run⟩ := TcpLayerArrive.bind_ok_inv run
  cases (TcpEffect.offer_syn_window_effect bR bM eR eM _ _).mp window with
  | offer _ _ _ =>
    cases TcpLayerArrive.ok_inj run
    exact agreed.trans started

end TcpLayerListenMtu
