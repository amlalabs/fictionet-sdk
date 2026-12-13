import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps

/-! # A SYN taken agrees Timestamps only when the row offers them (`accept_syn`)

`accept_syn` starts the send state afresh (the SYN's offer is the row's setting,
`active_ts_offer = Current`) and `agree` turns Timestamps on only when that offer
is on and the peer's SYN carries the option (RFC 7323 section 3.2). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeConnOps

/-- A row that agreed Timestamps on a SYN taken offers them. -/
theorem accept_syn_with_mtu_offer_of_stamps {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) {c c' : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sack_perm : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends}
    {now : U64} {mtu : U32} (listen : c.state = .Listen)
    (h : user.Conn.accept_syn_with_mtu bR bM eR eM c mss ws sack_perm seg ends now mtu = ok c')
    (hon : c'.incarnation.agreed.stamps = .On) : c'.settings.offer_timestamps = true := by
  have offered := TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_stamps bR bM eR eM lw c c' mss ws
    sack_perm seg ends now mtu listen h
  simp only [hon] at offered
  have settings : c'.settings = c.settings :=
    (TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_estimator_spec bR bM eR eM lw c c' mss ws
      sack_perm seg ends now mtu listen h).2.2.1
  rw [settings]
  exact (Bool.and_eq_true_iff.mp offered.symm).1

theorem accept_syn_offer_of_stamps {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) {c c' : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sack_perm : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends}
    {now : U64} (listen : c.state = .Listen)
    (h : user.Conn.accept_syn bR bM eR eM c mss ws sack_perm seg ends now = ok c')
    (hon : c'.incarnation.agreed.stamps = .On) : c'.settings.offer_timestamps = true :=
  accept_syn_with_mtu_offer_of_stamps (mtu := 0#u32) bR bM eR eM lw listen h hon

end TcpLayerTopHandshakeConnOps
