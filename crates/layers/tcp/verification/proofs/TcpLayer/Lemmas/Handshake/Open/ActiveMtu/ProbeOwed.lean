import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.Frame
import TcpLayer.Lemmas.RowsInvPlus.Host.ActiveProbeOwed

/-! OPEN with the device MTU owes no zero-window probe, has seen none and runs no probe clock: the MTU step after OPEN
(`open_active_with_mtu_frame`) keeps `retrans`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

namespace TcpLayerTopHandshakeOpenMtu

theorem open_active_mtu_probe_off {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c c' : conn.Conn B E} {ends : conn.Ends} {now generation : U64} {mtu : U32}
    (h : user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu = ok (.Ok (), c')) :
    c'.retrans.probe_owed = .No ∧ c'.retrans.probe_ms = 0#u64 ∧ c'.retrans.probe_seen = false := by
  obtain ⟨c0, cg, h0, -, rfl⟩ := open_active_with_mtu_frame iR iM eR eM h
  exact (TcpLayerTopRowsInvPlusHost.open_active_probe_off iR iM eR eM h0 :
    c0.retrans.probe_owed = .No ∧ c0.retrans.probe_ms = 0#u64 ∧ c0.retrans.probe_seen = false)

end TcpLayerTopHandshakeOpenMtu

#print axioms TcpLayerTopHandshakeOpenMtu.open_active_mtu_probe_off
