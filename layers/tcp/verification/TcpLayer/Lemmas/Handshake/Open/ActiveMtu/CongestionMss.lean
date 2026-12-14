import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.Frame

/-! # The active OPEN's SMSS is its send MSS

`open_active_with_mtu` opens the congestion state with the send MSS it sets
(`Congestion::opened(send_mss, …)`, user.rs), so the row's SMSS is its send MSS.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeOpenMtu

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem open_active_mtu_congestion_mss {c c' : conn.Conn B E} {ends : conn.Ends}
    {now generation : U64} {mtu : U32}
    (h : user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu = ok (.Ok (), c')) :
    c'.congestion.mss = c'.agreed.send_mss := by
  obtain ⟨c0, cg, -, hcg, rfl⟩ := open_active_with_mtu_frame iR iM eR eM h
  obtain ⟨iw, -, rfl⟩ := TcpEffect.Congestion.opened_state hcg
  rfl

end TcpLayerTopHandshakeOpenMtu
