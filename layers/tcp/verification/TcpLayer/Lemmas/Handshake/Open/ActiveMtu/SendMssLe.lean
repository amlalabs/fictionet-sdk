import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.Frame

/-! # The active OPEN's send MSS is at most the device MSS

`open_active_with_mtu` sets the send MSS to `min(default, device_mss)` (user.rs), so it
is at most the device MSS (RFC 9293 section 3.7.1).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeOpenMtu

open TcpEffect

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem open_active_mtu_send_mss_le {c c' : conn.Conn B E} {ends : conn.Ends}
    {now generation : U64} {mtu : U32}
    (h : user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu = ok (.Ok (), c')) :
    c'.agreed.send_mss.val ≤ (deviceMss ends.network mtu).val := by
  obtain ⟨c0, cg, -, -, rfl⟩ := open_active_with_mtu_frame iR iM eR eM h
  show (activeSendMss ends.network mtu).val ≤ _
  simp only [activeSendMss, lesser_val]
  omega

end TcpLayerTopHandshakeOpenMtu
