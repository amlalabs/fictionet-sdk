import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.PathMtuSpec

/-! # A path MTU report keeps the SMSS within the send MSS

`lower_send_mss` (icmp.rs) sets the send MSS to `min(send MSS, mss)` and the SMSS to
`min(SMSS, mss)`, so an SMSS at most the send MSS stays so (`PathMtuWrite`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeIcmpSpecs

theorem PathMtuWrite.smss_le_send_mss {B E : Type} {row after : conn.Conn B E}
    {room ip options : Nat} (write : PathMtuWrite row after room ip options)
    (old : row.congestion.mss.val ≤ row.agreed.send_mss.val) :
    after.congestion.mss.val ≤ after.agreed.send_mss.val := by
  obtain ⟨_, smss, cmss, _, _, hs, hc, _, _, _, _, _, _, shape⟩ := write
  rw [shape]
  show cmss.val ≤ smss.val
  rw [hs, hc, Nat.min_def, Nat.min_def]
  split <;> split <;> omega

theorem path_mtu_smss_le_send_mss {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row row' : conn.Conn B E} {mtu : U32} {total ihl : U16}
    (h : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok row')
    (old : row.congestion.mss.val ≤ row.agreed.send_mss.val) :
    row'.congestion.mss.val ≤ row'.agreed.send_mss.val := by
  obtain ⟨after, run, same | ⟨_, _, write⟩⟩ := path_mtu_exact_spec bR bM eR eM row mtu total ihl
  · rw [h] at run
    obtain rfl := TcpLayerArrive.ok_inj run
    rw [same]; exact old
  · rw [h] at run
    obtain rfl := TcpLayerArrive.ok_inj run
    exact write.smss_le_send_mss old

end TcpLayerTopHandshakeIcmpSpecs
