import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.TxTos

/-! # The type of service octet of a reset

RFC 3168 6.1.1, 6.1.4: ECT is for data segments. A reset has the octet of its connection without the ECN field. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvArmRstItem

/-- Without its ECN bits the octet is four times its Diffserv field. -/
theorem tos_mask (v : U8) : (v &&& 252#u8).val = 4 * (v.val / 4) := by
  have masked : ∀ n < 256, n &&& 252 = 4 * (n / 4) := by decide +kernel
  rw [UScalar.val_and]
  exact masked _ (by scalar_tac)

theorem tos_mask_div4 (v : U8) : (v &&& 252#u8).val / 4 = v.val / 4 := by
  rw [tos_mask, Nat.mul_div_cancel_left _ (by decide)]

/-- A TOS with the ECN bits cleared carries no ECN codepoint. -/
theorem tos_mask_mod4 (v : U8) : (v &&& 252#u8).val % 4 = 0 := by
  rw [tos_mask, Nat.mul_mod_right]

/-- `tx_tos` of a reset: the row's TOS with the ECN bits cleared. -/
theorem tx_tos_rst_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    conn.Conn.tx_tos iR iM eR eM c 0#u64 0#u64 arrive.RST = ok (c.settings.tos &&& 252#u8) := by
  rewrite [conn.Conn.tx_tos_eq]
  cases c.incarnation.agreed.ecn <;> simp [bind_ok, lift]

end TcpLayerTopHandshakeSynRecvArmRstItem
