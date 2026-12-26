import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.TxTos

/-! # The type of service octet of a reset

RFC 3168 6.1.1, 6.1.4: ECT is for data segments. A reset has the octet of its connection without the ECN field. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvArmRstItem

/-- A TOS with the ECN bits cleared carries no ECN codepoint. -/
theorem tos_mask_mod4 (v : U8) : (v &&& 252#u8).val % 4 = 0 := by
  rw [UScalar.val_and]
  show (v.val &&& 252) % 2 ^ 2 = 0
  rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.land_assoc]
  exact Nat.and_zero _

/-- `tx_tos` of a reset: the row's TOS with the ECN bits cleared. -/
theorem tx_tos_rst_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    conn.Conn.tx_tos iR iM eR eM c 0#u64 0#u64 arrive.RST = ok (c.settings.tos &&& 252#u8) := by
  rewrite [conn.Conn.tx_tos_eq]
  cases c.incarnation.agreed.ecn <;> simp [bind_ok, lift]

end TcpLayerTopHandshakeSynRecvArmRstItem
