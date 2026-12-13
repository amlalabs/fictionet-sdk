import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Effect.User.AcceptSyn

/-! # A SYN taken at a device MTU agrees a positive send MSS

`accept_syn_with_mtu` agrees Eff.snd.MSS (RFC 9293 section 3.7.1) from the
peer's MSS option (at least 48) and the device MSS. When the device MSS
exceeds the twelve octets of the Timestamps option the send MSS is positive.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv ok_inj)

set_option autoImplicit false

namespace TcpLayerListenMtu

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8))
  (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
  (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `start_sending` resets the path MSS to `FAR`. -/
theorem start_sending_path_far (x d : conn.Conn B E)
    (h : user.Conn.start_sending iR iM eR eM x = ok d) :
    d.send_cold.path_mss = seq.FAR := by
  match (TcpEffect.start_sending_effect iR iM eR eM x d).mp h with
  | .started (settleIdle := settleRun) (startIdle := startRun) (refreshColdMask := refreshRun) .. =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ d refreshRun
    rw [TcpEffect.start_idle_arm, TcpEffect.arm_idle_eq] at startRun
    rw [← ok_inj startRun]
    rw [TcpLayerSettleIdle.settle_idle_eq] at settleRun
    rw [← ok_inj settleRun]
    simp [conn.Conn.send_cold, conn.SendCold.EMPTY_eq, TcpEffect.initializedSendRow]

/-- At a device MTU whose MSS exceeds the Timestamps option, the row
`accept_syn_with_mtu` makes has a positive send MSS. -/
theorem accept_syn_with_mtu_ne_zero (row row1 : conn.Conn B E) (mss : Option U16)
    (window_scale : Option U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (sg : arrive.Seg) (ends : conn.Ends) (now : U64) (mtu : U32)
    (h : user.Conn.accept_syn_with_mtu iR iM eR eM row mss window_scale sack_permitted sg ends now
      mtu = ok row1)
    (room : 12 < (TcpEffect.deviceMss ends.network mtu).val) :
    row1.agreed.send_mss ≠ 0#u64 := by
  intro hzero
  simp only [TcpEffect.accept_syn_with_mtu_eq, TcpEffect.synRow, TcpEffect.irsRowMtu,
    TcpEffect.synReceivedRow] at h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  iterate 5 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rename_i a ha
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
  obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ hs3
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result iR iM eR eM _ _ hs4
  have ha_mss : a.send_mss = s2.agreed.send_mss := by
    split at ha <;> obtain rfl := ok_inj ha <;> rfl
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp only [seq.FAR_eq, core.num.U64.MAX, UScalar.val]; decide
  have hmss := (TcpLayerTier1.agree_parts iR iM eR eM _ _ _ _ _ _ s2 hs2).1
  have hpath := start_sending_path_far iR iM eR eM _ _ hs1
  exact TcpLayerDispatch.send_mss_for_ne_zero iR iM eR eM _ mss _ _ hmss room
    (by show 12 < s1.send_cold.path_mss.val; rw [hpath, hfar]; omega)
    (by have hz : (0#u64 : U64).val = 0 := rfl; rw [← ha_mss, ← hz, ← hzero])

end TcpLayerListenMtu
