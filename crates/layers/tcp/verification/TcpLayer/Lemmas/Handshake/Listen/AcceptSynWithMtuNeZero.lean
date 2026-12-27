import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Effect.User.AcceptSyn

/-! # A SYN taken at a device MTU agrees a positive send MSS

`accept_syn_with_mtu` agrees Eff.snd.MSS (RFC 9293 section 3.7.1) from the
peer's MSS option (at least 48) and the device MSS. When the device MSS
exceeds the SYN,ACK's option overhead (the twelve octets of the Timestamps
option when the listener offers them and the SYN carries them, else none) the
send MSS is positive.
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

/-- `seat_iss` leaves the Timestamps setting. -/
theorem seat_iss_offer (x d : conn.Conn B E) (iss : U32)
    (h : user.Conn.seat_iss iR iM eR eM x iss = ok d) : d.offer_timestamps = x.offer_timestamps := by
  cases (TcpEffect.seat_iss_effect iR iM eR eM x iss d).mp h <;> rfl

/-- `start_sending` binds the SYN's Timestamps offer to the row's setting:
it resets the prior active offer to `Current` and leaves the setting. -/
theorem start_sending_ts_offer (x d : conn.Conn B E)
    (h : user.Conn.start_sending iR iM eR eM x = ok d) :
    TcpLayerUser.connSynTimestampOffer d = x.offer_timestamps := by
  match (TcpEffect.start_sending_effect iR iM eR eM x d).mp h with
  | .started (seatIss := seatRun) (settleIdle := settleRun) (startIdle := startRun)
      (refreshColdMask := refreshRun) .. =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ d refreshRun
    rw [TcpEffect.start_idle_arm, TcpEffect.arm_idle_eq] at startRun
    rw [← ok_inj startRun]
    rw [TcpLayerSettleIdle.settle_idle_eq] at settleRun
    have unchanged := seat_iss_offer iR iM eR eM _ _ _ seatRun
    rw [← ok_inj settleRun]
    simp [TcpLayerUser.connSynTimestampOffer, conn.Conn.send_cold, conn.SendCold.EMPTY_eq,
      TcpEffect.initializedSendRow]
    exact unchanged

/-- RFC 9293 section 3.7.1 on `send_mss_for`: Eff.snd.MSS is positive when the
local MSS exceeds the option overhead and the path MSS exceeds twelve, since
the peer's MSS option counts at least `MIN_SEND_MSS` (48) and the default is
536 or 1220. -/
theorem send_mss_for_pos (c : conn.Conn B E) (mss : Option U16) (b : Bool) (v : U64)
    (h : arrive.Conn.send_mss_for iR iM eR eM c mss b = ok v)
    (hrecv : (if TcpLayerUser.connSynTimestampOffer c && b then 12 else 0) <
      c.incarnation.agreed.receive_mss.val)
    (hpath : 12 < c.incarnation.send_cold.path_mss.val) : v.val ≠ 0 := by
  have hv := TcpLayerTier1.send_mss_for_val iR iM eR eM c mss b v h
  have hpeer : 12 < TcpLayerTier1.peerSendMss c.incarnation.ends.network mss := by
    cases mss with
    | none =>
      cases c.incarnation.ends.network <;>
        simp [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4_eq, conn.DEFAULT_MSS_V6_eq]
    | some m =>
      have hm : TcpLayerTier1.peerSendMss c.incarnation.ends.network (some m) = max m.val 48 := rfl
      rw [hm]; omega
  revert hv hrecv
  generalize (TcpLayerUser.connSynTimestampOffer c && b) = t
  cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- At a device MTU whose MSS exceeds the SYN,ACK's option overhead, the row
`accept_syn_with_mtu` makes has a positive send MSS. -/
theorem accept_syn_with_mtu_ne_zero (row row1 : conn.Conn B E) (mss : Option U16)
    (window_scale : Option U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (sg : arrive.Seg) (ends : conn.Ends) (now : U64) (mtu : U32)
    (h : user.Conn.accept_syn_with_mtu iR iM eR eM row mss window_scale sack_permitted sg ends now
      mtu = ok row1)
    (room : (if row.settings.offer_timestamps && sg.stamps.isSome then 12 else 0) <
      (TcpEffect.deviceMss ends.network mtu).val) :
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
  have hoffer := start_sending_ts_offer iR iM eR eM _ _ hs1
  exact send_mss_for_pos iR iM eR eM _ mss _ _ hmss
    (by
      show (if TcpLayerUser.connSynTimestampOffer s1 && sg.stamps.isSome then 12 else 0) <
        (TcpEffect.deviceMss ends.network mtu).val
      rw [hoffer]; exact room)
    (by show 12 < s1.send_cold.path_mss.val; rw [hpath, hfar]; omega)
    (by have hz : (0#u64 : U64).val = 0 := rfl; rw [← ha_mss, ← hz, ← hzero])

/-- RFC 9293 section 3.7.1 on `send_mss_for`: with a local MSS at most the
option overhead and below the send MSS floor, Eff.snd.MSS is zero. -/
theorem send_mss_for_zero_of_full (c : conn.Conn B E) (mss : Option U16) (b : Bool) (v : U64)
    (h : arrive.Conn.send_mss_for iR iM eR eM c mss b = ok v)
    (full : c.incarnation.agreed.receive_mss.val ≤
      (if TcpLayerUser.connSynTimestampOffer c && b then 12 else 0)) : v.val = 0 := by
  have hv := TcpLayerTier1.send_mss_for_val iR iM eR eM c mss b v h
  revert hv full
  generalize (TcpLayerUser.connSynTimestampOffer c && b) = t
  cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- At a device MTU whose MSS does not exceed the SYN,ACK's option overhead,
the row `accept_syn_with_mtu` makes has a send MSS of zero (RFC 9293 section
3.7.1; crates/layers/tcp/tests/suite/listen_small_device_mtu.rs). -/
theorem accept_syn_with_mtu_zero_of_full (row row1 : conn.Conn B E) (mss : Option U16)
    (window_scale : Option U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (sg : arrive.Seg) (ends : conn.Ends) (now : U64) (mtu : U32)
    (h : user.Conn.accept_syn_with_mtu iR iM eR eM row mss window_scale sack_permitted sg ends now
      mtu = ok row1)
    (full : (TcpEffect.deviceMss ends.network mtu).val ≤
      (if row.settings.offer_timestamps && sg.stamps.isSome then 12 else 0)) :
    row1.agreed.send_mss = 0#u64 := by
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
  have hmss := (TcpLayerTier1.agree_parts iR iM eR eM _ _ _ _ _ _ s2 hs2).1
  have hoffer := start_sending_ts_offer iR iM eR eM _ _ hs1
  have zero := send_mss_for_zero_of_full iR iM eR eM _ mss _ _ hmss
    (by
      show (TcpEffect.deviceMss ends.network mtu).val ≤
        (if TcpLayerUser.connSynTimestampOffer s1 && sg.stamps.isSome then 12 else 0)
      rw [hoffer]; exact full)
  show a.send_mss = 0#u64
  rw [ha_mss]; exact UScalar.eq_of_val_eq zero

end TcpLayerListenMtu
