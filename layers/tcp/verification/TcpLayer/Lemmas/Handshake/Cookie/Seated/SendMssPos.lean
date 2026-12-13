import TcpLayer.Lemmas.Handshake.Listen.AcceptSynWithMtuNeZero
import TcpLayer.Effect.Arrive.SendMssFor
import TcpLayer.Effect.Conn.FlooredSendMss

/-! # A SYN without Timestamps taken at a device MTU agrees a positive send MSS

The rebuilt SYN of a cookie confirmation carries an MSS option and no
Timestamps. `accept_syn_with_mtu` agrees Eff.snd.MSS (RFC 9293 section 3.7.1)
as the least of the peer's MSS (raised to 48), the device MSS and the path
MSS, less no option octets: positive whenever the device MSS is. At IPv6 MTU
68 the device MSS is 8, which `accept_syn_with_mtu_ne_zero` (device MSS above
12) does not cover.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv ok_inj)

set_option autoImplicit false

namespace TcpLayerCookieSeatedPremises

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8))
  (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
  (eM : core.convert.AsMut E (Slice assemble.Run))

theorem accept_syn_with_mtu_ne_zero_unstamped (row row1 : conn.Conn B E) (m : U16)
    (window_scale : Option U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (sg : arrive.Seg) (ends : conn.Ends) (now : U64) (mtu : U32)
    (h : user.Conn.accept_syn_with_mtu iR iM eR eM row (some m) window_scale sack_permitted sg ends
      now mtu = ok row1)
    (noStamps : sg.stamps = none)
    (room : 0 < (TcpEffect.deviceMss ends.network mtu).val) :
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
  have hpath := TcpLayerListenMtu.start_sending_path_far iR iM eR eM _ _ hs1
  rw [noStamps] at hmss
  have hv := TcpEffect.send_mss_for_val iR iM eR eM _ _ _ _ hmss
  have peer : ∀ n, 48 ≤ (TcpEffect.sendMssPeer n (some m)).val := by
    intro n
    show 48 ≤ (TcpEffect.flooredSendMss _).val
    rw [TcpEffect.flooredSendMss_val]; omega
  simp only [TcpEffect.sendMssOptions, Option.isSome_none, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte] at hv
  have zero : s2.agreed.send_mss.val = 0 := by rw [← ha_mss, hzero]; rfl
  have key : ∀ x y z w : Nat, 48 ≤ x → 0 < y → 0 < z → w = 0 → min (min x y) z - w ≠ 0 := by
    intro x y z w hx hy hz hw; omega
  exact key _ _ _ _ (peer _) room
    (by show 0 < s1.send_cold.path_mss.val; rw [hpath, hfar]; omega) rfl (hv.symm.trans zero)

end TcpLayerCookieSeatedPremises
