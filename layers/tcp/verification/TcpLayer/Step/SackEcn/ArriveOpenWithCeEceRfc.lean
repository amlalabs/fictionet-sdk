import FictionetLayerTcp
import TcpProtoSpec
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Cubic
import Pool
import TcpProtoSpec.SackRecovery
import RttProofs
import TcpSegmentRfc
import TcpProtoSpec.Lookup
import TcpSerialEquivalence
import Sockets.Spec.Core
import TcpLayer.Lemmas.SackEcn.EarlyFirstHoleSpec
import TcpLayer.Lemmas.SackEcn.FillSackRfc
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Arrive.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerSackEcn

/-- Abstract real-arithmetic `TcpProtoSpec.Cubic.State` view of a `conn.Conn`'s
congestion and CUBIC fields. Written as a local notation so no theorem signature
mentions a package-local definition (required by `#rfc_acceptance`). -/
local notation "cubicState⟦" c "⟧" =>
  ({ cwnd := ((congestion.Congestion.cwnd (conn.Incarnation.congestion (conn.Conn.incarnation c))).val : ℝ),
     ssthresh := ((congestion.Congestion.ssthresh (conn.Incarnation.congestion (conn.Conn.incarnation c))).val : ℝ),
     smss := ((congestion.Congestion.mss (conn.Incarnation.congestion (conn.Conn.incarnation c))).val : ℝ),
     wMax := ((congestion.Cubic.w_max (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     cwndPrior := ((congestion.Cubic.cwnd_prior (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     cwndEpoch := ((congestion.Cubic.cwnd_epoch (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     wEst := ((congestion.Cubic.w_est (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     k := ((congestion.Cubic.k_ms (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ) / 1000,
     tEpoch := ((congestion.Cubic.t_epoch (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ) / 1000,
     epochActive := congestion.Cubic.epoch_active (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c))),
     fastConvergence := congestion.Cubic.fast_convergence (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c))),
     inTimeout := match congestion.Congestion.recovery (conn.Incarnation.congestion (conn.Conn.incarnation c)) with
       | congestion.Recovery.Timeout => true | _ => false } :
    TcpProtoSpec.Cubic.State)

/-- Row `i` of a list of rows of a run table; a place past the list reads as
the empty run. A local notation, so no theorem signature mentions a
package-local definition (required by `#rfc_acceptance`). -/
local notation "row⟦" l ", " i "⟧" =>
  (Option.getD (l[i]?) ({ start := 0#u64, «end» := 0#u64 } : assemble.Run))

/-- RFC 3168 §§6.1.3, 6.1.5: when an acceptable, PAWS-valid, non-RST, non-SYN
segment marked with IP CE (`ce = true`) arrives on an ECN-agreed connection in
`arrive_open_with` (without TIME-WAIT reopen and without being rejected by ACK
validation), a processed ACK sets the ECE obligation. Without ACK, the silent
drop leaves the row unchanged. -/
theorem arrive_open_with_ce_ece_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ends : conn.Ends) (now : U64)
    (reply : arrive.Reply)
    (_hno_reopen : arrive.Conn.can_reopen_time_wait iR iM eR eM c seg = ok false)
    (hno_rst : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst = false)
    (hno_syn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = false)
    (hno_missing_ts : ¬ (c.incarnation.agreed.stamps = .On ∧ seg.stamps = none))
    (hpaws_ok : arrive.Conn.paws_rejects iR iM eR eM c seg = ok false)
    (hacc : ∃ len win, arrive.segment_length seg = ok len ∧
      conn.Conn.receive_window iR iM eR eM c = ok win ∧
      arrive.acceptable c.incarnation.recv.next win seg.seq len = ok true)
    (hack_go : (TcpProtoSpec.Flags.ofNat seg.flags.val).ack = true →
      ∃ c2, arrive.Conn.arrive_ack_with iR iM eR eM c seg decoded.options.sack decoded.options.sack_len = ok (.Go, c2) ∧
        c2.incarnation.agreed.ecn = .On ∧ c2.reopen.from_tw = false)
    (h : arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends true now = ok (reply, c')) :
    c.incarnation.agreed.ecn = conn.Ecn.On →
      ((TcpProtoSpec.Flags.ofNat seg.flags.val).ack = true → c'.incarnation.ecn.ece_owed = true) ∧
      ((TcpProtoSpec.Flags.ofNat seg.flags.val).ack = false → c' = c) := by
  intro hc_ecn
  have hscope : TcpLayerTier1.timeWaitSynScope c seg = false := by
    simp [TcpLayerTier1.timeWaitSynScope, hno_syn]
  unfold arrive.Conn.arrive_open_with at h
  simp only [TcpLayerTier1.time_wait_syn_freshness_rfc, hscope, Bool.false_eq_true,
    ↓reduceIte, bind_ok] at h
  obtain ⟨aw, haw, h⟩ := bind_ok_inv h
  obtain ⟨has_ack, hack_eq, h⟩ := bind_ok_inv h
  rw [hc_ecn] at h
  simp only [bind_ok, uncurry_apply_pair, Bool.true_and, Bool.or_true, ↓reduceIte] at h
  obtain ⟨⟨s_sk, _⟩, hs_eq, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hs_id : s_sk = c.incarnation.agreed.sack := by
    cases hsk : c.incarnation.agreed.sack <;> rw [hsk] at hs_eq <;> exact (Prod.mk.inj (ok_inj hs_eq)).1.symm
  subst hs_id
  have hag : ({ c.incarnation.agreed with sack := c.incarnation.agreed.sack, ecn := .On } : conn.Agreed) = c.incarnation.agreed := by
    cases h_ag : c.incarnation.agreed with
    | mk _ _ _ _ _ _ _ ecn_v =>
      rw [h_ag] at hc_ecn; dsimp only at hc_ecn; subst hc_ecn; rfl
  rw [hag] at h
  obtain ⟨⟨mid, rep⟩, hdisp, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨r1, s1⟩, hgw, hdisp⟩ := bind_ok_inv hdisp
  simp only [uncurry_apply_pair] at hdisp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hdisp)
  suffices core : ((TcpProtoSpec.Flags.ofNat seg.flags.val).ack = true → s1.incarnation.ecn.ece_owed = true) ∧
      ((TcpProtoSpec.Flags.ofNat seg.flags.val).ack = false → s1 = c) by
    cases aw
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← (Prod.mk.inj (ok_inj h)).2]; exact core
    · simp only [↓reduceIte] at h
      obtain ⟨fin, hfin, h⟩ := bind_ok_inv h
      rw [← (Prod.mk.inj (ok_inj h)).2]
      refine ⟨fun ack => ?_, fun noAck => ?_⟩
      · rw [crossing_syn_ack_ecn iR iM eR eM _ _ _ hno_syn hfin]; exact core.1 ack
      · rw [core.2 noAck] at hfin
        have awaited := crossing_awaited_true iR iM eR eM c haw
        rw [crossing_syn_ack_unmarked iR iM eR eM c _ (by rw [awaited]; intro e; cases e)] at hfin
        exact (ok_inj hfin).symm
  change arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes decoded.options.sack decoded.options.sack_len true = ok (r1, s1) at hgw
  clear h
  replace h := hgw
  clear hgw
  unfold arrive.Conn.arrive_open_general_with at h
  obtain ⟨has_rst, hrst, h⟩ := bind_ok_inv h
  have hrst_f : has_rst = false := by
    unfold arrive.has at hrst; simp only [lift, bind_ok] at hrst
    have hb : (seg.flags &&& arrive.RST != 0#u8) = seg.flags.val.testBit 2 :=
      u8_and_bit_ne_zero seg.flags arrive.RST 2 (by simp [arrive.RST_eq])
    have hbit : seg.flags.val.testBit 2 = false := hno_rst
    rw [hb, hbit] at hrst; exact (ok_inj hrst).symm
  subst hrst_f
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨u, hu, h⟩ := bind_ok_inv h
  obtain ⟨⟨s_st, b1⟩, hst_eq, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hst_id : s_st = c.incarnation.agreed.stamps ∧ (b1 = true ↔ c.incarnation.agreed.stamps = .On) := by
    cases hst : c.incarnation.agreed.stamps <;> rw [hst] at hst_eq <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hst_eq) <;> simp
  obtain ⟨rfl, hb1_iff⟩ := hst_id
  have hmiss_f : (b1 && core.option.Option.is_none seg.stamps) = false := by
    cases hb1 : b1
    · rfl
    · cases hseg : seg.stamps
      · exact False.elim (hno_missing_ts ⟨hb1_iff.mp hb1, hseg⟩)
      · rfl
  simp only [hmiss_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  have hceq2 : ({ c with incarnation := { c.incarnation with
    agreed := { c.incarnation.agreed with stamps := c.incarnation.agreed.stamps } } } : conn.Conn B E) = c := rfl
  rw [hceq2] at h
  obtain ⟨len, win, hlen, hwin, hacc_ok⟩ := hacc
  rw [hlen, bind_ok, hpaws_ok, bind_ok, hwin, bind_ok, hacc_ok, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨has_syn, hsyn, h⟩ := bind_ok_inv h
  have hsyn_f : has_syn = false := by
    unfold arrive.has at hsyn; simp only [lift, bind_ok] at hsyn
    have hb : (seg.flags &&& arrive.SYN != 0#u8) = seg.flags.val.testBit 1 :=
      u8_and_bit_ne_zero seg.flags arrive.SYN 1 (by simp [arrive.SYN_eq])
    have hbit : seg.flags.val.testBit 1 = false := hno_syn
    rw [hb, hbit] at hsyn; exact (ok_inj hsyn).symm
  subst hsyn_f
  obtain ⟨has_ack2, hack2, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok, uncurry_apply_pair, not_true_eq_false, decide_false, Bool.not_true, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
  have hack_eq2 : has_ack2 = (TcpProtoSpec.Flags.ofNat seg.flags.val).ack := by
    unfold arrive.has at hack2; simp only [lift, bind_ok] at hack2
    have hb : (seg.flags &&& arrive.ACK != 0#u8) = seg.flags.val.testBit 4 :=
      u8_and_bit_ne_zero seg.flags arrive.ACK 4 (by simp [arrive.ACK_eq])
    rw [hb] at hack2; exact (ok_inj hack2).symm
  cases ha : has_ack2
  · refine ⟨?_, fun _ => ?_⟩
    · intro ack
      rw [← hack_eq2, ha] at ack
      cases ack
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    exact (Prod.mk.inj (ok_inj h)).2.symm
  · refine ⟨fun _ => ?_, ?_⟩
    swap
    · intro noAck
      rw [← hack_eq2, ha] at noAck
      cases noAck
    simp only [ha, ↓reduceIte] at h
    obtain ⟨c2, hc2, hc2_ecn, hc2_ftw⟩ := hack_go (ha ▸ hack_eq2.symm)
    cases u
    case true =>
      obtain ⟨state, flat⟩ := syn_ack_unsent_true iR iM eR eM c hu
      exact (arrive_ack_with_flat_not_go iR iM eR eM c c2 seg _ _ state flat hc2).elim
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [hc2, bind_ok] at h
    simp only [uncurry_apply_pair, bind_ok, ↓reduceIte] at h
    obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
    have h3 := heard_ecn_eq iR iM eR eM c2 c3 c2.now hc3
    obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
    have h4 : c4.incarnation.agreed = c3.incarnation.agreed ∧ c4.reopen = c3.reopen := by
      obtain ⟨⟨s1, b7⟩, hs1, hc4⟩ := bind_ok_inv hc4
      simp only [uncurry_apply_pair] at hc4
      have hs1_id : s1 = c3.incarnation.agreed.stamps := by
        cases hst : c3.incarnation.agreed.stamps <;> rw [hst] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
      subst hs1_id
      split at hc4
      · have ht := note_timestamp_ecn_eq iR iM eR eM _ c4 _ hc4
        exact ⟨ht.2.1, ht.2.2⟩
      · rw [← ok_inj hc4]; exact ⟨rfl, rfl⟩
    have hc4_ecn : c4.incarnation.agreed.ecn = .On := by rw [h4.1, h3.2.1, hc2_ecn]
    have hc4_ftw : c4.reopen.from_tw = false := by rw [h4.2, h3.2.2, hc2_ftw]
    rw [hc4_ecn] at h
    simp only [bind_ok, uncurry_apply_pair] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨es, -, h⟩ := bind_ok_inv h
    simp only [Bool.and_true, ↓reduceIte] at h
    obtain ⟨c5, hc5, h⟩ := bind_ok_inv h
    obtain ⟨_, hm5⟩ := refresh_cold_mask_eq iR iM eR eM _ c5 hc5
    obtain ⟨c6, hc6, h⟩ := bind_ok_inv h
    have hc6_ecn := arrive_text_ecn_eq iR iM eR eM c5 c6 seg bytes (by rw [hm5]; exact hc4_ftw) hc6
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2, hc6_ecn, hm5]
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      split at h <;> rw [← (Prod.mk.inj (ok_inj h)).2, hc6_ecn, hm5]

end TcpLayerSackEcn
