import TcpLayerArrive

/-! # A zero effective send MSS on a passive open (RFC 9293 section 3.7.1)

What `send_mss_for` and `accept_syn_with_mtu` give when the effective send MSS
they agree is zero: the SYN's MSS option leaves no room (`noSendRoom`), or the
receive MSS of the device MTU (`conn.device_mss`) leaves none. Used by
`TcpLayerDispatch.listen_rfc`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerDispatch

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerUser (connSynTimestampOffer)

section ZeroSendMss

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8))
  (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
  (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem sat_sub_val (a b : U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
  have ha := a.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat] at *
  simp only [UScalarTy.numBits] at *
  omega

private theorem min64_val {a b m : U64} (h : seq.min64 a b = ok m) : m.val = min a.val b.val := by
  unfold seq.min64 at h
  by_cases hl : a < b
  · have hv : a.val < b.val := hl
    simp only [hl, ↓reduceIte] at h
    obtain rfl := ok_inj h; omega
  · have hv : ¬ (a.val < b.val) := hl
    simp only [hl, ↓reduceIte] at h
    obtain rfl := ok_inj h; omega

/-- `arm_idle` leaves the send state's cold half and the agreed values. -/
private theorem arm_idle_cold (x d : conn.Conn B E) (h : alive.Conn.arm_idle iR iM eR eM x = ok d) :
    d.send_cold = x.send_cold := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨s, _⟩, hs, h⟩ := bind_ok_inv h
  have hseq : s = x.state := by
    cases hx : x.state <;> simp only [hx] at hs <;> exact (Prod.mk.inj (ok_inj hs)).1.symm
  subst hseq
  simp only [uncurry_apply_pair] at h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]

/-- `start_sending` resets the path MSS and the prior active SYN offer. -/
private theorem start_sending_path_and_offer (x d : conn.Conn B E)
    (h : user.Conn.start_sending iR iM eR eM x = ok d) :
    d.send_cold.path_mss = seq.FAR ∧ d.send_cold.active_ts_offer = .Current := by
  unfold user.Conn.start_sending at h
  iterate 12 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨settled, settleRun, h⟩ := bind_ok_inv h
  obtain ⟨started, startRun, h⟩ := bind_ok_inv h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM started d h
  unfold alive.Conn.start_idle at startRun
  rw [arm_idle_cold iR iM eR eM _ _ startRun]
  unfold alive.Conn.settle_idle at settleRun
  simp only [lift, bind_ok] at settleRun
  split at settleRun <;> rw [← ok_inj settleRun] <;> simp [conn.Conn.send_cold, conn.SendCold.EMPTY]

/-- `seat_iss` leaves the Timestamps setting. -/
private theorem seat_iss_offer (x d : conn.Conn B E) (iss : U32)
    (h : user.Conn.seat_iss iR iM eR eM x iss = ok d) : d.offer_timestamps = x.offer_timestamps := by
  unfold user.Conn.seat_iss at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    rw [← ok_inj h]
  · rw [← ok_inj h]

/-- `arm_idle` leaves the Timestamps setting. -/
private theorem arm_idle_offer (x d : conn.Conn B E) (h : alive.Conn.arm_idle iR iM eR eM x = ok d) :
    d.offer_timestamps = x.offer_timestamps := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨s, _⟩, hs, h⟩ := bind_ok_inv h
  have hseq : s = x.state := by
    cases hx : x.state <;> simp only [hx] at hs <;> exact (Prod.mk.inj (ok_inj hs)).1.symm
  subst hseq
  simp only [uncurry_apply_pair] at h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]

/-- `start_sending` leaves the Timestamps setting. -/
private theorem start_sending_offer (x d : conn.Conn B E)
    (h : user.Conn.start_sending iR iM eR eM x = ok d) : d.offer_timestamps = x.offer_timestamps := by
  unfold user.Conn.start_sending at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  iterate 11 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨settled, settleRun, h⟩ := bind_ok_inv h
  obtain ⟨started, startRun, h⟩ := bind_ok_inv h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM started d h
  unfold alive.Conn.start_idle at startRun
  rw [arm_idle_offer iR iM eR eM _ _ startRun]
  unfold alive.Conn.settle_idle at settleRun
  simp only [lift, bind_ok] at settleRun
  have unchanged := seat_iss_offer iR iM eR eM _ _ _ hs1
  split at settleRun <;> (rw [← ok_inj settleRun]; exact unchanged)

/-- RFC 9293 section 3.7.1 on `send_mss_for`: with a path MSS above the
twelve octets of the Timestamps option, Eff.snd.MSS is zero only for an MSS
option of 0, or of at most 12 when this end offers Timestamps and the segment
carries them, or for a receive MSS (MMS_S, from the device MTU) of 0, or of at
most 12 when this end offers Timestamps and the segment carries them. -/
theorem send_mss_for_zero_or_room (c : conn.Conn B E) (mss : Option U16) (b : Bool) (v : U64)
    (h : arrive.Conn.send_mss_for iR iM eR eM c mss b = ok v)
    (hpath : 12 < c.incarnation.send_cold.path_mss.val) (hzero : v.val = 0) :
    (c.incarnation.agreed.receive_mss.val = 0 ∨
      (c.incarnation.agreed.receive_mss.val ≤ 12 ∧ connSynTimestampOffer c = true ∧ b = true)) ∨
    ∃ m : U16, mss = some m ∧
      (m.val = 0 ∨ (m.val ≤ 12 ∧ connSynTimestampOffer c = true ∧ b = true)) := by
  have hv := TcpLayerTier1.send_mss_for_val iR iM eR eM c mss b v h
  by_cases hc : (connSynTimestampOffer c && b) = true
  · simp only [Bool.and_eq_true] at hc
    simp only [hc, Bool.and_self, ↓reduceIte] at hv
    by_cases hr : c.incarnation.agreed.receive_mss.val ≤ 12
    · exact Or.inl (Or.inr ⟨hr, hc.1, hc.2⟩)
    right
    cases mss with
    | none =>
      exfalso
      have hdef : 12 < TcpLayerTier1.peerSendMss c.incarnation.ends.network none := by
        cases c.incarnation.ends.network <;>
          simp [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4, conn.DEFAULT_MSS_V6]
      omega
    | some m =>
      have hm : TcpLayerTier1.peerSendMss c.incarnation.ends.network (some m) = m.val := rfl
      rw [hm] at hv
      exact ⟨m, rfl, Or.inr ⟨by omega, hc.1, hc.2⟩⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hv
    by_cases hr : c.incarnation.agreed.receive_mss.val = 0
    · exact Or.inl (Or.inl hr)
    right
    cases mss with
    | none =>
      exfalso
      have hdef : 12 < TcpLayerTier1.peerSendMss c.incarnation.ends.network none := by
        cases c.incarnation.ends.network <;>
          simp [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4, conn.DEFAULT_MSS_V6]
      omega
    | some m =>
      have hm : TcpLayerTier1.peerSendMss c.incarnation.ends.network (some m) = m.val := rfl
      rw [hm] at hv
      exact ⟨m, rfl, Or.inl (by omega)⟩

/-- RFC 9293 section 3.7.1 on `send_mss_for`: with a path MSS and a receive
MSS (MMS_S) above the twelve octets of the Timestamps option, Eff.snd.MSS is
zero only for an MSS option of 0, or of at most 12 when this end offers
Timestamps and the segment carries them. -/
theorem send_mss_for_zero (c : conn.Conn B E) (mss : Option U16) (b : Bool) (v : U64)
    (h : arrive.Conn.send_mss_for iR iM eR eM c mss b = ok v)
    (hpath : 12 < c.incarnation.send_cold.path_mss.val)
    (hrecv : 12 < c.incarnation.agreed.receive_mss.val) (hzero : v.val = 0) :
    ∃ m : U16, mss = some m ∧
      (m.val = 0 ∨ (m.val ≤ 12 ∧ connSynTimestampOffer c = true ∧ b = true)) := by
  rcases send_mss_for_zero_or_room iR iM eR eM c mss b v h hpath hzero with hr | hm
  · exfalso; omega
  · exact hm

/-- `accept_syn_with_mtu` agrees a send MSS of zero only for a SYN whose MSS
option is 0, or at most 12 when the row offers Timestamps and the SYN carries
them (RFC 9293 section 3.7.1), or when the receive MSS of the device MTU
(`conn.device_mss`) is 0, or at most 12 when the row offers Timestamps and the
SYN carries them; the path MSS it starts from is `FAR`. -/
theorem accept_syn_with_mtu_zero (row row1 : conn.Conn B E) (mss : Option U16)
    (window_scale : Option U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (sg : arrive.Seg) (ends : conn.Ends) (now : U64) (mtu : U32)
    (h : user.Conn.accept_syn_with_mtu iR iM eR eM row mss window_scale sack_permitted sg ends now
      mtu = ok row1)
    (hzero : row1.agreed.send_mss = 0#u64) :
    (∃ room : U64, conn.device_mss ends.network mtu = ok room ∧
      (room.val = 0 ∨ (room.val ≤ 12 ∧ row.offer_timestamps = true ∧ sg.stamps.isSome = true))) ∨
    ∃ m : U16, mss = some m ∧
      (m.val = 0 ∨ (m.val ≤ 12 ∧ row.offer_timestamps = true ∧ sg.stamps.isSome = true)) := by
  unfold user.Conn.accept_syn_with_mtu at h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨room, hroom, h⟩ := bind_ok_inv h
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
    simp only [seq.FAR, core.num.U64.MAX, UScalar.val]; decide
  have hmss := (TcpLayerTier1.agree_parts iR iM eR eM _ _ _ _ _ _ s2 hs2).1
  have hoff := start_sending_offer iR iM eR eM _ _ hs1
  obtain ⟨hpath, hsnap⟩ := start_sending_path_and_offer iR iM eR eM _ _ hs1
  have hrow : ∀ c : conn.Conn B E, c.offer_timestamps = row.offer_timestamps →
      c.incarnation.send_cold.active_ts_offer = .Current →
      connSynTimestampOffer c = row.offer_timestamps := by
    intro c h1 h2
    unfold connSynTimestampOffer
    rw [h2, h1]
  rcases send_mss_for_zero_or_room iR iM eR eM _ mss _ _ hmss
    (by show 12 < s1.send_cold.path_mss.val; rw [hpath, hfar]; omega)
    (by have hz : (0#u64 : U64).val = 0 := rfl; rw [← ha_mss, ← hz, ← hzero]) with hr | ⟨m, hm, hmv⟩
  · left
    refine ⟨room, hroom, ?_⟩
    rcases hr with h0 | ⟨h12, ho, hst⟩
    · exact Or.inl h0
    · have hc := hrow _ hoff hsnap
      exact Or.inr ⟨h12, by rw [← hc]; exact ho, hst⟩
  · right
    refine ⟨m, hm, ?_⟩
    rcases hmv with h0 | ⟨h12, ho, hst⟩
    · exact Or.inl h0
    · have hc := hrow _ hoff hsnap
      exact Or.inr ⟨h12, by rw [← hc]; exact ho, hst⟩

/-- `accept_syn` agrees a send MSS of zero only for a SYN whose MSS option is
0, or at most 12 when the row offers Timestamps and the SYN carries them (RFC
9293 section 3.7.1); the path MSS it starts from is `FAR`. -/
theorem accept_syn_zero (row row1 : conn.Conn B E) (mss : Option U16) (window_scale : Option U8)
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (sg : arrive.Seg) (ends : conn.Ends)
    (now : U64)
    (h : user.Conn.accept_syn iR iM eR eM row mss window_scale sack_permitted sg ends now = ok row1)
    (hzero : row1.agreed.send_mss = 0#u64) :
    ∃ m : U16, mss = some m ∧
      (m.val = 0 ∨ (m.val ≤ 12 ∧ row.offer_timestamps = true ∧ sg.stamps.isSome = true)) := by
  unfold user.Conn.accept_syn at h
  rcases accept_syn_with_mtu_zero iR iM eR eM row row1 mss window_scale sack_permitted sg ends now
    0#u32 h hzero with ⟨room, hroom, hle⟩ | hm
  · exfalso
    unfold conn.device_mss at hroom
    have hbig : 12 < room.val := by
      cases hn : ends.network <;> simp [hn, lift] at hroom <;> rw [← hroom] <;>
        simp [conn.MSS_V4, conn.MSS_V6]
    omega
  · exact hm

/-- The MSS option the decoder takes from a segment is one of its MSS options,
and it takes a Timestamps option only from a segment that carries one
(`TcpSegmentRfc.Rep`, `seg_of`). -/
theorem decoded_mss_ts (d : fictionet_proto_tcp.segment.Decoded) (s : TcpProtoSpec.Segment)
    (len : Usize) (sg : arrive.Seg) (hrep : TcpSegmentRfc.Rep d.options s.options)
    (hsg : arrive.seg_of d len = ok sg) :
    (∀ m : U16, d.options.mss = some m → m.val ∈ s.mssValues) ∧
    (sg.stamps.isSome = true → s.tsValues ≠ []) := by
  obtain ⟨-, -, -, -, -, -, -, hst⟩ := TcpLayerArrive.seg_of_facts d len sg hsg
  refine ⟨fun m hm => ?_, fun hs => ?_⟩
  · have h := hrep.mss
    rw [hm] at h
    have hmem := List.mem_of_mem_head? h.symm
    exact hmem
  · rw [hst] at hs
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (by simpa using hs)
    have h := hrep.ts
    rw [ht] at h
    have hmem := List.mem_of_mem_head? h.symm
    exact List.ne_nil_of_mem hmem

/-- An effective send MSS of zero from `send_mss_for` on the decoder's MSS
and Timestamps options is the spec's `noSendRoom` for the segment the decoder
read, with Timestamps counted when this end's offer is `ourTs`'s (RFC 9293
section 3.7.1). -/
theorem noSendRoom_of_send_mss_zero (c : conn.Conn B E) (d : fictionet_proto_tcp.segment.Decoded)
    (s : TcpProtoSpec.Segment) (len : Usize) (sg : arrive.Seg) (ourTs : Bool) (v : U64)
    (hrep : TcpSegmentRfc.Rep d.options s.options) (hsg : arrive.seg_of d len = ok sg)
    (h : arrive.Conn.send_mss_for iR iM eR eM c d.options.mss sg.stamps.isSome = ok v)
    (hpath : 12 < c.incarnation.send_cold.path_mss.val)
    (hrecv : 12 < c.incarnation.agreed.receive_mss.val) (hzero : v.val = 0)
    (hours : connSynTimestampOffer c = true → ourTs = true) :
    TcpProtoSpec.noSendRoom (TcpProtoSpec.tsUsedWith ourTs s) s = true := by
  obtain ⟨hmss, hts⟩ := decoded_mss_ts d s len sg hrep hsg
  obtain ⟨m, hm, hmv⟩ := send_mss_for_zero iR iM eR eM c _ _ v h hpath hrecv hzero
  unfold TcpProtoSpec.noSendRoom
  refine List.any_eq_true.mpr ⟨m.val, hmss m hm, decide_eq_true ?_⟩
  unfold TcpProtoSpec.synHdrSize TcpProtoSpec.tsUsedWith
  rcases hmv with h0 | ⟨h12, hoff, hst⟩
  · split <;> omega
  · have hne := hts hst
    have hemp : s.tsValues.isEmpty = false := by
      cases hl : s.tsValues with
      | nil => exact absurd hl hne
      | cons _ _ => rfl
    rw [hemp, hours hoff]; simp only [Bool.not_false, Bool.and_self, ↓reduceIte]; omega

end ZeroSendMss

end TcpLayerDispatch
