import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import LayerRfc
import AddressOctets
import RfcFormTcpHost
import Pool
import TcpProtoSpec.SackRecovery
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Alive.HeardOff

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerSynSent

open TcpLayerArrive (bind_ok_inv ok_inj has_rst has_syn has_ack)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec lifted dist)

/-! # SYN-SENT segment arrival against `rfc/tcp` (RFC 9293 §3.10.7.3, RFC 7323 §2.2)

`arrive.Conn.arrive_syn_sent` is the RFC 9293 §3.10.7.3 handler for segments
arriving in `SYN-SENT`. We prove `arrive_syn_sent_rfc` directly against
`TcpProtoSpec.ActionOk` (for `Phase.synSent`) and `TcpProtoSpec.demandedReply`:

* Unacceptable ACK (`SEG.ACK <= ISS` or `SEG.ACK > SND.NXT` in serial space):
  with RST, silently dropped (`RxAction.dropSilent`, `Reply.None`); without RST,
  answered with `<SEQ=SEG.ACK><CTL=RST>` (`RxAction.replyRst`, `Reply.Reset`).
* Acceptable ACK with RST: closes the connection (`RxAction.reset`, `State.Closed`).
* Acceptable ACK with SYN (no RST): enters `ESTABLISHED`, owes an ACK, and sets
  `send.window` to the unscaled `SEG.WND` per RFC 7323 §2.2 (`RxAction.process`).
* Unacknowledged SYN without RST (simultaneous open): enters `SYN-RECEIVED`,
  rewinds `send.next` to `send.iss`, owes `<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>`,
  and sets `send.window` to the unscaled `SEG.WND` (`RxAction.process`,
  `demandedReply = some .synAck`).
* All other segments (no SYN, or RST without ACK): silently dropped
  (`RxAction.dropSilent`, `Reply.None`).
* A SYN or SYN,ACK whose effective send MSS would be zero (the named rule of
  `TcpProtoSpec.noSendRoom`, RFC 9293 §3.7.1; with the path MSS above twelve,
  `hpath`, and Timestamps counted when our SYN carried them, `hours`) is
  answered with the reset of `arrive.reset_for` (`RxAction.replyRst`): a
  SYN,ACK with an acceptable ACK resets the connection (`State.Closed`,
  `TcpProtoSpec.synSentNoRoomAbort`, the cause of the abort that follows); a
  SYN without ACK leaves it as it was. The MSS and Timestamps options are
  those the decoder read (`hrep`, `hsg`). -/

private theorem lt32_iff (a b : UInt32) :
    TcpProtoSpec.lt32 a b = true ↔
      0 < (b.toNat + 4294967296 - a.toNat) % 4294967296 ∧
      (b.toNat + 4294967296 - a.toNat) % 4294967296 < 2147483648 := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hsub : (b - a).toNat = (b.toNat + 4294967296 - a.toNat) % 4294967296 := by
    rw [UInt32.toNat_sub]; omega
  rw [hsub]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

private theorem le32_iff (a b : UInt32) :
    TcpProtoSpec.le32 a b = true ↔
      (b.toNat + 4294967296 - a.toNat) % 4294967296 < 2147483648 := by
  unfold TcpProtoSpec.le32
  rw [Bool.or_eq_true, lt32_iff]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have heq : (a == b) = true ↔ a.toNat = b.toNat := by
    simp only [beq_iff_eq, UInt32.toNat_inj]
  rw [heq]
  omega

/-- In SYN-SENT (`SND.UNA = ISS`, `SND.NXT = ISS + 1`), the layer's lifted check
`ack ≤ ISS ∨ ack > ISS + 1` matches `rfc/tcp`'s serial check
`le32 SEG.ACK ISS ∨ lt32 (ISS + 1) SEG.ACK` across all 2^32 wire values. -/
theorem bad_ack_iff (iss ak : Nat) (hge : 4294967296 ≤ iss) (hak : ak < 4294967296) :
    (lifted iss ak ≤ iss ∨ iss + 1 < lifted iss ak) ↔
      (TcpProtoSpec.le32 (UInt32.ofNat ak) (UInt32.ofNat iss) = true ∨
       TcpProtoSpec.lt32 (UInt32.ofNat (iss + 1)) (UInt32.ofNat ak) = true) := by
  rw [le32_iff, lt32_iff]
  have h1 : (UInt32.ofNat ak).toNat = ak := UInt32.toNat_ofNat_of_lt' (by simpa using hak)
  have h2 : (UInt32.ofNat iss).toNat = iss % 4294967296 := by simp
  have h3 : (UInt32.ofNat (iss + 1)).toNat = (iss + 1) % 4294967296 := by simp
  rw [h1, h2, h3]
  unfold lifted dist
  split <;> omega

theorem reset_closes {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (hst : c.incarnation.state = .SynSent)
    (h : arrive.Conn.reset iR iM eR eM c = ok c') : c'.incarnation.state = .Closed := by
  simpa only [TcpLayerArrive.resetStateAfter, hst] using
    TcpLayerArrive.reset_state iR iM eR eM c c' h

theorem refresh_cold_mask_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.state = c.incarnation.state ∧ c'.incarnation.ack_owed = c.incarnation.ack_owed ∧ (c'.incarnation.recv, c'.early) = (c.incarnation.recv, c.early) := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM c c' h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem agree_preserves_send {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (mss : Option U16) (window_scale : Option U8) (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree iR iM eR eM c mss window_scale stamps sack_permitted shift = ok c') :
    c'.incarnation.send = c.incarnation.send ∧ (c'.incarnation.recv, c'.early) = (c.incarnation.recv, c.early) := by
  unfold arrive.Conn.agree at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [TcpLayerUser.syn_timestamp_offer_readback, bind_ok] at h
  obtain ⟨⟨_, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  have hp := refresh_cold_mask_preserves iR iM eR eM _ _ h
  exact ⟨hp.1, hp.2.2.2⟩

private theorem sample_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (echo : U32)
    (h : arrive.Conn.sample iR iM eR eM c echo = ok c') :
    c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.state = c.incarnation.state ∧ c'.incarnation.ack_owed = c.incarnation.ack_owed ∧ (c'.incarnation.recv, c'.early) = (c.incarnation.recv, c.early) := by
  unfold arrive.Conn.sample at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem sample_from_ack_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM c stamps ack = ok c') :
    c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.state = c.incarnation.state ∧ c'.incarnation.ack_owed = c.incarnation.ack_owed ∧ (c'.incarnation.recv, c'.early) = (c.incarnation.recv, c.early) := by
  unfold arrive.Conn.sample_from_ack at h
  obtain ⟨⟨s, on⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · unfold arrive.Conn.sample_karn at h
      split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte] at h
    cases hsg : stamps with
    | none => rw [hsg] at h; dsimp only at h; rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩
    | some p =>
      rcases p with ⟨_, echo⟩
      rw [hsg] at h; dsimp only at h
      simpa using sample_preserves iR iM eR eM _ c' echo h

private theorem set_retransmit_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (t : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM c t = ok c') :
    c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.state = c.incarnation.state ∧ c'.incarnation.ack_owed = c.incarnation.ack_owed ∧ (c'.incarnation.recv, c'.early) = (c.incarnation.recv, c.early) := by
  unfold conn.Conn.set_retransmit at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem arm_idle_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM c = ok c') :
    c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.state = c.incarnation.state ∧ c'.incarnation.ack_owed = c.incarnation.ack_owed ∧ (c'.incarnation.recv, c'.early) = (c.incarnation.recv, c.early) := by
  unfold alive.Conn.arm_idle at h
  cases hst : c.incarnation.state <;> rw [hst] at h <;> dsimp only at h <;>
  · obtain ⟨w, hw, h⟩ := bind_ok_inv h
    rw [← ok_inj hw] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem heard_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM c now = ok c') :
    c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.state = c.incarnation.state ∧ c'.incarnation.ack_owed = c.incarnation.ack_owed ∧ (c'.incarnation.recv, c'.early) = (c.incarnation.recv, c.early) := by
  unfold alive.Conn.heard at h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [TcpLayerAliveHeardOff.off_branch] at h; rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte] at h
    simpa using arm_idle_preserves iR iM eR eM _ c' h

theorem syn_acked_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (sg : arrive.Seg)
    (h : arrive.Conn.syn_acked iR iM eR eM c sg = ok c') :
    c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.state = c.incarnation.state ∧ c'.incarnation.ack_owed = c.incarnation.ack_owed ∧ (c'.incarnation.recv, c'.early) = (c.incarnation.recv, c.early) := by
  unfold arrive.Conn.syn_acked at h
  obtain ⟨t, _, h⟩ := bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨s1b, hs1b, h⟩ := bind_ok_inv h
  obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  have p1 := sample_from_ack_preserves iR iM eR eM _ s1 sg.stamps c.incarnation.send.una hs1
  have p1b := refresh_cold_mask_preserves iR iM eR eM _ s1b hs1b
  have p2 : s2.incarnation.send = s1b.incarnation.send ∧ s2.incarnation.state = s1b.incarnation.state ∧ s2.incarnation.ack_owed = s1b.incarnation.ack_owed ∧ (s2.incarnation.recv, s2.early) = (s1b.incarnation.recv, s1b.early) := by
    split at hs2
    · simpa using set_retransmit_preserves iR iM eR eM _ s2 _ hs2
    · obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
      obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
      simpa using set_retransmit_preserves iR iM eR eM _ s2 _ hs2
  have p3 : c'.incarnation.send = s2.incarnation.send ∧ c'.incarnation.state = s2.incarnation.state ∧ c'.incarnation.ack_owed = s2.incarnation.ack_owed ∧ (c'.incarnation.recv, c'.early) = (s2.incarnation.recv, s2.early) := by
    split at h
    · exact arm_idle_preserves iR iM eR eM s2 c' h
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨p3.1.trans (p2.1.trans (p1b.1.trans p1.1)),
    p3.2.1.trans (p2.2.1.trans (p1b.2.1.trans p1.2.1)),
    p3.2.2.1.trans (p2.2.2.1.trans (p1b.2.2.1.trans p1.2.2.1)),
    p3.2.2.2.trans (p2.2.2.2.trans (p1b.2.2.2.trans p1.2.2.2))⟩

private theorem note_urgent_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (sg : arrive.Seg) (base : U64)
    (h : arrive.Conn.note_urgent iR iM eR eM c sg base = ok c') :
    c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.state = c.incarnation.state ∧ c'.incarnation.ack_owed = c.incarnation.ack_owed ∧
    c'.incarnation.recv.next = c.incarnation.recv.next ∧ c'.early = c.early ∧ c'.incarnation.recv.fin = c.incarnation.recv.fin := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨r1, r2, r3, r4⟩ := refresh_cold_mask_preserves iR iM eR eM _ _ h
      obtain ⟨recvEq, earlyEq⟩ := Prod.mk.inj r4
      exact ⟨r1, r2, r3, by rw [recvEq], earlyEq, by rw [recvEq]⟩
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem offer_window_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : arrive.Conn.offer_window iR iM eR eM c = ok c') :
    c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.state = c.incarnation.state ∧ c'.incarnation.ack_owed = c.incarnation.ack_owed ∧
    c'.incarnation.recv.next = c.incarnation.recv.next ∧ c'.early = c.early ∧ c'.incarnation.recv.fin = c.incarnation.recv.fin := by
  unfold arrive.Conn.offer_window at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem text_taken_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (hack : c.incarnation.ack_owed = true)
    (h : arrive.Conn.text_taken iR iM eR eM c = ok c') :
    c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.state = c.incarnation.state ∧ c'.incarnation.ack_owed = true ∧
    c'.incarnation.recv.next = c.incarnation.recv.next ∧ c'.incarnation.recv.fin = c.incarnation.recv.fin := by
  unfold arrive.Conn.text_taken at h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · unfold arrive.Conn.text_taken_delayed at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        unfold conn.Conn.set_ack at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        rw [← ok_inj h]; exact ⟨rfl, rfl, hack, rfl, rfl⟩
      · rw [← ok_inj h]; exact ⟨rfl, rfl, hack, rfl, rfl⟩

private theorem arrive_fin_est_preserves {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (hst : c.incarnation.state = .Established) (hfin : c.incarnation.recv.fin = false)
    (h : arrive.Conn.arrive_fin iR iM eR eM c = ok c') :
    c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.state = .CloseWait ∧ c'.incarnation.ack_owed = true ∧
    c'.incarnation.recv.next.val = c.incarnation.recv.next.val + 1 := by
  unfold arrive.Conn.arrive_fin at h
  simp only [hfin, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have hiv : i.val = c.incarnation.recv.next.val + 1 := by
    have hadd := TcpLayerArrive.add_ok c.incarnation.recv.next 1#u64 i hi
    simpa using hadd
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨hs1_send, hs1_st, -, hs1_recv⟩ := refresh_cold_mask_preserves iR iM eR eM _ s1 hs1
  have hs1_est : s1.incarnation.state = .Established := hs1_st.trans hst
  rw [hs1_est] at h
  dsimp only at h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [← ok_inj h]
    exact ⟨hs1_send, rfl, rfl, by rw [(Prod.mk.inj hs1_recv).1]; exact hiv⟩
  · simp only [↓reduceIte] at h
    obtain ⟨ha1, ha2, ha3, ha4⟩ := arm_idle_preserves iR iM eR eM _ c' h
    exact ⟨ha1.trans hs1_send, ha2, ha3, by rw [(Prod.mk.inj ha4).1, (Prod.mk.inj hs1_recv).1]; exact hiv⟩

theorem arrive_text_syn_ack {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (sg : arrive.Seg) (bytes : Slice U8)
    (hst : c.incarnation.state = .Established) (hack : c.incarnation.ack_owed = true)
    (hearly : c.early.len = 0#usize) (hfin0 : c.incarnation.recv.fin = false)
    (hnext : c.incarnation.recv.next.val = seq.CYCLE.val + sg.seq.val + 1)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true)
    (hlt : sg.text.val < 4294967296)
    (h : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c') :
    c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.ack_owed = true ∧
    (c'.incarnation.state = .Established ∨
      ((TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧ c'.incarnation.state = .CloseWait)) ∧
    (c'.incarnation.state = .Established → c'.incarnation.recv.fin = false) := by
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hseq_lt : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hnext_lt : c.incarnation.recv.next.val < 2 ^ 62 := by omega
  unfold arrive.Conn.arrive_text at h
  rw [hst] at h
  simp only [bind_ok, uncurry_apply_pair] at h
  obtain ⟨pos, hpos, hposv⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next sg.seq hnext_lt)
  rw [hpos, bind_ok, has_syn, hsyn, bind_ok] at h
  simp only [lift, bind_ok] at h
  obtain ⟨tp, htp, h⟩ := bind_ok_inv h
  have hpos_val : pos.val = seq.CYCLE.val + sg.seq.val := by
    rw [hposv]; unfold lifted dist
    have hd : (sg.seq.val + 4294967296 - c.incarnation.recv.next.val % 4294967296) % 4294967296 = 4294967295 := by omega
    rw [hd]
    simp only [show ¬ (4294967295 < 2147483648) by omega, ↓reduceIte]
    omega
  have htp_eq : tp = c.incarnation.recv.next := by
    have hadd := TcpLayerArrive.add_ok pos (core.convert.num.FromU64Bool.from true) tp htp
    have h1v : (core.convert.num.FromU64Bool.from true).val = 1 := rfl
    exact UScalar.eq_of_val_eq (by omega)
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  have ps1 : s1.incarnation.send = c.incarnation.send ∧ s1.incarnation.state = .Established ∧ s1.incarnation.ack_owed = true ∧
      s1.incarnation.recv.next = c.incarnation.recv.next ∧ s1.early.len = 0#usize ∧ s1.incarnation.recv.fin = false := by
    split at hs1
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := note_urgent_preserves iR iM eR eM _ s1 sg _ hs1
      exact ⟨a1, a2, a3.trans hack, a4, by rw [a5]; exact hearly, a6.trans hfin0⟩
    · rw [← ok_inj hs1]; exact ⟨rfl, rfl, hack, rfl, hearly, hfin0⟩
  obtain ⟨⟨s2, whole⟩, hs2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have ps2 : s2.incarnation.send = c.incarnation.send ∧ s2.incarnation.state = .Established ∧ s2.incarnation.ack_owed = true ∧
      s2.incarnation.recv.next.val ≤ c.incarnation.recv.next.val + sg.text.val ∧ s2.incarnation.recv.fin = false := by
    split at hs2
    · rename_i htx
      simp only [Bool.true_and, decide_eq_true_eq] at htx
      obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
      split at hs2
      · obtain ⟨⟨whole1, self3⟩, htk, hs2⟩ := bind_ok_inv hs2
        simp only [uncurry_apply_pair] at hs2
        obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs2)
        subst e1 e2
        unfold arrive.Conn.take_text at htk
        have hngt : ¬ (tp > s1.incarnation.recv.next) := by
          rw [htp_eq, ps1.2.2.2.1]; exact Nat.lt_irrefl _
        simp only [hngt, ↓reduceIte] at htk
        obtain ⟨di, hdi, htk⟩ := bind_ok_inv htk
        have hdi0 : di = 0#u64 := by
          have ⟨_, hsub⟩ := TcpLayerArrive.sub_ok s1.incarnation.recv.next tp di hdi
          have h0 : (0#u64).val = 0 := rfl
          exact UScalar.eq_of_val_eq (by rw [htp_eq, ps1.2.2.2.1] at hsub; omega)
        subst hdi0
        simp only [lift, bind_ok] at htk
        have hnskip : ¬ (UScalar.cast .Usize 0#u64 >= sg.text) := by
          have h0 : (UScalar.cast .Usize 0#u64).val = 0 := by rw [UScalar.cast_val_eq]; rfl
          have hgt0 : 0 < sg.text.val := htx
          show ¬ (sg.text.val ≤ (UScalar.cast .Usize 0#u64).val); omega
        simp only [hnskip, ↓reduceIte] at htk
        obtain ⟨win, _, htk⟩ := bind_ok_inv htk
        obtain ⟨off, hoff, htk⟩ := bind_ok_inv htk
        have hoffv : off.val = sg.text.val := by
          have ⟨_, hsub⟩ := TcpLayerArrive.sub_ok sg.text (UScalar.cast .Usize 0#u64) off hoff
          have h0 : (UScalar.cast .Usize 0#u64).val = 0 := by rw [UScalar.cast_val_eq]; rfl
          omega
        obtain ⟨i2, hi2, htk⟩ := bind_ok_inv htk
        have hi2le : i2.val ≤ sg.text.val := by
          unfold seq.min64 at hi2
          split at hi2
          · rw [← ok_inj hi2, UScalar.cast_val_eq]; exact le_trans (Nat.mod_le _ _) (by omega)
          · rename_i hge; rw [← ok_inj hi2]
            have h1 : (UScalar.cast .U64 off).val = sg.text.val := by
              rw [UScalar.cast_val_eq, hoffv]
              have hbits : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := by decide
              exact Nat.mod_eq_of_lt (by omega)
            have : ¬ (UScalar.cast .U64 off).val < win.val := hge; omega
        obtain ⟨rm, _, htk⟩ := bind_ok_inv htk
        obtain ⟨i4, hi4, htk⟩ := bind_ok_inv htk
        have hi4le : i4.val ≤ sg.text.val := by
          unfold seq.min64 at hi4
          split at hi4
          · rw [← ok_inj hi4]; exact hi2le
          · rename_i hge; rw [← ok_inj hi4]
            have : ¬ i2.val < rm.val := hge; omega
        obtain ⟨fr, _, htk⟩ := bind_ok_inv htk
        obtain ⟨⟨s1a, taken⟩, hs1a, htk⟩ := bind_ok_inv htk
        simp only [uncurry_apply_pair, ps1.2.2.2.2.1, ↓reduceIte] at hs1a htk
        obtain ⟨i5, hi5, hs1a⟩ := bind_ok_inv hs1a
        obtain ⟨sl, hsl, hs1a⟩ := bind_ok_inv hs1a
        obtain ⟨⟨n, r⟩, hwr, hs1a⟩ := bind_ok_inv hs1a
        simp only [uncurry_apply_pair, lift, bind_ok] at hs1a
        obtain ⟨i7, hi7, hs1a⟩ := bind_ok_inv hs1a
        obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1a)
        subst e1 e2
        obtain ⟨s2', hs2', htk⟩ := bind_ok_inv htk
        obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj htk)
        subst e1 e2
        have hcnt_le : (UScalar.cast .Usize i4).val ≤ sg.text.val := by
          rw [UScalar.cast_val_eq]; exact le_trans (Nat.mod_le _ _) hi4le
        have hadd5 : i5.val = fr.val + (UScalar.cast .Usize i4).val :=
          TcpLayerArrive.add_ok fr (UScalar.cast .Usize i4) i5 hi5
        have hsl_len : sl.length = (UScalar.cast .Usize i4).val := by
          have ⟨hl, _, _⟩ := TcpLayerArrive.index_range_len bytes sl fr i5 hsl
          omega
        obtain ⟨st, -, hnv⟩ := TcpLayerArrive.ring_write_count iR iM s1.recv_buffer r sl n hwr
        have hnle : n.val ≤ sg.text.val := by
          rw [hnv]; split
          · omega
          · exact le_trans (Nat.min_le_left _ _) (by omega)
        have hi7v : i7.val ≤ c.incarnation.recv.next.val + sg.text.val := by
          have hadd := TcpLayerArrive.add_ok s1.incarnation.recv.next (UScalar.cast .U64 n) i7 hi7
          have hnc : (UScalar.cast .U64 n).val ≤ sg.text.val := by
            rw [UScalar.cast_val_eq]; exact le_trans (Nat.mod_le _ _) hnle
          rw [ps1.2.2.2.1] at hadd; omega
        obtain ⟨t1, t2, t3, t4, t5⟩ :=
          text_taken_preserves iR iM eR eM _ s2' (by simpa using ps1.2.2.1) hs2'
        exact ⟨t1.trans ps1.1, t2.trans ps1.2.1, t3, by rw [t4]; exact hi7v, t5.trans ps1.2.2.2.2.2⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs2)
        subst e1 e2
        exact ⟨ps1.1, ps1.2.1, ps1.2.2.1, by rw [ps1.2.2.2.1]; omega, ps1.2.2.2.2.2⟩
    · simp only [htp_eq, ps1.2.2.2.1, ↓reduceIte, bind_ok, uncurry_apply_pair] at hs2
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs2)
      subst e1 e2
      exact ⟨ps1.1, ps1.2.1, ps1.2.2.1, by rw [ps1.2.2.2.1]; omega, ps1.2.2.2.2.2⟩
  rw [TcpLayerArrive.has_fin, bind_ok] at h
  obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
  have ps3 : s3.incarnation.send = c.incarnation.send ∧ s3.incarnation.ack_owed = true ∧
      (s3.incarnation.state = .Established ∨
        ((TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧ s3.incarnation.state = .CloseWait)) ∧
      s3.incarnation.recv.next.val ≤ c.incarnation.recv.next.val + sg.text.val + 1 ∧
      (s3.incarnation.state = .Established → s3.incarnation.recv.fin = false) := by
    split at hs3
    · rename_i hfw
      have hfin_true : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true :=
        (Bool.and_eq_true _ _ |>.mp hfw).1
      split at hs3
      · obtain ⟨f1, f2, f3, f4⟩ := arrive_fin_est_preserves iR iM eR eM s2 s3 ps2.2.1 ps2.2.2.2.2 hs3
        exact ⟨f1.trans ps2.1, f3, Or.inr ⟨hfin_true, f2⟩, by omega,
          fun hE => by rw [f2] at hE; cases hE⟩
      · rw [← ok_inj hs3]
        exact ⟨ps2.1, rfl, Or.inl ps2.2.1, by dsimp only; omega, fun _ => ps2.2.2.2.2⟩
    · split at hs3
      · -- A FIN not taken in order: hold_fin preserves the sender and receive cursor.
        obtain ⟨_, -, hs3⟩ := bind_ok_inv hs3
        obtain ⟨_, _, _, _, rfl⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM _ _ _ hs3
        exact ⟨ps2.1, ps2.2.2.1, Or.inl ps2.2.1, by show s2.incarnation.recv.next.val ≤ _; omega,
          fun _ => ps2.2.2.2.2⟩
      · rw [← ok_inj hs3]
        exact ⟨ps2.1, ps2.2.2.1, Or.inl ps2.2.1, by omega, fun _ => ps2.2.2.2.2⟩
  have hlt_lim : ¬ (s3.incarnation.recv.next >= seq.LIMIT) := by
    have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
    show ¬ (seq.LIMIT.val ≤ s3.incarnation.recv.next.val); omega
  simp only [hlt_lim, ↓reduceIte] at h
  rw [← ok_inj h]
  exact ⟨ps3.1, ps3.2.1, ps3.2.2.1, ps3.2.2.2.2⟩

end TcpLayerSynSent
