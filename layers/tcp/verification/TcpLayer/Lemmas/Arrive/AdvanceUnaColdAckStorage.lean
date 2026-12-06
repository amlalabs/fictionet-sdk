import TcpSegment
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpProtoSpec.SackRecovery
import Pool
import RttProofs
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Effect.Alive.ZwpAcked
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerArrive

open TcpLayerAcceptable (lifted dist at_next in_win layerOk layerOk_eq and_low sub0_spec
  lift_seq_spec acceptable_spec ok_of_spec)

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

section frames

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
variable (full : Bool)

theorem refresh_cold_mask_frame (x d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  exact ⟨rfl, rfl, rfl⟩

theorem refresh_cold_mask_only_mask (c d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok d) :
    ∃ mask : U8, d = { c with incarnation.cold_mask := mask } := by
  exact TcpLayerTier1.refresh_cold_mask_result iR iM eR eM c d h

/-- Recovery first accounts for feedback to its round, repairs outstanding
data, and records the previous loss window upon exit. -/
theorem recovery_ack_steps (x d : conn.Conn B E) (acked ack : U64)
    (h : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) :
    ∃ epSent c d1,
      arrive.Conn.ep_round_ack iR iM eR eM x ack =
        ok { x with incarnation.send_cold := { x.incarnation.send_cold with ep_seg_sent := epSent } } ∧
      congestion.recovery_ack x.incarnation.congestion acked ack = ok c ∧
      arrive.Conn.recovery_acked iR iM eR eM
        { x with incarnation.congestion := c, incarnation.send_cold := { x.incarnation.send_cold with ep_seg_sent := epSent } } = ok d1 ∧
      (¬ x.incarnation.congestion.recover.val < ack.val → d = d1) ∧
      (x.incarnation.congestion.recover.val < ack.val →
        ∃ mask endEst,
          d = { d1 with
            incarnation.cold_mask := mask,
            incarnation.congestion := { d1.incarnation.congestion with round_end := d1.incarnation.send.max },
            incarnation.send_cold :=
              { d1.incarnation.send_cold with
                prev_loss_start := ack, prev_loss_end := endEst,
                sack_resent := 0#u64, ep_seg_budget := 0#u64, ep_seg_sent := 0#u64 } }) := by
  unfold arrive.Conn.recovery_ack at h
  obtain ⟨ep, hep, h⟩ := bind_ok_inv h
  obtain ⟨epSent, rfl⟩ := ep_round_ack_result iR iM eR eM x ep ack hep
  obtain ⟨c, hc, h⟩ := bind_ok_inv h
  obtain ⟨d1, hd1, h⟩ := bind_ok_inv h
  refine ⟨epSent, c, d1, hep, hc, hd1, ?_, ?_⟩
  · intro hle
    have hgt : ¬ (ack > x.incarnation.congestion.recover) := by intro hg; exact hle hg
    simp only [hgt, ↓reduceIte] at h
    exact (ok_inj h).symm
  · intro hlt
    have hgt : ack > x.incarnation.congestion.recover := hlt
    simp only [hgt, ↓reduceIte] at h
    obtain ⟨finished, hfinish, h⟩ := bind_ok_inv h
    obtain ⟨endEst, rfl, _⟩ := finish_fast_recovery_result iR iM eR eM d1 finished ack hfinish
    obtain ⟨m, hm⟩ := refresh_cold_mask_only_mask iR iM eR eM _ d h
    exact ⟨m, endEst, hm⟩

theorem recovery_ack_frame (x d : conn.Conn B E) (acked ack : U64)
    (h : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  obtain ⟨_, _, d1, _, _, hd1, hnp, hp⟩ := recovery_ack_steps iR iM eR eM x d acked ack h
  obtain ⟨p1, p2, p3⟩ := recovery_acked_frame iR iM eR eM _ d1 hd1
  by_cases hlt : x.incarnation.congestion.recover.val < ack.val
  · obtain ⟨_, _, hd⟩ := hp hlt
    rw [hd]; exact ⟨p1, p2, p3⟩
  · rw [hnp hlt]; exact ⟨p1, p2, p3⟩

theorem handle_ece_frame (x d : conn.Conn B E) (h : arrive.Conn.handle_ece iR iM eR eM x = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
      have h1 : x1.incarnation.recv = x.incarnation.recv ∧ x1.incarnation.state = x.incarnation.state ∧ x1.incarnation.send = x.incarnation.send := by
        split at hx1
        · obtain ⟨a1, a2, a3⟩ := set_retransmit_frame iR iM eR eM _ _ _ hx1
          exact ⟨a1, a2, a3⟩
        · rw [← ok_inj hx1]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      obtain ⟨b1, b2, b3⟩ := refresh_cold_mask_frame iR iM eR eM _ _ h
      exact ⟨b1.trans h1.1, b2.trans h1.2.1, b3.trans h1.2.2⟩
    · obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
      obtain ⟨a1, a2, a3⟩ := refresh_cold_mask_frame iR iM eR eM _ _ h
      exact ⟨a1, a2, a3⟩

/-- `ack_of_syn` keeps the receiving side; it moves SYN-RECEIVED to
ESTABLISHED or FIN-WAIT-1 and keeps every other state. -/
theorem ack_of_syn_frame (x d : conn.Conn B E) (q : U32) (w : U16) (a : U64)
    (h : arrive.Conn.ack_of_syn iR iM eR eM x q w a = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧
      (x.incarnation.state = .SynReceived → d.incarnation.state = .Established ∨ d.incarnation.state = .FinWait1) ∧
      (x.incarnation.state ≠ .SynReceived → d.incarnation.state = x.incarnation.state) := by
  unfold arrive.Conn.ack_of_syn at h
  obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s1, b1, s2⟩, h1, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨a1, a2, -⟩ := refresh_cold_mask_frame iR iM eR eM _ _ h
  refine ⟨a1, fun hsr => ?_, fun hsr => ?_⟩
  · rw [hsr] at hsb
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hsb)
    simp only [↓reduceIte] at h1
    obtain ⟨⟨f, b2⟩, -, h1⟩ := bind_ok_inv h1
    try simp only [uncurry_apply_pair] at h1
    obtain ⟨s3, hs3, h1⟩ := bind_ok_inv h1
    obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h1)
    rw [a2]
    split at hs3
    · exact Or.inl (ok_inj hs3).symm
    · exact Or.inr (ok_inj hs3).symm
  · have hb : s = x.incarnation.state ∧ b = false := by
      cases hx : x.incarnation.state <;> rw [hx] at hsb <;>
        first
        | exact absurd hx hsr
        | exact ⟨(Prod.mk.inj (ok_inj hsb)).1.symm, (Prod.mk.inj (ok_inj hsb)).2.symm⟩
    obtain ⟨rfl, rfl⟩ := hb
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h1)
    exact a2

theorem zwp_acked_frame (x d : conn.Conn B E) (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  cases (TcpEffect.zwp_acked_effect iR iM eR eM x d).mp h with
  | beforeSyn _ refresh =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ d refresh
    simp [TcpEffect.zwpAckedBeforeSyn]
  | afterSyn _ refresh =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ d refresh
    simp [TcpEffect.zwpAckedAfterSyn]

theorem note_urgent_frame (x d : conn.Conn B E) (sg : arrive.Seg) (base : U64)
    (h : arrive.Conn.note_urgent iR iM eR eM x sg base = ok d) :
    d.incarnation.recv.next = x.incarnation.recv.next ∧ d.incarnation.recv.edge = x.incarnation.recv.edge ∧ d.recv_buffer = x.recv_buffer ∧
      d.early = x.early ∧ d.incarnation.recv.fin = x.incarnation.recv.fin ∧ d.incarnation.state = x.incarnation.state := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, frame⟩ := refresh_cold_mask_only_mask iR iM eR eM _ _ h
      rw [frame]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem note_urgent_early_fin (x d : conn.Conn B E) (sg : arrive.Seg) (base : U64)
    (h : arrive.Conn.note_urgent iR iM eR eM x sg base = ok d) :
    d.incarnation.recv_cold.early_fin = x.incarnation.recv_cold.early_fin := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, rfl⟩ := refresh_cold_mask_only_mask iR iM eR eM _ d h
      rfl
    · rw [← ok_inj h]
  · rw [← ok_inj h]

/-- Taking an ACK's window (the update of section 3.10.7.4, or the shrink
that keeps the right edge) leaves the receiving side, the state and SND.UNA. -/
theorem take_window_frame (x d : conn.Conn B E) (p u a w : U64)
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = x.incarnation.send.una := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  obtain ⟨a1, a2, a3, _⟩ := update_window_scaled_frame iR iM eR eM _ _ _ _ _ hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨b1, b2, b3⟩ := zwp_acked_frame iR iM eR eM _ _ h
      exact ⟨b1.trans a1, b2.trans a2, by rw [b3]; exact a3⟩
    · rw [← ok_inj h]; exact ⟨a1, a2, a3⟩
  · rw [← ok_inj h]; exact ⟨a1, a2, a3⟩

theorem refresh_cold_mask_ack_storage (x d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  rfl

theorem recovery_ack_ack_storage (x d : conn.Conn B E) (acked ack : U64)
    (h : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  obtain ⟨_, _, d1, _, _, hd1, hnp, hp⟩ := recovery_ack_steps iR iM eR eM x d acked ack h
  have p1 := recovery_acked_ack_storage iR iM eR eM full _ d1 hd1
  by_cases hlt : x.incarnation.congestion.recover.val < ack.val
  · obtain ⟨_, _, hd⟩ := hp hlt
    rw [hd]; exact p1
  · rw [hnp hlt]; exact p1

theorem advance_una_cold_ack_storage (x d : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (ece_block : Bool)
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps ece_block = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have clearFin := (clear_limited_receive_frame iR iM eR eM full x cleared clearRun).2.2.2
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have sampleFin := sample_from_ack_ack_storage iR iM eR eM full _ _ _ _ hx1
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  dsimp only at h
  obtain ⟨ep, epRun, h⟩ := bind_ok_inv h
  have epFin : ackReceiveStorage full ep = ackReceiveStorage full x1 := by
    split at epRun
    · obtain ⟨_, rfl⟩ := ep_round_ack_result iR iM eR eM _ ep ack epRun
      rfl
    · rw [← ok_inj epRun]
  have a1 := epFin.trans (sampleFin.trans clearFin)
  obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
  have h2 : ackReceiveStorage full x2 = ackReceiveStorage full x := by
    split at hx2
    · split at hx2
      · split at hx2
        · obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          rw [← ok_inj hx2]; exact a1
        · obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          exact (recovery_acked_ack_storage iR iM eR eM full _ _ hx2).trans a1
      · rw [← ok_inj hx2]; exact a1
    · obtain ⟨x3, hx3, hx2⟩ := bind_ok_inv hx2
      have h3 : ackReceiveStorage full x3 = ackReceiveStorage full x := by
        cases hca : ep.settings.algorithm <;> simp only [hca] at hx3
        · obtain ⟨_, _, hx3⟩ := bind_ok_inv hx3
          rw [← ok_inj hx3]; exact a1
        · exact (advance_una_cubic_ack_storage iR iM eR eM full _ _ _ _ _ hx3).trans a1
      split at hx2
      · exact (recovery_acked_ack_storage iR iM eR eM full _ _ hx2).trans h3
      · rw [← ok_inj hx2]; exact h3
  obtain ⟨finished, finishRun, h⟩ := bind_ok_inv h
  have finishStorage : ackReceiveStorage full finished = ackReceiveStorage full x2 := by
    split at finishRun
    · obtain ⟨_, rfl, _⟩ := finish_fast_recovery_result iR iM eR eM _ _ ack finishRun
      rfl
    · obtain ⟨_, _, finishRun⟩ := bind_ok_inv finishRun
      rw [← ok_inj finishRun]
  exact (refresh_cold_mask_ack_storage iR iM eR eM full _ _ h).trans (finishStorage.trans h2)

theorem handle_ece_ack_storage (x d : conn.Conn B E) (h : arrive.Conn.handle_ece iR iM eR eM x = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · rw [← ok_inj h]
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
      have h1 : ackReceiveStorage full x1 = ackReceiveStorage full x := by
        split at hx1
        · exact (set_retransmit_ack_storage iR iM eR eM full _ _ _ hx1 :)
        · rw [← ok_inj hx1]
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      exact (refresh_cold_mask_ack_storage iR iM eR eM full _ _ h).trans h1
    · obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
      exact (refresh_cold_mask_ack_storage iR iM eR eM full _ _ h :)

theorem ack_of_syn_ack_storage (x d : conn.Conn B E) (q : U32) (w : U16) (a : U64)
    (h : arrive.Conn.ack_of_syn iR iM eR eM x q w a = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.ack_of_syn at h
  obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s1, b1, s2⟩, h1, h⟩ := bind_ok_inv h
  have hb1 : b1 = x.incarnation.send := by
    split at h1
    · obtain ⟨⟨f, b2⟩, hf, h1⟩ := bind_ok_inv h1
      try simp only [uncurry_apply_pair] at h1
      obtain ⟨s3, -, h1⟩ := bind_ok_inv h1
      have hf' : f = x.incarnation.send.fin := by
        cases hk : x.incarnation.send.fin <;> rw [hk] at hf <;>
          exact (Prod.mk.inj (ok_inj hf)).1.symm
      rw [← (Prod.mk.inj (Prod.mk.inj (ok_inj h1)).2).1, hf']
    · exact (Prod.mk.inj (Prod.mk.inj (ok_inj h1)).2).1.symm
  subst hb1
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  exact (refresh_cold_mask_ack_storage iR iM eR eM full _ _ h :)

theorem zwp_acked_ack_storage (x d : conn.Conn B E) (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  cases (TcpEffect.zwp_acked_effect iR iM eR eM x d).mp h with
  | beforeSyn _ refresh =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ d refresh
    simp [TcpEffect.zwpAckedBeforeSyn]
  | afterSyn _ refresh =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ d refresh
    simp [TcpEffect.zwpAckedAfterSyn]

theorem take_window_ack_storage (x d : conn.Conn B E) (p u a w : U64)
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have a1 := update_window_scaled_ack_storage iR iM eR eM full _ _ _ _ _ hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · exact (zwp_acked_ack_storage iR iM eR eM full _ _ h).trans a1
    · rw [← ok_inj h]; exact a1
  · rw [← ok_inj h]; exact a1

end frames

section ackcheck
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
variable (full : Bool)

/-! ## The ACK check of the translation -/

/-- An ACK outside `[SND.UNA - MAX.SND.WND, SND.NXT]` is dropped and answered
with an unthrottled ACK (RFC 9293 §3.10.7.4 fifth check / RFC 5961 §5.2). -/
theorem arrive_ack_drop (x : conn.Conn B E) (sg : arrive.Seg)
    (hU2 : x.incarnation.send.una.val < 2 ^ 62)
    (hout : ¬ (x.incarnation.send.una.val - x.incarnation.send.max_window.val ≤ lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)) :
    arrive.Conn.arrive_ack iR iM eR eM x sg =
      ok (.Drop, { x with incarnation.ack_owed := true }) := by
  unfold arrive.Conn.arrive_ack arrive.Conn.arrive_ack_with
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (lift_seq_spec x.incarnation.send.una sg.ack hU2)
  rw [hp, bind_ok]
  obtain ⟨lo, hlo, hlov⟩ := ok_of_spec (sub0_spec x.incarnation.send.una x.incarnation.send.max_window)
  have hcn : lo.val ≤ p.val → ¬ p.val ≤ x.incarnation.send.max.val := by
    rw [← hpv] at hout
    intro h1 h2; exact hout ⟨by omega, h2⟩
  have hc : (decide (p < lo) || decide (p > x.incarnation.send.max)) = true := by
    by_cases h1 : lo.val ≤ p.val
    · have h2 := hcn h1
      simp only [Bool.or_eq_true, decide_eq_true_eq]; right; scalar_tac
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; left; scalar_tac
  simp only [hlo, bind_ok, hc, ↓reduceIte]

/-- In SYN-RECEIVED an ACK inside `[SND.UNA - MAX.SND.WND, SND.UNA]` (i.e.
passing RFC 5961 §5.2 but not advancing past SND.UNA) is answered with
`<SEQ=SEG.ACK><CTL=RST>`. -/
theorem arrive_ack_reset (x : conn.Conn B E) (sg : arrive.Seg)
    (hU2 : x.incarnation.send.una.val < 2 ^ 62) (hst : x.incarnation.state = .SynReceived)
    (hin : x.incarnation.send.una.val - x.incarnation.send.max_window.val ≤ lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (hout : ¬ (x.incarnation.send.una.val < lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)) :
    arrive.Conn.arrive_ack iR iM eR eM x sg =
      ok (.Reset (.Reset sg.ack), x) := by
  unfold arrive.Conn.arrive_ack arrive.Conn.arrive_ack_with
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (lift_seq_spec x.incarnation.send.una sg.ack hU2)
  rw [hp, bind_ok]
  obtain ⟨lo, hlo, hlov⟩ := ok_of_spec (sub0_spec x.incarnation.send.una x.incarnation.send.max_window)
  rw [hlo, bind_ok]
  have hc : (decide (p < lo) || decide (p > x.incarnation.send.max)) = false := by
    rw [← hpv] at hin
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac
  have hn : ¬ (x.incarnation.send.una < p) := by
    rw [← hpv] at hin hout
    intro hlt; exact hout ⟨hlt, hin.2⟩
  have hle : p ≤ x.incarnation.send.una := by scalar_tac
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hst, bind_ok, uncurry_apply_pair, hle,
    decide_true, Bool.true_and]
  have frame : { x with incarnation.state := .SynReceived } = x := by
    rw [← hst]
  rw [frame]

theorem ingest_sack_ack_storage (x d : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (inspect b : Bool)
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM x sack len inspect = ok (b, d)) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.ingest_sack_blocks at h
  simp only [lift, bind_ok] at h
  obtain ⟨limit, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨s', _, _, _⟩, loop, h⟩ := bind_ok_inv h
  obtain rfl := ingest_sack_loop_send _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ limit.val (Nat.sub_le _ _) loop
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨mid, run, h⟩ := bind_ok_inv h
  have midStorage : ackReceiveStorage full mid = ackReceiveStorage full x := by
    split at run
    · obtain ⟨_, rfl⟩ := ep_round_check_result iR iM eR eM _ _ _ run
      rfl
    · rw [← ok_inj run]
  obtain ⟨_, refresh, h⟩ := bind_ok_inv h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
  exact (refresh_cold_mask_ack_storage iR iM eR eM full _ _ refresh).trans midStorage

end ackcheck

section text
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem arrive_fin_next (y d : conn.Conn B E) (h : arrive.Conn.arrive_fin iR iM eR eM y = ok d) :
    d.incarnation.recv.next.val = y.incarnation.recv.next.val + (if y.incarnation.recv.fin then 0 else 1) ∧
      (y.incarnation.state ≠ .SynReceived → d.incarnation.state ≠ .SynReceived) := by
  unfold arrive.Conn.arrive_fin at h
  split at h
  · rename_i hf
    obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
    have hs_eq : s = y.incarnation.state := by
      cases hst : y.incarnation.state <;> simp only [hst] at hsb <;> exact (Prod.mk.inj (ok_inj hsb)).1.symm
    subst hs_eq
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨d1, hd1, h⟩ := bind_ok_inv h
      obtain ⟨r1, r2⟩ := enter_time_wait_recv iR iM eR eM _ _ _ hd1
      rw [← ok_inj h]; simp only [hf, ↓reduceIte, Nat.add_zero]
      exact ⟨by rw [r1], fun _ => by rw [r2]; simp⟩
    · rw [← ok_inj h]; simp [hf]
  · rename_i hf
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv := add_ok _ _ _ hi
    obtain ⟨r_clr, -, h⟩ := bind_ok_inv h
    obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
    obtain ⟨rf_recv, rf_state, -⟩ := refresh_cold_mask_frame iR iM eR eM _ _ hself1
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    rw [rf_state] at h
    cases hst : y.incarnation.state <;> simp only [hst] at h
    all_goals first
      | (rw [← ok_inj h]; exact ⟨by simp only [rf_recv]; rw [hiv]; rfl, fun hn => by simp [rf_state, hst] at hn ⊢⟩)
      | (obtain ⟨r1, r2⟩ := enter_time_wait_recv iR iM eR eM _ _ _ h
         exact ⟨by rw [r1]; simp only [rf_recv]; rw [hiv]; rfl, fun _ => by rw [r2]; simp⟩)
      | (obtain ⟨b, _, h⟩ := bind_ok_inv h
         split at h
         · obtain ⟨r1, r2, -⟩ := arm_idle_frame iR iM eR eM _ d h
           exact ⟨by rw [r1]; simp only [rf_recv]; rw [hiv]; rfl, fun _ => by rw [r2]; simp⟩
         · rw [← ok_inj h]; exact ⟨by simp only [rf_recv]; rw [hiv]; rfl, fun _ => by simp⟩)
      | (obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
         simp only [uncurry_apply_pair] at h
         split at h
         · obtain ⟨r1, r2⟩ := enter_time_wait_recv iR iM eR eM _ _ _ h
           exact ⟨by rw [r1]; simp only [rf_recv]; rw [hiv]; rfl, fun _ => by rw [r2]; simp⟩
         · obtain ⟨b, _, h⟩ := bind_ok_inv h
           split at h
           · obtain ⟨r1, r2, -⟩ := arm_idle_frame iR iM eR eM _ d h
             exact ⟨by rw [r1]; simp only [rf_recv]; rw [hiv]; rfl, fun _ => by rw [r2]; simp⟩
           · rw [← ok_inj h]; exact ⟨by simp only [rf_recv]; rw [hiv]; rfl, fun _ => by simp⟩)

/-- `arrive_fin` leaves the FIN taken and the right window edge in place. -/
theorem arrive_fin_fin_edge (y d : conn.Conn B E)
    (h : arrive.Conn.arrive_fin iR iM eR eM y = ok d) :
    d.incarnation.recv.fin = true ∧ d.incarnation.recv.edge = y.incarnation.recv.edge := by
  unfold arrive.Conn.arrive_fin at h
  split at h
  · rename_i hf
    obtain ⟨⟨s, b⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨d1, hd1, h⟩ := bind_ok_inv h
      obtain ⟨r1, -⟩ := enter_time_wait_recv iR iM eR eM _ _ _ hd1
      rw [← ok_inj h]; exact ⟨by simp [r1, hf], by simp [r1]⟩
    · rw [← ok_inj h]; exact ⟨hf, rfl⟩
  · obtain ⟨i, -, h⟩ := bind_ok_inv h
    obtain ⟨r_clr, -, h⟩ := bind_ok_inv h
    obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
    obtain ⟨rf_recv, rf_state, -⟩ := refresh_cold_mask_frame iR iM eR eM _ _ hself1
    rw [rf_state] at h
    cases hst : y.incarnation.state <;> simp only [hst] at h
    all_goals first
      | (rw [← ok_inj h]; exact ⟨by simp [rf_recv], by simp [rf_recv]⟩)
      | (obtain ⟨r1, -⟩ := enter_time_wait_recv iR iM eR eM _ _ _ h
         rw [r1]; exact ⟨by simp [rf_recv], by simp [rf_recv]⟩)
      | (obtain ⟨b, _, h⟩ := bind_ok_inv h
         split at h
         · obtain ⟨r1, -, -⟩ := arm_idle_frame iR iM eR eM _ d h
           rw [r1]; exact ⟨by simp [rf_recv], by simp [rf_recv]⟩
         · rw [← ok_inj h]; exact ⟨by simp [rf_recv], by simp [rf_recv]⟩)
      | (obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
         simp only [uncurry_apply_pair] at h
         split at h
         · obtain ⟨r1, -⟩ := enter_time_wait_recv iR iM eR eM _ _ _ h
           rw [r1]; exact ⟨by simp [rf_recv], by simp [rf_recv]⟩
         · obtain ⟨b, _, h⟩ := bind_ok_inv h
           split at h
           · obtain ⟨r1, -, -⟩ := arm_idle_frame iR iM eR eM _ d h
             rw [r1]; exact ⟨by simp [rf_recv], by simp [rf_recv]⟩
           · rw [← ok_inj h]; exact ⟨by simp [rf_recv], by simp [rf_recv]⟩)

/-- `arrive_fin` owes an ACK of the FIN. -/
theorem arrive_fin_ack_owed (y d : conn.Conn B E)
    (h : arrive.Conn.arrive_fin iR iM eR eM y = ok d) : d.incarnation.ack_owed = true := by
  unfold arrive.Conn.arrive_fin at h
  split at h
  · obtain ⟨⟨s, b⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨d1, -, h⟩ := bind_ok_inv h
      rw [← ok_inj h]
    · rw [← ok_inj h]
  · obtain ⟨i, -, h⟩ := bind_ok_inv h
    obtain ⟨r_clr, -, h⟩ := bind_ok_inv h
    obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
    obtain ⟨rf_recv, rf_state, -⟩ := refresh_cold_mask_frame iR iM eR eM _ _ hself1
    rw [rf_state] at h
    cases hst : y.incarnation.state <;> simp only [hst] at h
    all_goals first
      | (rw [← ok_inj h])
      | (rw [enter_time_wait_ack_owed iR iM eR eM _ _ _ h])
      | (obtain ⟨b, _, h⟩ := bind_ok_inv h
         split at h
         · rw [arm_idle_ack_owed iR iM eR eM _ d h]
         · rw [← ok_inj h])
      | (obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
         simp only [uncurry_apply_pair] at h
         split at h
         · rw [enter_time_wait_ack_owed iR iM eR eM _ _ _ h]
         · obtain ⟨b, _, h⟩ := bind_ok_inv h
           split at h
           · rw [arm_idle_ack_owed iR iM eR eM _ d h]
           · rw [← ok_inj h])

theorem reset_next (y d : conn.Conn B E) (hns : y.incarnation.state ≠ .SynReceived)
    (h : arrive.Conn.reset iR iM eR eM y = ok d) :
    d.incarnation.recv.next = y.incarnation.recv.next := by
  unfold arrive.Conn.reset at h
  obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
  have hsb' : s = y.incarnation.state ∧ b = false := by
    cases hst : y.incarnation.state <;> simp only [hst] at hsb hns
    all_goals first | contradiction | (have e := Prod.mk.inj (ok_inj hsb); exact ⟨e.1.symm, e.2.symm⟩)
  obtain ⟨rfl, rfl⟩ := hsb'
  simp only [uncurry_apply_pair, TcpLayerTier1.reopen_has_saved_eq, bind_ok, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  have hb1f : b1 = false := by
    cases hst : y.incarnation.state <;> simp only [hst] at hb1 hns
    all_goals first | contradiction | exact (ok_inj hb1).symm
  subst hb1f
  obtain ⟨⟨o, b2⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨d1, hd1, h⟩ := bind_ok_inv h
  obtain ⟨d2, hd2, h⟩ := bind_ok_inv h
  obtain ⟨r1, -, -⟩ := refresh_cold_mask_frame iR iM eR eM _ _ hd2
  rw [← ok_inj h]
  simp only
  rw [r1]
  iterate 2 (obtain ⟨_, _, hd1⟩ := bind_ok_inv hd1)
  obtain ⟨d0, hd0, hd1⟩ := bind_ok_inv hd1
  iterate 4 (obtain ⟨_, _, hd1⟩ := bind_ok_inv hd1)
  rw [← ok_inj hd1]
  unfold arrive.Conn.close_row at hd0
  obtain ⟨_, _, hd0⟩ := bind_ok_inv hd0
  simp only [lift, bind_ok] at hd0
  obtain ⟨⟨_, _⟩, _, hd0⟩ := bind_ok_inv hd0
  rw [← ok_inj hd0]

end text

section resets
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- RFC 9293 section 3.10.7.4, TIME-WAIT: the peer's FIN again (in
TIME-WAIT, FIN and no SYN, the FIN already taken, the segment's FIN just
before RCV.NXT) restarts the 2 MSL timer; anything else leaves the row as
it is. -/
theorem time_wait_again_eq (y d : conn.Conn B E) (flags : U8) (seq : U32) (text : Usize)
    (hB2 : y.incarnation.recv.next.val < 2 ^ 62)
    (h : arrive.Conn.time_wait_again iR iM eR eM y flags seq text = ok d) :
    ((y.incarnation.state = .TimeWait ∧ (TcpProtoSpec.Flags.ofNat flags.val).fin = true ∧
        (TcpProtoSpec.Flags.ofNat flags.val).syn = false ∧ y.incarnation.recv.fin = true ∧
        lifted y.incarnation.recv.next.val seq.val + text.val + 1 = y.incarnation.recv.next.val) →
      conn.Conn.enter_time_wait iR iM eR eM y y.now = ok d) ∧
    (¬ (y.incarnation.state = .TimeWait ∧ (TcpProtoSpec.Flags.ofNat flags.val).fin = true ∧
        (TcpProtoSpec.Flags.ofNat flags.val).syn = false ∧ y.incarnation.recv.fin = true ∧
        lifted y.incarnation.recv.next.val seq.val + text.val + 1 = y.incarnation.recv.next.val) →
      d = y) := by
  unfold arrive.Conn.time_wait_again at h
  obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
  rw [has_fin] at hb1
  rw [has_syn] at hb2
  obtain rfl := ok_inj hb1
  obtain rfl := ok_inj hb2
  by_cases hT : y.incarnation.state = .TimeWait
  · rw [hT] at hsb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsb)
    split at h
    · rename_i hc
      have hc' : (TcpProtoSpec.Flags.ofNat flags.val).fin = true ∧
          (TcpProtoSpec.Flags.ofNat flags.val).syn = false ∧ y.incarnation.recv.fin = true := by
        simpa using hc
      obtain ⟨c2, c3, c4⟩ := hc'
      obtain ⟨p, hp, hpv⟩ := ok_of_spec (lift_seq_spec y.incarnation.recv.next seq hB2)
      obtain ⟨i, hi, h⟩ := bind_ok_inv h
      rw [hp] at hi
      obtain rfl := ok_inj hi
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      obtain ⟨fa, hfa, h⟩ := bind_ok_inv h
      obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
      have hi1v : i1.val = text.val := by
        simp only [lift] at hi1
        rw [← ok_inj hi1]; exact cast_usize_u64 _
      have hfav := add_ok _ _ _ hfa
      have hi2v := add_ok _ _ _ hi2
      have one : (1#u64 : U64).val = 1 := rfl
      split at h
      · rename_i he
        have hev : i2.val = y.incarnation.recv.next.val := by rw [he]
        refine ⟨fun _ => ?_, fun hn => absurd ⟨hT, c2, c3, c4, by omega⟩ hn⟩
        rw [← hT] at h
        exact h
      · rename_i he
        have hev : i2.val ≠ y.incarnation.recv.next.val := fun e => he (UScalar.eq_of_val_eq e)
        refine ⟨fun hx => absurd (by have := hx.2.2.2.2; omega) hev, fun _ => ?_⟩
        rw [← hT] at h
        exact (ok_inj h).symm
    · rename_i hc
      refine ⟨fun hx => absurd (by simp [hx.2.1, hx.2.2.1, hx.2.2.2.1]) hc, fun _ => ?_⟩
      rw [← hT] at h
      exact (ok_inj h).symm
  · have hsb' : s = y.incarnation.state ∧ b = false := by
      cases hst : y.incarnation.state <;> simp only [hst] at hsb hT <;>
        first
          | contradiction
          | (obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hsb); exact ⟨e1.symm, e2.symm⟩)
    obtain ⟨rfl, rfl⟩ := hsb'
    refine ⟨fun hx => absurd hx.1 hT, fun _ => ?_⟩
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    exact (ok_inj h).symm

end resets

/-- The crossing mark completes; a change requires an awaited crossing, the
peer's original sequence, and an acknowledgment of sent sequence space. -/
theorem crossing_arrived_run {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (sg : arrive.Seg)
    (issBound : c.incarnation.send.iss.val < 2 ^ 62) :
    ∃ out, arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c sg = ok out ∧
      (out = c ∨ c.incarnation.state = .SynReceived ∧ c.incarnation.send_cold.crossing = .Awaited ∧
        seq.wire c.incarnation.recv.irs = ok sg.seq ∧
        ∃ ack, seq.lift_seq c.incarnation.send.iss sg.ack = ok ack ∧
          c.incarnation.send.iss < ack ∧ ack ≤ c.incarnation.send.max ∧
          out = { c with incarnation.send_cold := { c.incarnation.send_cold with crossing := .Arrived } }) := by
  by_cases state : c.incarnation.state = .SynReceived
  · by_cases pending : c.incarnation.send_cold.crossing = .Awaited
    · obtain ⟨irs, wire, _⟩ := wire_val c.incarnation.recv.irs
      by_cases peer : sg.seq = irs
      · subst irs
        obtain ⟨ack, liftedAck, _⟩ := ok_of_spec (lift_seq_spec c.incarnation.send.iss sg.ack issBound)
        by_cases low : ack ≤ c.incarnation.send.iss
        · refine ⟨c, ?_, Or.inl rfl⟩
          unfold arrive.Conn.crossing_syn_ack_arrived
          simp only [state, pending, wire, liftedAck, low,
            bind_ok, uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          rw [← state, ← pending]
        · by_cases high : c.incarnation.send.max < ack
          · refine ⟨c, ?_, Or.inl rfl⟩
            unfold arrive.Conn.crossing_syn_ack_arrived
            simp only [state, pending, wire, liftedAck,
              low, high, bind_ok, uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            rw [← state, ← pending]
          · have cover : c.incarnation.send.iss < ack ∧ ack ≤ c.incarnation.send.max :=
              ⟨lt_of_not_ge low, le_of_not_gt high⟩
            exact ⟨_, crossing_arrived_result iR iM eR eM c sg ack state pending wire liftedAck cover,
              Or.inr ⟨state, pending, wire, ack, liftedAck, cover.1, cover.2, rfl⟩⟩
      · refine ⟨c, ?_, Or.inl rfl⟩
        have different : (sg.seq != irs) = true := bne_iff_ne.mpr peer
        unfold arrive.Conn.crossing_syn_ack_arrived
        simp only [state, pending, wire, different,
          bind_ok, uncurry_apply_pair, ↓reduceIte]
        rw [← state, ← pending]
    · exact ⟨c, crossing_arrived_inactive iR iM eR eM c sg (Or.inr pending), Or.inl rfl⟩
  · exact ⟨c, crossing_arrived_inactive iR iM eR eM c sg (Or.inl state), Or.inl rfl⟩

#print axioms crossing_arrived_run
end TcpLayerArrive
