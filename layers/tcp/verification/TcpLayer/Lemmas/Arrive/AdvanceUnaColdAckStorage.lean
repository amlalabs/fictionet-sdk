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
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Effect.Arrive.AdvanceUnaCold
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Effect.Arrive.Reset
import TcpLayer.Effect.Conn.InvalidAckPaced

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
                sack_resent := 0#u64, ep_seg_budget := 0#u64, ep_seg_sent := 0#u64,
                sack_dups := 0#u8 } }) := by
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

theorem recovery_ack_storage_frame (x d : conn.Conn B E) (acked ack : U64)
    (h : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) :
    AckStorageFrame full x d := by
  obtain ⟨epSent, c, d1, _, _, hd1, hnp, hp⟩ := recovery_ack_steps iR iM eR eM x d acked ack h
  have actual := recovery_acked_storage_frame iR iM eR eM full
    { x with incarnation.congestion := c, incarnation.send_cold.ep_seg_sent := epSent } d1 hd1
  have kept : AckStorageFrame full x d1 := actual
  by_cases hlt : x.incarnation.congestion.recover.val < ack.val
  · obtain ⟨_, _, hd⟩ := hp hlt
    rw [hd]
    exact kept
  · rwa [hnp hlt]

theorem recovery_ack_frame (x d : conn.Conn B E) (acked ack : U64)
    (h : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  have frame := recovery_ack_storage_frame iR iM eR eM true x d acked ack h
  exact ⟨frame.recv, frame.state, frame.send⟩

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
    ackReceiveStorage full d = ackReceiveStorage full x :=
  (recovery_ack_storage_frame iR iM eR eM full x d acked ack h).receiveStorage

/-- The cold ACK path preserves storage across each congestion outcome. -/
theorem advance_una_cold_storage_frame (x d : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (eceBlock : Bool)
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps eceBlock = ok d) :
    AckStorageFrame full x d := by
  have sampleFrame {cleared sampled : conn.Conn B E} {sacked : assemble.Runs E}
      (clear : conn.Conn.clear_limited_transmit iR iM eR eM x = ok cleared)
      (sample : arrive.Conn.sample_from_ack iR iM eR eM
        (TcpEffect.advanceUnaColdPreSample cleared ack sacked) stamps ack = ok sampled) :
      AckStorageFrame full x sampled := by
    have beforeSample : AckStorageFrame full x (TcpEffect.advanceUnaColdPreSample cleared ack sacked) :=
      show AckStorageFrame full x cleared from clear_limited_storage_frame iR iM eR eM full x cleared clear
    exact beforeSample.trans (sample_from_ack_storage_frame iR iM eR eM full _ sampled stamps ack sample)
  have epFrame {a b : conn.Conn B E} (ep : arrive.Conn.ep_round_ack iR iM eR eM a ack = ok b) :
      AckStorageFrame full a b := by
    obtain ⟨_, rfl⟩ := ep_round_ack_result iR iM eR eM a b ack ep
    exact AckStorageFrame.refl a
  have finishFrame {a b : conn.Conn B E} (run : arrive.Conn.finish_fast_recovery iR iM eR eM a ack = ok b) :
      AckStorageFrame full a b := by
    obtain ⟨_, rfl, _⟩ := finish_fast_recovery_result iR iM eR eM a b ack run
    exact AckStorageFrame.refl a
  have refreshFrame {a b : conn.Conn B E} (run : conn.Conn.refresh_cold_mask iR iM eR eM a = ok b) :
      AckStorageFrame full a b := by
    obtain ⟨_, rfl⟩ := refresh_cold_mask_only_mask iR iM eR eM a b run
    exact AckStorageFrame.refl a
  have ccFrame {a b : conn.Conn B E} (run : TcpEffect.AdvanceUnaColdPlainCc iR iM eR eM a una ack acked b) :
      AckStorageFrame full a b := by
    cases run with
    | reno => exact AckStorageFrame.refl a
    | cubic _ cubic => exact advance_una_cubic_storage_frame iR iM eR eM full _ _ _ _ _ cubic
  have clearLossFrame (row : conn.Conn B E) :
      AckStorageFrame full row (TcpEffect.advanceUnaColdClearPrevLoss row ack) := by
    unfold TcpEffect.advanceUnaColdClearPrevLoss
    split <;> exact AckStorageFrame.refl row
  match (TcpEffect.advance_una_cold_effect iR iM eR eM x una ack acked stamps eceBlock d).mp h with
  | .ece_fast_exit (self3 := epRow) (clear_ok := clear) (sample_ok := sample)
      (ep_ok := ep) (finish_ok := finish) (refresh_ok := refresh) .. =>
    have beforeFinish : AckStorageFrame full x (TcpEffect.advanceUnaColdEceFastExit epRow) :=
      (sampleFrame clear sample).trans (show AckStorageFrame full _ epRow from epFrame ep)
    exact (beforeFinish.trans (finishFrame finish)).trans (refreshFrame refresh)
  | .ece_fast_stay (self3 := epRow) (c := congestion) (clear_ok := clear) (sample_ok := sample)
      (ep_ok := ep) (acked_ok := ackedRun) (refresh_ok := refresh) .. =>
    have beforeRecovery : AckStorageFrame full x (TcpEffect.advanceUnaColdEceFastStayRow epRow congestion) :=
      (sampleFrame clear sample).trans (show AckStorageFrame full _ epRow from epFrame ep)
    exact (beforeRecovery.trans (recovery_acked_storage_frame iR iM eR eM full _ _ ackedRun)).trans
      (refreshFrame refresh)
  | .ece_not_fast (self2 := sampled) (clear_ok := clear) (sample_ok := sample)
      (refresh_ok := refresh) .. =>
    have beforeClear : AckStorageFrame full x (TcpEffect.advanceUnaColdEceNotFast sampled) :=
      show AckStorageFrame full x sampled from sampleFrame clear sample
    exact (beforeClear.trans (clearLossFrame (TcpEffect.advanceUnaColdEceNotFast sampled))).trans
      (refreshFrame refresh)
  | .plain_fast (self4 := recovered) (self5 := afterTail) (clear_ok := clear) (sample_ok := sample)
      (ep_ok := ep) (cc_step := cc) (acked_ok := ackedRun) (tail := tail) (refresh_ok := refresh) .. =>
    have tailFrame : AckStorageFrame full recovered afterTail := by
      cases tail with
      | finish _ finish => exact finishFrame finish
      | stay => exact AckStorageFrame.refl recovered
    have beforeRecovery := ((sampleFrame clear sample).trans (epFrame ep)).trans (ccFrame cc)
    have recoveredFrame := beforeRecovery.trans
      (recovery_acked_storage_frame iR iM eR eM full _ recovered ackedRun)
    exact (recoveredFrame.trans tailFrame).trans (refreshFrame refresh)
  | .plain_not_fast (self4 := afterCc) (clear_ok := clear) (sample_ok := sample)
      (cc_step := cc) (refresh_ok := refresh) .. =>
    have afterCcFrame := (sampleFrame clear sample).trans (ccFrame cc)
    exact (afterCcFrame.trans (clearLossFrame afterCc)).trans (refreshFrame refresh)

theorem advance_una_cold_receive_frame (x d : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (eceBlock : Bool)
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps eceBlock = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧
      d.incarnation.send = x.incarnation.send ∧ ackReceiveStorage full d = ackReceiveStorage full x := by
  have frame := advance_una_cold_storage_frame iR iM eR eM full x d una ack acked stamps eceBlock h
  exact ⟨frame.recv, frame.state, frame.send, frame.receiveStorage⟩

theorem advance_una_cold_ack_storage (x d : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (eceBlock : Bool)
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps eceBlock = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x :=
  (advance_una_cold_storage_frame iR iM eR eM full x d una ack acked stamps eceBlock h).receiveStorage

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

/-- An ACK outside `[ackLow, SND.NXT]` is dropped and answered with an ACK
unless paced by `invalid_ack_paced` (RFC 9293 §3.10.7.4 fifth check / RFC 5961 §5.2). -/
theorem arrive_ack_drop (x : conn.Conn B E) (sg : arrive.Seg)
    (hU2 : x.incarnation.send.una.val < 2 ^ 62)
    (hout : ¬ (TcpEffect.ackLow x ≤ lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)) :
    arrive.Conn.arrive_ack_with iR iM eR eM x sg
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 =
      ok (.Drop, TcpEffect.dropBadAckRow x sg) := by
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (lift_seq_spec x.incarnation.send.una sg.ack hU2)
  exact (TcpEffect.arrive_ack_with_effect iR iM eR eM _ _ _ _ _).mpr
    (.drop hp (fun inside => hout ⟨by rw [← hpv]; exact inside.low, by rw [← hpv]; exact inside.high⟩))

/-- In SYN-RECEIVED an ACK inside `[ackLow, SND.UNA]` (i.e. passing RFC 5961 §5.2 but not
advancing past SND.UNA) is answered with `<SEQ=SEG.ACK><CTL=RST>`. -/
theorem arrive_ack_reset (x : conn.Conn B E) (sg : arrive.Seg)
    (hU2 : x.incarnation.send.una.val < 2 ^ 62) (hst : x.incarnation.state = .SynReceived)
    (hin : TcpEffect.ackLow x ≤ lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)
    (hout : ¬ (x.incarnation.send.una.val < lifted x.incarnation.send.una.val sg.ack.val ∧
      lifted x.incarnation.send.una.val sg.ack.val ≤ x.incarnation.send.max.val)) :
    arrive.Conn.arrive_ack_with iR iM eR eM x sg
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 =
      ok (.Reset (.Reset sg.ack), x) := by
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (lift_seq_spec x.incarnation.send.una sg.ack hU2)
  rw [← hpv] at hin hout
  exact (TcpEffect.arrive_ack_with_effect iR iM eR eM _ _ _ _ _).mpr
    (.reset hp ⟨hin.1, hin.2⟩ hst (by
      by_contra hlt; exact hout ⟨Nat.lt_of_not_le hlt, hin.2⟩))

theorem ingest_sack_ack_storage (x d : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (inspect : Bool) (newUna : U64) (b : Bool)
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM x sack len inspect newUna = ok (b, d)) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.ingest_sack_blocks at h
  simp only [lift, bind_ok] at h
  obtain ⟨limit, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨s', _, _, _⟩, loop, h⟩ := bind_ok_inv h
  obtain rfl := ingest_sack_loop_send _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ limit.val (Nat.sub_le _ _) loop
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
  obtain ⟨_, x, _, _, _, closeRow, -, -, -, refresh, rfl⟩ :=
    TcpLayerReset.reset_closes iR iM eR eM ((TcpLayerReset.reset_effect iR iM eR eM y d).mp h) hns
  obtain ⟨recv, -, -⟩ := refresh_cold_mask_frame iR iM eR eM _ _ refresh
  rw [TcpLayerTopCloseSpec.close_row_spec iR iM eR eM] at closeRow
  obtain rfl := ok_inj closeRow
  show x.incarnation.recv.next = _
  rw [recv]
  rfl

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
