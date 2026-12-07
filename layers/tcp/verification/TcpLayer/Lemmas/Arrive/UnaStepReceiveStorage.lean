import TcpSegment
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpProtoSpec.SackRecovery
import Pool
import RttProofs
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.EndLimitedCredit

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

theorem advance_una_cold_frame (x d : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (ece_block : Bool)
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps ece_block = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send = x.incarnation.send := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have clearFrame := clear_limited_receive_frame iR iM eR eM true x cleared clearRun
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  obtain ⟨sampleRecv, sampleState, sampleSend⟩ := sample_from_ack_frame iR iM eR eM _ _ _ _ hx1
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  dsimp only at h
  obtain ⟨ep, epRun, h⟩ := bind_ok_inv h
  have epFrame : ep.incarnation.recv = x1.incarnation.recv ∧ ep.incarnation.state = x1.incarnation.state ∧ ep.incarnation.send = x1.incarnation.send := by
    split at epRun
    · obtain ⟨_, rfl⟩ := ep_round_ack_result iR iM eR eM _ ep ack epRun
      exact ⟨rfl, rfl, rfl⟩
    · rw [← ok_inj epRun]
      exact ⟨rfl, rfl, rfl⟩
  have a1 := epFrame.1.trans (sampleRecv.trans clearFrame.1)
  have a2 := epFrame.2.1.trans (sampleState.trans clearFrame.2.1)
  have a3 := epFrame.2.2.trans (sampleSend.trans clearFrame.2.2.1)
  obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
  have h2 : x2.incarnation.recv = x.incarnation.recv ∧ x2.incarnation.state = x.incarnation.state ∧ x2.incarnation.send = x.incarnation.send := by
    split at hx2
    · split at hx2
      · split at hx2
        · obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          rw [← ok_inj hx2]; exact ⟨a1, a2, a3⟩
        · obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          obtain ⟨_, _, hx2⟩ := bind_ok_inv hx2
          obtain ⟨p1, p2, p3⟩ := recovery_acked_frame iR iM eR eM _ _ hx2
          exact ⟨p1.trans a1, p2.trans a2, p3.trans a3⟩
      · rw [← ok_inj hx2]; exact ⟨a1, a2, a3⟩
    · obtain ⟨x3, hx3, hx2⟩ := bind_ok_inv hx2
      have h3 : x3.incarnation.recv = x.incarnation.recv ∧ x3.incarnation.state = x.incarnation.state ∧ x3.incarnation.send = x.incarnation.send := by
        cases hca : ep.settings.algorithm <;> simp only [hca] at hx3
        · obtain ⟨_, _, hx3⟩ := bind_ok_inv hx3
          rw [← ok_inj hx3]; exact ⟨a1, a2, a3⟩
        · obtain ⟨b1, b2, b3⟩ := advance_una_cubic_frame iR iM eR eM _ _ _ _ _ hx3
          exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩
      split at hx2
      · obtain ⟨p1, p2, p3⟩ := recovery_acked_frame iR iM eR eM _ _ hx2
        exact ⟨p1.trans h3.1, p2.trans h3.2.1, p3.trans h3.2.2⟩
      · rw [← ok_inj hx2]; exact h3
  obtain ⟨finished, finishRun, h⟩ := bind_ok_inv h
  have finishFrame : finished.incarnation.recv = x2.incarnation.recv ∧
      finished.incarnation.state = x2.incarnation.state ∧
      finished.incarnation.send = x2.incarnation.send := by
    split at finishRun
    · obtain ⟨_, rfl, _⟩ := finish_fast_recovery_result iR iM eR eM _ _ ack finishRun
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, finishRun⟩ := bind_ok_inv finishRun
      rw [← ok_inj finishRun]
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨c1, c2, c3⟩ := refresh_cold_mask_frame iR iM eR eM _ _ h
  exact ⟨c1.trans (finishFrame.1.trans h2.1),
    c2.trans (finishFrame.2.1.trans h2.2.1), c3.trans (finishFrame.2.2.trans h2.2.2)⟩

theorem advance_una_inner_frame (x d : conn.Conn B E) (ack : U64)
    (stamps : Option (U32 × U32)) (ece_block : Bool)
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps ece_block = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = ack := by
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have hy1 : y.incarnation.recv = x.incarnation.recv ∧ y.incarnation.state = x.incarnation.state ∧ y.incarnation.send.una = ack := by
    split at hy
    · unfold arrive.Conn.left_handshake_edge at hy
      simp only [lift, bind_ok] at hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      rw [← ok_inj hy]; exact ⟨rfl, rfl, rfl⟩
    · rw [← ok_inj hy]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : x1.incarnation.recv = x.incarnation.recv ∧ x1.incarnation.state = x.incarnation.state ∧ x1.incarnation.send.una = ack := by
    split at hx1
    · obtain ⟨r1, r2, r3⟩ := advance_una_cold_frame iR iM eR eM _ _ _ _ _ _ _ hx1
      exact ⟨r1.trans hy1.1, r2.trans hy1.2.1, by rw [r3]; exact hy1.2.2⟩
    · obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
      obtain ⟨r1, r2, r3⟩ := sample_from_ack_frame iR iM eR eM _ _ _ _ hx2
      obtain ⟨⟨_, _⟩, _, hx1⟩ := bind_ok_inv hx1
      simp only [uncurry_apply_pair] at hx1
      split at hx1
      · obtain ⟨q1, q2, q3⟩ := recovery_ack_frame iR iM eR eM _ _ _ _ hx1
        exact ⟨q1.trans (r1.trans hy1.1), q2.trans (r2.trans hy1.2.1),
          by rw [q3]; show x2.incarnation.send.una = ack; rw [r3]; exact hy1.2.2⟩
      · obtain ⟨_, _, hx1⟩ := bind_ok_inv hx1
        rw [← ok_inj hx1]; exact ⟨r1.trans hy1.1, r2.trans hy1.2.1, by rw [r3]; exact hy1.2.2⟩
  split at h
  · split at h
    · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
      obtain ⟨r1, r2, r3⟩ := set_retransmit_frame iR iM eR eM _ _ _ hx2
      rw [← ok_inj h]
      exact ⟨by rw [r1]; exact h1.1, by rw [r2]; exact h1.2.1, by rw [r3]; exact h1.2.2⟩
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
          obtain ⟨r1, r2, r3⟩ := set_retransmit_frame iR iM eR eM _ _ _ hx2
          rw [← ok_inj h]
          exact ⟨by rw [r1]; exact h1.1, by rw [r2]; exact h1.2.1, by rw [r3]; exact h1.2.2⟩
        · rw [← ok_inj h]; exact h1
      · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
        obtain ⟨r1, r2, r3⟩ := set_retransmit_frame iR iM eR eM _ _ _ hx2
        rw [← ok_inj h]
        exact ⟨by rw [r1]; exact h1.1, by rw [r2]; exact h1.2.1, by rw [r3]; exact h1.2.2⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
    have h2 : x2.incarnation.recv = x.incarnation.recv ∧ x2.incarnation.state = x.incarnation.state ∧ x2.incarnation.send.una = ack := by
      split at hx2
      · obtain ⟨r1, r2, r3⟩ := set_retransmit_frame iR iM eR eM _ _ _ hx2
        exact ⟨by rw [r1]; exact h1.1, by rw [r2]; exact h1.2.1, by rw [r3]; exact h1.2.2⟩
      · split at hx2
        · split at hx2
          · obtain ⟨r1, r2, r3⟩ := set_retransmit_frame iR iM eR eM _ _ _ hx2
            exact ⟨by rw [r1]; exact h1.1, by rw [r2]; exact h1.2.1, by rw [r3]; exact h1.2.2⟩
          · split at hx2
            · obtain ⟨r1, r2, r3⟩ := set_retransmit_frame iR iM eR eM _ _ _ hx2
              exact ⟨by rw [r1]; exact h1.1, by rw [r2]; exact h1.2.1, by rw [r3]; exact h1.2.2⟩
            · rw [← ok_inj hx2]; exact h1
        · obtain ⟨r1, r2, r3⟩ := set_retransmit_frame iR iM eR eM _ _ _ hx2
          exact ⟨by rw [r1]; exact h1.1, by rw [r2]; exact h1.2.1, by rw [r3]; exact h1.2.2⟩
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> (rw [← ok_inj h]; exact h2)

private theorem duplicate_receive_frame (x d : conn.Conn B E) (window : U16)
    (ece_block new_sack : Bool)
    (h : arrive.Conn.duplicate iR iM eR eM x window ece_block new_sack = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = x.incarnation.send.una ∧
      ackReceiveStorage full d = ackReceiveStorage full x := by
  let frame := fun y : conn.Conn B E =>
    y.incarnation.recv = x.incarnation.recv ∧ y.incarnation.state = x.incarnation.state ∧ y.incarnation.send.una = x.incarnation.send.una ∧
      ackReceiveStorage full y = ackReceiveStorage full x
  unfold arrive.Conn.duplicate at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨first, firstRun, h⟩ := bind_ok_inv h
  have firstFrame : frame first := by
    split at firstRun
    · obtain ⟨_, rfl⟩ := ep_round_check_result iR iM eR eM _ first false firstRun
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj firstRun]
      exact ⟨rfl, rfl, rfl, rfl⟩
  split at h
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, _, hd, -⟩ := sack_recovery_changes iR iM eR eM _ d h
      rw [hd]
      exact firstFrame
    · rw [← ok_inj h]
      exact firstFrame
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨sc, _⟩, scRun, h⟩ := bind_ok_inv h
    have hsc : sc = first.incarnation.send_cold := by
      split at scRun
      · obtain ⟨_, _, scRun⟩ := bind_ok_inv scRun
        exact (Prod.mk.inj (ok_inj scRun)).1.symm
      · exact (Prod.mk.inj (ok_inj scRun)).1.symm
    subst hsc
    obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨credited, creditRun, h⟩ := bind_ok_inv h
    have creditFrame : frame credited := by
      split at creditRun
      · rewrite [conn.Conn.end_limited_credit_eq] at creditRun
        rw [← ok_inj creditRun]
        exact firstFrame
      · obtain ⟨⟨_, _⟩, _, creditRun⟩ := bind_ok_inv creditRun
        obtain ⟨_, _, creditRun⟩ := bind_ok_inv creditRun
        obtain ⟨⟨_, _⟩, _, creditRun⟩ := bind_ok_inv creditRun
        rw [← ok_inj creditRun]
        exact firstFrame
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨third, thirdRun, h⟩ := bind_ok_inv h
    have thirdFrame : frame third := by
      split at thirdRun
      · obtain ⟨cleared, clearedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have clearedFrame : frame cleared := by
          obtain ⟨hr, hs, hu, hf⟩ :=
            clear_limited_receive_frame iR iM eR eM full _ cleared clearedRun
          exact ⟨hr.trans creditFrame.1, hs.trans creditFrame.2.1,
            by rw [hu]; exact creditFrame.2.2.1, hf.trans creditFrame.2.2.2⟩
        obtain ⟨prepared, preparedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have preparedFrame : frame prepared := by
          split at preparedRun
          · rw [← ok_inj preparedRun]
            exact clearedFrame
          · obtain ⟨hr, hs, hu⟩ := init_recovery_budget_frame iR iM eR eM _ prepared _ _ _ preparedRun
            have hf := init_recovery_budget_ack_storage iR iM eR eM full _ prepared _ _ _ preparedRun
            exact ⟨hr.trans clearedFrame.1, hs.trans clearedFrame.2.1,
              hu.trans clearedFrame.2.2.1, hf.trans clearedFrame.2.2.2⟩
        obtain ⟨capped, cappedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have cappedFrame : frame capped := by
          split at cappedRun
          · rw [← ok_inj cappedRun]
            exact preparedFrame
          · obtain ⟨hr, hs, hu, hf⟩ :=
              cap_successive_loss_receive_frame iR iM eR eM full _ capped _ _ _ cappedRun
            exact ⟨hr.trans preparedFrame.1, hs.trans preparedFrame.2.1,
              by rw [hu]; exact preparedFrame.2.2.1, hf.trans preparedFrame.2.2.2⟩
        obtain ⟨eced, ecedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have ecedFrame : frame eced := by
          split at ecedRun
          · iterate 3 (obtain ⟨_, _, ecedRun⟩ := bind_ok_inv ecedRun)
            rw [← ok_inj ecedRun]
            exact cappedFrame
          · rw [← ok_inj ecedRun]
            exact cappedFrame
        obtain ⟨⟨_, _⟩, _, thirdRun⟩ := bind_ok_inv thirdRun
        obtain ⟨⟨send, _⟩, sendRun, thirdRun⟩ := bind_ok_inv thirdRun
        have sameSend : send = eced.send := by
          split at sendRun <;> exact (Prod.mk.inj (ok_inj sendRun)).1.symm
        subst send
        obtain ⟨mask, final⟩ := refresh_cold_mask_only_mask iR iM eR eM _ third thirdRun
        rw [final]
        exact ecedFrame
      · rw [← ok_inj thirdRun]
        exact creditFrame
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, _, hd, -⟩ := sack_recovery_changes iR iM eR eM _ d h
      rw [hd]
      exact thirdFrame
    · rw [← ok_inj h]
      exact thirdFrame

theorem duplicate_frame (x d : conn.Conn B E) (window : U16) (ece_block new_sack : Bool)
    (h : arrive.Conn.duplicate iR iM eR eM x window ece_block new_sack = ok d) :
    d.incarnation.recv = x.incarnation.recv ∧ d.incarnation.state = x.incarnation.state ∧ d.incarnation.send.una = x.incarnation.send.una := by
  obtain ⟨hr, hs, hu, _⟩ := duplicate_receive_frame iR iM eR eM true x d window ece_block new_sack h
  exact ⟨hr, hs, hu⟩

private theorem advance_una_inner_ack_storage (x d : conn.Conn B E) (ack : U64)
    (stamps : Option (U32 × U32)) (ece_block : Bool)
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps ece_block = ok d)
    (hfull : full = false → ack.val < x.incarnation.send.max.val) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, hfa', h⟩ := bind_ok_inv h
  have hfin : f = x.incarnation.send.fin := by
    cases hk : x.incarnation.send.fin <;> rw [hk] at hfa' <;>
      first
      | exact (Prod.mk.inj (ok_inj hfa')).1.symm
      | (obtain ⟨_, _, hfa'⟩ := bind_ok_inv hfa'; exact (Prod.mk.inj (ok_inj hfa')).1.symm)
  subst hfin
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have hy1 : ackReceiveStorage full y = ackReceiveStorage full x := by
    split at hy
    · unfold arrive.Conn.left_handshake_edge at hy
      simp only [lift, bind_ok] at hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      rw [← ok_inj hy]
    · rw [← ok_inj hy]
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : ackReceiveStorage full x1 = ackReceiveStorage full x := by
    split at hx1
    · exact (advance_una_cold_ack_storage iR iM eR eM full _ _ _ _ _ _ _ hx1).trans hy1
    · obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
      have r1 := sample_from_ack_ack_storage iR iM eR eM full _ _ _ _ hx2
      obtain ⟨⟨_, _⟩, _, hx1⟩ := bind_ok_inv hx1
      simp only [uncurry_apply_pair] at hx1
      split at hx1
      · exact (recovery_ack_ack_storage iR iM eR eM full _ _ _ _ hx1).trans (r1.trans hy1)
      · obtain ⟨_, _, hx1⟩ := bind_ok_inv hx1
        rw [← ok_inj hx1]; exact r1.trans hy1
  split at h
  · rename_i hge
    have hmax : x1.incarnation.send.max = x.incarnation.send.max :=
      congrArg (fun t => t.2.2.2.2.2.2.1) h1
    cases full
    · exfalso
      have hlt := hfull rfl
      rw [← hmax] at hlt
      scalar_tac
    split at h
    · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
      have r1 := set_retransmit_ack_storage iR iM eR eM true _ _ _ hx2
      rw [← ok_inj h]; exact r1.trans h1
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
          have r1 := set_retransmit_ack_storage iR iM eR eM true _ _ _ hx2
          rw [← ok_inj h]; exact r1.trans h1
        · rw [← ok_inj h]; exact h1
      · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
        have r1 := set_retransmit_ack_storage iR iM eR eM true _ _ _ hx2
        rw [← ok_inj h]; exact r1.trans h1
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
    have h2 : ackReceiveStorage full x2 = ackReceiveStorage full x := by
      split at hx2
      · exact (set_retransmit_ack_storage iR iM eR eM full _ _ _ hx2).trans h1
      · split at hx2
        · split at hx2
          · exact (set_retransmit_ack_storage iR iM eR eM full _ _ _ hx2).trans h1
          · split at hx2
            · exact (set_retransmit_ack_storage iR iM eR eM full _ _ _ hx2).trans h1
            · rw [← ok_inj hx2]; exact h1
        · exact (set_retransmit_ack_storage iR iM eR eM full _ _ _ hx2).trans h1
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> (rw [← ok_inj h]; exact h2)

private theorem duplicate_ack_storage (x d : conn.Conn B E) (window : U16) (ece_block new_sack : Bool)
    (h : arrive.Conn.duplicate iR iM eR eM x window ece_block new_sack = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x :=
  (duplicate_receive_frame iR iM eR eM full x d window ece_block new_sack h).2.2.2

end frames

section ackcheck
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
variable (full : Bool)

/-- The first step after a passed ACK check: SND.UNA moves, or a
duplicate is counted, or nothing. -/
theorem una_step_frame (x0 : conn.Conn B E) (sg : arrive.Seg) (p : U64) (c1 : Bool) (c2 : Bool → Bool) (bece new_sack : Bool)
    (y : conn.Conn B E)
    (h : (if c1 = true then
        arrive.Conn.advance_una_inner iR iM eR eM x0 p sg.stamps bece
      else do
        let b5 ← arrive.has sg.flags arrive.FIN
        if c2 b5 = true then arrive.Conn.duplicate iR iM eR eM x0 sg.window bece new_sack else ok x0) = ok y) :
    y.incarnation.recv = x0.incarnation.recv ∧ y.incarnation.state = x0.incarnation.state := by
  split at h
  · obtain ⟨a, b, -⟩ := advance_una_inner_frame iR iM eR eM _ _ _ _ _ h; exact ⟨a, b⟩
  · obtain ⟨b5, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨a, b, -⟩ := duplicate_frame iR iM eR eM _ _ _ _ _ h; exact ⟨a, b⟩
    · rw [← ok_inj h]; exact ⟨rfl, rfl⟩

/-- The tail every passed ACK check shares: the send window is updated,
the keep-alive's idle timer rearmed when it runs, then the state's own
steps. -/
theorem ack_tail_go (x0 : conn.Conn B E) (sg : arrive.Seg) (p u w : U64) (st : arrive.Step)
    (x1 : conn.Conn B E) (S1 : Result (conn.Conn B E))
    (hS1 : ∀ y, S1 = ok y → y.incarnation.recv = x0.incarnation.recv ∧
      (y.incarnation.state = .Established ∨ y.incarnation.state = .FinWait1 ∨ y.incarnation.state = .FinWait2))
    (c : conn.Conn B E → Bool)
    (h : (do
      let self1 ← S1
      let self2 ←
        if c self1 = true then do
          let i3 ← seq.lift_seq self1.incarnation.recv.next sg.seq
          arrive.Conn.take_window iR iM eR eM
            { self1 with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := sg.window } i3 u p w
        else ok { self1 with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := sg.window }
      let self3 ←
        if (self1.incarnation.send.window = 0#u64) || (self2.incarnation.send.window = 0#u64) then
          alive.Conn.zwp_acked iR iM eR eM self2
        else ok self2
      let b3 ← alive.Conn.idle_on iR iM eR eM self3
      let self4 ← if b3 = true then alive.Conn.arm_idle iR iM eR eM self3 else ok self3
      arrive.Conn.after_ack iR iM eR eM self4) = ok (st, x1)) :
    st = .Go ∧ x1.incarnation.recv = x0.incarnation.recv ∧
      (x1.incarnation.state = .Established ∨ x1.incarnation.state = .FinWait1 ∨ x1.incarnation.state = .FinWait2) := by
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  have f1 := hS1 y1 hy1
  obtain ⟨y2, hy2, h⟩ := bind_ok_inv h
  have f2 : y2.incarnation.recv = x0.incarnation.recv ∧
      (y2.incarnation.state = .Established ∨ y2.incarnation.state = .FinWait1 ∨ y2.incarnation.state = .FinWait2) := by
    split at hy2
    · obtain ⟨i3, -, hy2⟩ := bind_ok_inv hy2
      obtain ⟨a, b, -⟩ := take_window_frame iR iM eR eM _ _ _ _ _ _ hy2
      exact ⟨a.trans f1.1, by rw [b]; exact f1.2⟩
    · rw [← ok_inj hy2]; exact f1
  obtain ⟨y3, hy3, h⟩ := bind_ok_inv h
  have f3 : y3.incarnation.recv = x0.incarnation.recv ∧
      (y3.incarnation.state = .Established ∨ y3.incarnation.state = .FinWait1 ∨ y3.incarnation.state = .FinWait2) := by
    split at hy3
    · obtain ⟨a, b, -⟩ := zwp_acked_frame iR iM eR eM _ _ hy3
      exact ⟨a.trans f2.1, by rw [b]; exact f2.2⟩
    · rw [← ok_inj hy3]; exact f2
  obtain ⟨b3, -, h⟩ := bind_ok_inv h
  obtain ⟨y4, hy4, h⟩ := bind_ok_inv h
  have f4 : y4.incarnation.recv = x0.incarnation.recv ∧
      (y4.incarnation.state = .Established ∨ y4.incarnation.state = .FinWait1 ∨ y4.incarnation.state = .FinWait2) := by
    split at hy4
    · obtain ⟨a, b, -⟩ := arm_idle_frame iR iM eR eM _ _ hy4
      exact ⟨a.trans f3.1, by rw [b]; exact f3.2⟩
    · rw [← ok_inj hy4]; exact f3
  obtain ⟨g1, g2, g3⟩ := after_ack_go iR iM eR eM _ _ _ f4.2 h
  exact ⟨g1, g2.trans f4.1, g3⟩

theorem una_step_ack_storage (x0 : conn.Conn B E) (sg : arrive.Seg) (p : U64) (c1 : Bool) (c2 : Bool → Bool) (bece new_sack : Bool)
    (y : conn.Conn B E)
    (h : (if c1 = true then
        arrive.Conn.advance_una_inner iR iM eR eM x0 p sg.stamps bece
      else do
        let b5 ← arrive.has sg.flags arrive.FIN
        if c2 b5 = true then arrive.Conn.duplicate iR iM eR eM x0 sg.window bece new_sack else ok x0) = ok y)
    (hfull : full = false → c1 = true → p.val < x0.incarnation.send.max.val) :
    ackReceiveStorage full y = ackReceiveStorage full x0 := by
  split at h
  · rename_i hc1
    exact advance_una_inner_ack_storage iR iM eR eM full _ _ _ _ _ h (fun hf => hfull hf hc1)
  · obtain ⟨b5, -, h⟩ := bind_ok_inv h
    split at h
    · exact duplicate_ack_storage iR iM eR eM full _ _ _ _ _ h
    · rw [← ok_inj h]

/-- ACK advancement and duplicate handling leave receive storage in place. -/
theorem una_step_receive_storage (x : conn.Conn B E) (sg : arrive.Seg) (p : U64)
    (advancing : Bool) (duplicate : Bool → Bool) (ece newSack : Bool) (y : conn.Conn B E)
    (run : (if advancing then
        arrive.Conn.advance_una_inner iR iM eR eM x p sg.stamps ece
      else do
        let fin ← arrive.has sg.flags arrive.FIN
        if duplicate fin then arrive.Conn.duplicate iR iM eR eM x sg.window ece newSack else ok x) = ok y) :
    y.recv_buffer = x.recv_buffer ∧ y.early = x.early :=
  have e := Prod.mk.inj (Prod.mk.inj (una_step_ack_storage iR iM eR eM true x sg p advancing duplicate ece newSack y run
    (fun h => Bool.noConfusion h))).2
  ⟨e.1, (Prod.mk.inj e.2).1⟩

theorem ack_tail_ack_storage (x0 : conn.Conn B E) (sg : arrive.Seg) (p u w : U64) (st : arrive.Step)
    (x1 : conn.Conn B E) (S1 : Result (conn.Conn B E))
    (hS1 : ∀ y, S1 = ok y → ackReceiveStorage full y = ackReceiveStorage full x0 ∧
      (y.incarnation.state = .Established ∨ y.incarnation.state = .FinWait1 ∨ y.incarnation.state = .FinWait2))
    (c : conn.Conn B E → Bool)
    (h : (do
      let self1 ← S1
      let self2 ←
        if c self1 = true then do
          let i3 ← seq.lift_seq self1.incarnation.recv.next sg.seq
          arrive.Conn.take_window iR iM eR eM
            { self1 with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := sg.window } i3 u p w
        else ok { self1 with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := sg.window }
      let self3 ←
        if (self1.incarnation.send.window = 0#u64) || (self2.incarnation.send.window = 0#u64) then
          alive.Conn.zwp_acked iR iM eR eM self2
        else ok self2
      let b3 ← alive.Conn.idle_on iR iM eR eM self3
      let self4 ← if b3 = true then alive.Conn.arm_idle iR iM eR eM self3 else ok self3
      arrive.Conn.after_ack iR iM eR eM self4) = ok (st, x1)) :
    ackReceiveStorage full x1 = ackReceiveStorage full x0 := by
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  have f1 := hS1 y1 hy1
  obtain ⟨y2, hy2, h⟩ := bind_ok_inv h
  have f2 : ackReceiveStorage full y2 = ackReceiveStorage full x0 ∧
      (y2.incarnation.state = .Established ∨ y2.incarnation.state = .FinWait1 ∨ y2.incarnation.state = .FinWait2) := by
    split at hy2
    · obtain ⟨i3, -, hy2⟩ := bind_ok_inv hy2
      obtain ⟨-, b, -⟩ := take_window_frame iR iM eR eM _ _ _ _ _ _ hy2
      exact ⟨(take_window_ack_storage iR iM eR eM full _ _ _ _ _ _ hy2).trans f1.1, by rw [b]; exact f1.2⟩
    · rw [← ok_inj hy2]; exact f1
  obtain ⟨y3, hy3, h⟩ := bind_ok_inv h
  have f3 : ackReceiveStorage full y3 = ackReceiveStorage full x0 ∧
      (y3.incarnation.state = .Established ∨ y3.incarnation.state = .FinWait1 ∨ y3.incarnation.state = .FinWait2) := by
    split at hy3
    · obtain ⟨-, b, -⟩ := zwp_acked_frame iR iM eR eM _ _ hy3
      exact ⟨(zwp_acked_ack_storage iR iM eR eM full _ _ hy3).trans f2.1, by rw [b]; exact f2.2⟩
    · rw [← ok_inj hy3]; exact f2
  obtain ⟨b3, -, h⟩ := bind_ok_inv h
  obtain ⟨y4, hy4, h⟩ := bind_ok_inv h
  have f4 : ackReceiveStorage full y4 = ackReceiveStorage full x0 ∧
      (y4.incarnation.state = .Established ∨ y4.incarnation.state = .FinWait1 ∨ y4.incarnation.state = .FinWait2) := by
    split at hy4
    · obtain ⟨-, b, -⟩ := arm_idle_frame iR iM eR eM _ _ hy4
      exact ⟨(arm_idle_ack_storage iR iM eR eM full _ _ hy4).trans f3.1, by rw [b]; exact f3.2⟩
    · rw [← ok_inj hy4]; exact f3
  exact (after_ack_ack_storage iR iM eR eM full _ _ _ f4.2 h).trans f4.1

end ackcheck

section text
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What `join_early_held` does to RCV.NXT, the FIN and the state: RCV.NXT
moves over the early text it reaches (`Runs::reached`), and when it then
ends at a FIN kept ahead of it inside the window, the FIN is taken (RFC 9293
section 3.10.7.4, SHLD-31). -/
theorem join_early_held_val (y d : conn.Conn B E)
    (h : arrive.Conn.join_early_held iR iM eR eM y = ok d) :
    ∃ en : U64, (∃ r, assemble.Runs.reached eR eM y.early y.incarnation.recv.next = ok (en, r)) ∧
      d.incarnation.recv.edge = y.incarnation.recv.edge ∧
      (y.incarnation.state ≠ .SynReceived → d.incarnation.state ≠ .SynReceived) ∧
      (¬ (en = y.incarnation.recv_cold.early_fin ∧ en.val < y.incarnation.recv.edge.val) →
        d.incarnation.recv.next.val = max en.val y.incarnation.recv.next.val ∧ d.incarnation.recv.fin = y.incarnation.recv.fin ∧ d.incarnation.state = y.incarnation.state) ∧
      (en = y.incarnation.recv_cold.early_fin ∧ en.val < y.incarnation.recv.edge.val →
        d.incarnation.recv.next.val = max en.val y.incarnation.recv.next.val + (if y.incarnation.recv.fin then 0 else 1) ∧
          d.incarnation.recv.fin = true) := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨en, e⟩, he, h⟩ := bind_ok_inv h
  refine ⟨en, ⟨e, he⟩, ?_⟩
  simp only [uncurry_apply_pair] at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  have hs1f : s1.incarnation.recv.next.val = max en.val y.incarnation.recv.next.val ∧ s1.incarnation.recv.fin = y.incarnation.recv.fin ∧
      s1.incarnation.recv.edge = y.incarnation.recv.edge ∧ s1.incarnation.state = y.incarnation.state ∧ s1.incarnation.recv_cold = y.incarnation.recv_cold := by
    split at hs1
    · rename_i hgt
      have hlt : y.incarnation.recv.next.val < en.val := by scalar_tac
      obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
      obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
      obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
      obtain ⟨m, rfl⟩ := refresh_cold_mask_only_mask iR iM eR eM _ s1 hs1
      refine ⟨?_, rfl, rfl, rfl, rfl⟩
      change en.val = max en.val y.incarnation.recv.next.val
      omega
    · rename_i hgt
      have hle : ¬ y.incarnation.recv.next.val < en.val := by scalar_tac
      obtain rfl := ok_inj hs1
      refine ⟨?_, rfl, rfl, rfl, rfl⟩
      change y.incarnation.recv.next.val = max en.val y.incarnation.recv.next.val
      omega
  obtain ⟨n1, f1, e1, st1, rc1⟩ := hs1f
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [rc1, e1] at hc
    have hn := arrive_fin_next iR iM eR eM _ _ h
    have hf := arrive_fin_fin_edge iR iM eR eM _ _ h
    refine ⟨hf.2.trans e1, fun hs => hn.2 (by rw [st1]; exact hs),
      fun hno => absurd ⟨hc.1, hc.2⟩ hno, fun _ => ⟨?_, hf.1⟩⟩
    rw [hn.1, n1, f1]
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
    rw [rc1, e1] at hc
    obtain rfl := ok_inj h
    refine ⟨e1, fun hs => by rw [st1]; exact hs, fun _ => ⟨n1, f1, st1⟩, fun hk => ?_⟩
    exact absurd hk.2 (hc hk.1)

/-- RCV.NXT after the FIN check of `arrive_text`, from what `take_text` left
(`take_text_inorder`): one more for a FIN taken with the whole text, or for a
FIN kept ahead of RCV.NXT that RCV.NXT reached. -/
theorem inorder_next_after_take (x y1' y2 : conn.Conn B E) (fin wh : Bool) (en y : U64)
    (FH J : Prop) [Decidable FH] [Decidable J]
    (hFH : FH ↔ (fin && wh) = true ∧ y.val < x.incarnation.recv.edge.val)
    (he0 : FH → en = y)
    (k1 : y1'.incarnation.recv.next.val = max en.val y.val + (if J ∧ x.incarnation.recv.fin = false then 1 else 0))
    (k2 : ¬ J → y1'.incarnation.recv.fin = x.incarnation.recv.fin)
    (k2f : J → y1'.incarnation.recv.fin = true)
    (k2e : y1'.incarnation.recv.edge = x.incarnation.recv.edge)
    (hy2f : (((fin && wh) = false) ∧ (y2 = y1' ∨ ∃ mask rc tbl len, y2 = { y1' with incarnation.cold_mask := mask, incarnation.recv_cold := rc, early.rows := tbl, early.len := len })) ∨
        ((fin && wh) = true ∧
          ((arrive.Conn.arrive_fin iR iM eR eM y1' = ok y2 ∧
            (y1'.incarnation.recv.fin || decide (y1'.incarnation.recv.next < y1'.incarnation.recv.edge)) = true) ∨
           (y2 = { y1' with incarnation.ack_owed := true } ∧
            (y1'.incarnation.recv.fin || decide (y1'.incarnation.recv.next < y1'.incarnation.recv.edge)) = false)))) :
    y2.incarnation.recv.next.val = max en.val y.val + (if (FH ∨ J) ∧ x.incarnation.recv.fin = false then 1 else 0) := by
  by_cases hj : J
  · -- The kept FIN was taken in `join_early_held`; a FIN here finds it taken.
    have hnext : y2.incarnation.recv.next = y1'.incarnation.recv.next := by
      rcases hy2f with ⟨-, rfl | ⟨_, _, _, _, rfl⟩⟩ | ⟨-, ⟨hf2, -⟩ | ⟨rfl, -⟩⟩
      · rfl
      · rfl
      · have hn := (arrive_fin_next iR iM eR eM _ _ hf2).1
        rw [k2f hj] at hn
        exact UScalar.eq_of_val_eq (by simpa using hn)
      · rfl
    rw [hnext, k1]
    simp [hj]
  rcases hy2f with ⟨hc, hy⟩ | ⟨hc, ⟨hf2, hfw⟩ | ⟨rfl, hfw⟩⟩
  · have hnext : y2.incarnation.recv.next = y1'.incarnation.recv.next := by rcases hy with rfl | ⟨_, _, _, _, rfl⟩ <;> rfl
    have hnf : ¬ FH := fun hf => by rw [(hFH.mp hf).1] at hc; exact absurd hc (by decide)
    rw [hnext, k1]
    simp [hj, hnf]
  · have k1' : y1'.incarnation.recv.next.val = max en.val y.val := by rw [k1]; simp [hj]
    rw [(arrive_fin_next iR iM eR eM _ _ hf2).1, k1', k2 hj]
    cases hf : x.incarnation.recv.fin
    · rw [k2 hj, hf] at hfw
      simp only [Bool.false_or, decide_eq_true_eq] at hfw
      have hlt : y1'.incarnation.recv.next.val < y1'.incarnation.recv.edge.val := hfw
      rw [k1', k2e] at hlt
      have hfh : FH := hFH.mpr ⟨hc, by omega⟩
      simp [hfh]
    · simp
  · have k1' : y1'.incarnation.recv.next.val = max en.val y.val := by rw [k1]; simp [hj]
    show y1'.incarnation.recv.next.val = _
    rw [k1']
    cases hf : x.incarnation.recv.fin
    · rw [k2 hj, hf] at hfw
      simp only [Bool.false_or, decide_eq_false_iff_not, not_lt] at hfw
      have hge : y1'.incarnation.recv.edge.val ≤ y1'.incarnation.recv.next.val := hfw
      rw [k1', k2e] at hge
      have hnf : ¬ FH := by
        intro hf'
        have hen := he0 hf'
        rw [hen, max_self] at hge
        exact absurd (hFH.mp hf').2 (by omega)
      simp [hnf, hj]
    · simp

end text
end TcpLayerArrive
