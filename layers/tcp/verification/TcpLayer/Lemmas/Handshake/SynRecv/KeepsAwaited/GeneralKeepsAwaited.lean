import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Handshake.SynRecv.Awaited
import TcpLayer.Lemmas.Handshake.SynRecv.KeepsAwaited.AdvanceUnaColdKc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerTopHandshakeSynRecvKeepsAwaited

section ack
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem advance_una_inner_kc (x d : conn.Conn B E) (ack : U64)
    (stamps : Option (U32 × U32)) (ece_block : Bool)
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps ece_block = ok d) :
    Kc d = Kc x := by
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
  have hy1 : Kc y = Kc x := by
    split at hy
    · unfold arrive.Conn.left_handshake_edge at hy
      simp only [lift, bind_ok] at hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      rw [← ok_inj hy]
    · rw [← ok_inj hy]
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : Kc x1 = Kc x := by
    split at hx1
    · exact (advance_una_cold_kc iR iM eR eM _ _ _ _ _ _ _ hx1).trans hy1
    · obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
      have r1 := sample_from_ack_kc iR iM eR eM _ _ _ _ hx2
      obtain ⟨⟨_, _⟩, _, hx1⟩ := bind_ok_inv hx1
      simp only [uncurry_apply_pair] at hx1
      split at hx1
      · exact (recovery_ack_kc iR iM eR eM _ _ _ _ hx1).trans (r1.trans hy1)
      · obtain ⟨_, _, hx1⟩ := bind_ok_inv hx1
        rw [← ok_inj hx1]; exact r1.trans hy1
  split at h
  · split at h
    · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
      have r1 := set_retransmit_kc iR iM eR eM _ _ _ hx2
      rw [← ok_inj h]; exact r1.trans h1
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
          have r1 := set_retransmit_kc iR iM eR eM _ _ _ hx2
          rw [← ok_inj h]; exact r1.trans h1
        · rw [← ok_inj h]; exact h1
      · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
        have r1 := set_retransmit_kc iR iM eR eM _ _ _ hx2
        rw [← ok_inj h]; exact r1.trans h1
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
    have h2 : Kc x2 = Kc x := by
      split at hx2
      · exact (set_retransmit_kc iR iM eR eM _ _ _ hx2).trans h1
      · split at hx2
        · split at hx2
          · exact (set_retransmit_kc iR iM eR eM _ _ _ hx2).trans h1
          · split at hx2
            · exact (set_retransmit_kc iR iM eR eM _ _ _ hx2).trans h1
            · rw [← ok_inj hx2]; exact h1
        · exact (set_retransmit_kc iR iM eR eM _ _ _ hx2).trans h1
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> (rw [← ok_inj h]; exact h2)

theorem duplicate_kc (x d : conn.Conn B E) (window : U16) (ece_block new_sack : Bool)
    (h : arrive.Conn.duplicate iR iM eR eM x window ece_block new_sack = ok d) : Kc d = Kc x := by
  unfold arrive.Conn.duplicate at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨first, firstRun, h⟩ := bind_ok_inv h
  have firstFrame : Kc first = Kc x := by
    split at firstRun
    · obtain ⟨_, rfl⟩ := TcpLayerArrive.ep_round_check_result iR iM eR eM _ first false firstRun
      rfl
    · rw [← ok_inj firstRun]
  split at h
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, _, hd, -⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM _ d h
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
    have creditFrame : Kc credited = Kc x := by
      split at creditRun
      · unfold conn.Conn.end_limited_credit at creditRun
        rw [← ok_inj creditRun]
        exact firstFrame
      · obtain ⟨⟨_, _⟩, _, creditRun⟩ := bind_ok_inv creditRun
        obtain ⟨_, _, creditRun⟩ := bind_ok_inv creditRun
        obtain ⟨⟨_, _⟩, _, creditRun⟩ := bind_ok_inv creditRun
        rw [← ok_inj creditRun]
        exact firstFrame
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨third, thirdRun, h⟩ := bind_ok_inv h
    have thirdFrame : Kc third = Kc x := by
      split at thirdRun
      · obtain ⟨cleared, clearedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have clearedFrame : Kc cleared = Kc x :=
          (clear_limited_kc iR iM eR eM _ cleared clearedRun).trans creditFrame
        obtain ⟨prepared, preparedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have preparedFrame : Kc prepared = Kc x := by
          split at preparedRun
          · rw [← ok_inj preparedRun]
            exact clearedFrame
          · exact (init_recovery_budget_kc iR iM eR eM _ prepared _ _ _ preparedRun).trans clearedFrame
        obtain ⟨capped, cappedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have cappedFrame : Kc capped = Kc x := by
          split at cappedRun
          · rw [← ok_inj cappedRun]
            exact preparedFrame
          · exact (cap_successive_loss_kc iR iM eR eM _ capped _ _ _ cappedRun).trans preparedFrame
        obtain ⟨eced, ecedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have ecedFrame : Kc eced = Kc x := by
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
        obtain ⟨mask, final⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ third thirdRun
        rw [final]
        exact ecedFrame
      · rw [← ok_inj thirdRun]
        exact creditFrame
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, _, hd, -⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM _ d h
      rw [hd]
      exact thirdFrame
    · rw [← ok_inj h]
      exact thirdFrame

theorem una_step_kc (x0 : conn.Conn B E) (sg : arrive.Seg) (p : U64) (c1 : Bool) (c2 : Bool → Bool)
    (bece new_sack : Bool) (y : conn.Conn B E)
    (h : (if c1 = true then
        arrive.Conn.advance_una_inner iR iM eR eM x0 p sg.stamps bece
      else do
        let b5 ← arrive.has sg.flags arrive.FIN
        if c2 b5 = true then arrive.Conn.duplicate iR iM eR eM x0 sg.window bece new_sack else ok x0) = ok y) :
    Kc y = Kc x0 := by
  split at h
  · exact advance_una_inner_kc iR iM eR eM _ _ _ _ _ h
  · obtain ⟨b5, -, h⟩ := bind_ok_inv h
    split at h
    · exact duplicate_kc iR iM eR eM _ _ _ _ _ h
    · rw [← ok_inj h]

/-- `accept_ack` keeps the marker, and a state outside SYN-RECEIVED stays outside it. -/
theorem accept_ack_keeps (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8) (ack : U64)
    (st : arrive.Step)
    (h : arrive.Conn.accept_ack iR iM eR eM x seg sack len ack = ok (st, d)) : Keeps x d := by
  unfold arrive.Conn.accept_ack at h
  simp only [lift, bind_ok] at h
  iterate 2 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨⟨s, _⟩, hs, h⟩ := bind_ok_inv h
  have hseq : s = x.incarnation.state := by
    cases hx : x.incarnation.state <;> simp only [hx] at hs <;> exact (Prod.mk.inj (ok_inj hs)).1.symm
  subst hseq
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨rfl, fun hne => hne⟩
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨recorded, learned⟩, recordedRun, h⟩ := bind_ok_inv h
    have recordedStorage : Kc recorded = Kc x := by
      split at recordedRun
      · obtain ⟨⟨_, _⟩, ingestRun, recordedRun⟩ := bind_ok_inv recordedRun
        simp only [uncurry_apply_pair] at recordedRun
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj recordedRun)
        exact (ingest_sack_kc iR iM eR eM _ _ _ _ _ _ ingestRun :)
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj recordedRun)
        rfl
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨eceRow, eceRun, h⟩ := bind_ok_inv h
    have eceStorage : Kc eceRow = Kc x := by
      split at eceRun
      · exact (handle_ece_kc iR iM eR eM _ _ eceRun).trans recordedStorage
      · rw [← ok_inj eceRun]; exact recordedStorage
    obtain ⟨advanced, advanceRun, h⟩ := bind_ok_inv h
    have advanceStorage : Kc advanced = Kc x :=
      (una_step_kc iR iM eR eM eceRow seg ack _ _ _ learned advanced advanceRun).trans eceStorage
    obtain ⟨entered, enterRun, h⟩ := bind_ok_inv h
    have enterStorage : Kc entered = Kc x := by
      split at enterRun
      · split at enterRun
        · split at enterRun
          · exact (enter_sack_kc iR iM eR eM _ _ _ enterRun).trans advanceStorage
          · rw [← ok_inj enterRun]; exact advanceStorage
        · rw [← ok_inj enterRun]; exact advanceStorage
      · rw [← ok_inj enterRun]; exact advanceStorage
    obtain ⟨window, windowRun, h⟩ := bind_ok_inv h
    have windowStorage : Kc window = Kc x := by
      split at windowRun
      · obtain ⟨_, _, windowRun⟩ := bind_ok_inv windowRun
        exact (take_window_kc iR iM eR eM _ _ _ _ _ _ windowRun).trans enterStorage
      · rw [← ok_inj windowRun]; exact enterStorage
    obtain ⟨probe, probeRun, h⟩ := bind_ok_inv h
    have probeStorage : Kc probe = Kc x := by
      split at probeRun
      · exact (zwp_acked_kc iR iM eR eM _ _ probeRun).trans windowStorage
      · rw [← ok_inj probeRun]; exact windowStorage
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨idle, idleRun, h⟩ := bind_ok_inv h
    have idleStorage : Kc idle = Kc x := by
      split at idleRun
      · exact (arm_idle_kc iR iM eR eM _ _ idleRun).trans probeStorage
      · rw [← ok_inj idleRun]; exact probeStorage
    exact (Keeps.of_kc idleStorage).trans (after_ack_keeps iR iM eR eM _ _ _ h)

/-- **The ACK check keeps the marker**, and a `Go` leaves the row outside SYN-RECEIVED:
there SEG.ACK at or below SND.UNA is answered with a reset, and one above it takes
`ack_of_syn` (RFC 9293 section 3.10.7.4, fifth check). -/
theorem arrive_ack_with_keeps (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8) (st : arrive.Step)
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack len = ok (st, d)) :
    d.incarnation.send_cold.crossing = x.incarnation.send_cold.crossing ∧
      (st = .Go → d.incarnation.state ≠ .SynReceived) := by
  unfold arrive.Conn.arrive_ack_with at h
  obtain ⟨ack, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨rfl, fun hg => arrive.Step.noConfusion hg⟩
  · obtain ⟨⟨s, sr⟩, hssr, h⟩ := bind_ok_inv h
    have hs : s = x.incarnation.state ∧ (sr = true ↔ x.incarnation.state = .SynReceived) := by
      cases hx : x.incarnation.state <;> simp only [hx] at hssr <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hssr) <;> simp
    obtain ⟨rfl, hsr⟩ := hs
    try simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨rfl, fun hg => arrive.Step.noConfusion hg⟩
    · rename_i hn
      obtain ⟨self1, h1, h⟩ := bind_ok_inv h
      have k1 : self1.incarnation.send_cold.crossing = x.incarnation.send_cold.crossing ∧
          self1.incarnation.state ≠ .SynReceived := by
        split at h1
        · obtain ⟨c1, c2, _⟩ := ack_of_syn_moves iR iM eR eM _ _ _ _ _ h1
          exact ⟨c1, c2⟩
        · rename_i hn2
          rw [← ok_inj h1]
          refine ⟨rfl, fun hsrx => ?_⟩
          have hsrt : sr = true := hsr.mpr hsrx
          simp only [hsrt, Bool.true_and, Bool.true_or, decide_eq_true_eq] at hn hn2
          rw [TcpLayerArrive.uscalar_le_iff] at hn
          rw [TcpLayerArrive.uscalar_lt_iff] at hn2
          omega
      have k2 := accept_ack_keeps iR iM eR eM _ _ _ _ _ _ _ h
      exact ⟨k2.1.trans k1.1, fun _ => k2.2 k1.2⟩

end ack

section text
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem hold_early_kc (c c' : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (pos : U64)
    (h : arrive.Conn.hold_early iR iM eR eM c at_ text bytes pos = ok c') : Kc c' = Kc c := by
  unfold arrive.Conn.hold_early at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · rw [← ok_inj h]
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨o, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases o with
      | none => rw [← ok_inj h]
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        have h1 := record_sack_recent_kc iR iM eR eM _ c1 _ _ hc1
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
        rw [hm]; exact h1
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      have h1 := write_uncovered_kc iR iM eR eM _ c1 _ _ hc1
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨inserted, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases inserted with
      | none =>
        dsimp only at h
        obtain ⟨snapshot, snapshotRun, h⟩ := bind_ok_inv h
        obtain ⟨c2, evict, snapshotRun⟩ := bind_ok_inv snapshotRun
        have h2 := evict_highest_run_kc iR iM eR eM _ c2 evict
        obtain ⟨⟨added, _⟩, -, snapshotRun⟩ := bind_ok_inv snapshotRun
        simp only [uncurry_apply_pair] at snapshotRun
        rw [← ok_inj snapshotRun] at h
        cases added with
        | none => rw [← ok_inj h]; exact h2.trans h1
        | some idx =>
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
          have h3 := record_sack_recent_kc iR iM eR eM _ c3 _ _ hc3
          obtain ⟨_, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
          rw [hm]
          exact h3.trans (h2.trans h1)
      | some idx =>
        simp only [bind_ok, uncurry_apply_pair] at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        have h2 := record_sack_recent_kc iR iM eR eM _ c2 _ _ hc2
        obtain ⟨_, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
        rw [hm]; exact h2.trans h1

theorem join_early_held_keeps (c c' : conn.Conn B E)
    (h : arrive.Conn.join_early_held iR iM eR eM c = ok c') : Keeps c c' := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have e1 : Kc c1 = Kc c := by
    split at hc1
    · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
      simp only [lift, bind_ok] at hc1
      obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
      obtain ⟨_, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ hc1
      rw [hm]
    · rw [← ok_inj hc1]
  split at h
  · exact (Keeps.of_kc e1).trans (arrive_fin_keeps iR iM eR eM _ c' h)
  · rw [← ok_inj h]; exact Keeps.of_kc e1

theorem take_text_keeps (c c' : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos : U64)
    (w : Bool) (h : arrive.Conn.take_text iR iM eR eM c seg bytes pos = ok (w, c')) : Keeps c c' := by
  unfold arrive.Conn.take_text at h
  split at h
  · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    have h1 := hold_early_kc iR iM eR eM _ c1 _ _ _ _ hc1
    rw [← (Prod.mk.inj (ok_inj h)).2]; exact Keeps.of_kc h1
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]; exact Keeps.of_kc rfl
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨c1, _⟩, hc1, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have h1 : Keeps c c1 := by
        split at hc1
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨_, _⟩, -, hc1⟩ := bind_ok_inv hc1
          simp only [uncurry_apply_pair, lift, bind_ok] at hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact Keeps.of_kc rfl
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c2, hc2, hc1⟩ := bind_ok_inv hc1
          have h2 := write_uncovered_kc iR iM eR eM _ c2 _ _ hc2
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c3, hc3, hc1⟩ := bind_ok_inv hc1
          have h3 : Keeps c2 c3 := by
            split at hc3
            · rw [← ok_inj hc3]; exact Keeps.of_kc rfl
            · exact (join_early_held_keeps iR iM eR eM _ c3 hc3 :)
          rw [← (Prod.mk.inj (ok_inj hc1)).1]
          exact (Keeps.of_kc h2).trans h3
      obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
      have h2 := text_taken_kc iR iM eR eM _ c2 hc2
      rw [← (Prod.mk.inj (ok_inj h)).2]
      exact h1.trans (Keeps.of_kc h2)

/-- The text step keeps the crossing marker and cannot enter SYN-RECEIVED
from a row already outside it. -/
theorem arrive_text_keeps (c c' : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hne : c.incarnation.state ≠ .SynReceived)
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c') :
    Keeps c c' := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨s, _⟩, hst, h⟩ := bind_ok_inv h
  have hs : s = c.incarnation.state := by
    cases hx : c.incarnation.state <;> simp only [hx] at hst <;> exact (Prod.mk.inj (ok_inj hst)).1.symm
  subst hs
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have h1 : Kc c1 = Kc c := by
    split at hc1
    · exact (note_urgent_kc iR iM eR eM _ c1 _ _ hc1 :)
    · rw [← ok_inj hc1]
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have h2 : Keeps c1 c2 := by
    split at hc2
    · obtain ⟨_, -, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · obtain ⟨⟨_, c3⟩, hc3, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        have h3 := take_text_keeps iR iM eR eM _ c3 _ _ _ _ hc3
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact h3
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact Keeps.of_kc rfl
    · split at hc2
      · obtain ⟨⟨_, _⟩, -, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact Keeps.of_kc rfl
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact Keeps.of_kc rfl
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  have h3 : Keeps c2 c3 := by
    split at hc3
    · split at hc3
      · exact (arrive_fin_keeps iR iM eR eM _ c3 hc3 :)
      · rw [← ok_inj hc3]; exact Keeps.of_kc rfl
    · split at hc3
      · obtain ⟨_, -, hc3⟩ := bind_ok_inv hc3
        obtain ⟨_, _, _, _, rfl⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM _ _ _ hc3
        exact Keeps.of_kc rfl
      · rw [← ok_inj hc3]; exact Keeps.of_kc rfl
  have k : Keeps c c3 := ((Keeps.of_kc h1).trans h2).trans h3
  split at h
  · obtain ⟨marker, closed⟩ := reset_marker_closed iR iM eR eM c3 c' (k.2 hne) h
    exact ⟨marker.trans k.1, fun _ state => conn.State.noConfusion (closed.symm.trans state)⟩
  · rw [← ok_inj h]
    exact k

/-- The text step keeps the crossing marker of a row outside SYN-RECEIVED. -/
theorem arrive_text_cr (c c' : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hne : c.incarnation.state ≠ .SynReceived)
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c') :
    c'.incarnation.send_cold.crossing = c.incarnation.send_cold.crossing :=
  (arrive_text_keeps iR iM eR eM c c' seg bytes hne h).1

end text

section general
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- **`arrive_open_general_with` on a segment with neither SYN nor RST keeps the crossing
marker**: the RST and SYN checks do not run, the out-of-window check marks only a SYN,ACK,
and the text step runs only after a `Go` of the ACK check, outside SYN-RECEIVED. -/
theorem general_crossing (c c1 : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce : Bool)
    (reply : arrive.Reply)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce = ok (reply, c1)) :
    c1.incarnation.send_cold.crossing = c.incarnation.send_cold.crossing := by
  unfold arrive.Conn.arrive_open_general_with at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  have hbf : b = false := by
    rw [TcpLayerArrive.has_rst] at hb
    rw [← ok_inj hb]; exact hrst
  subst hbf
  rcases ite_ok_cases h with ⟨hbt, -⟩ | ⟨-, h⟩
  · exact absurd hbt Bool.false_ne_true
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  try simp only [uncurry_apply_pair] at h
  rcases ite_ok_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · rw [← (Prod.mk.inj (ok_inj h)).2]
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
  have hb4f : b4 = false := by
    rw [TcpLayerArrive.has_syn] at hb4
    rw [← ok_inj hb4]; exact hsyn
  subst hb4f
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  try simp only [lift, bind_ok] at h
  rcases ite_ok_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · rcases ite_ok_cases h with ⟨-, h⟩ | ⟨-, h⟩
    · rw [← (Prod.mk.inj (ok_inj h)).2]
    · try simp only [lift, bind_ok] at h
      obtain ⟨self1, h1, h⟩ := bind_ok_inv h
      have e1 : self1.incarnation.send_cold.crossing = c.incarnation.send_cold.crossing := by
        rcases ite_ok_cases h1 with ⟨hmask, h1⟩ | ⟨-, h1⟩
        · exact absurd (syn_on_crossing_mask _ hmask) (by rw [hsyn]; exact Bool.false_ne_true)
        · rw [← ok_inj h1]
      obtain ⟨self2, h2, h⟩ := bind_ok_inv h
      rw [← (Prod.mk.inj (ok_inj h)).2]
      exact (time_wait_again_cr iR iM eR eM _ _ _ _ _ h2).trans e1
  · rcases ite_ok_cases h with ⟨hb4t, -⟩ | ⟨-, h⟩
    · exact absurd hb4t Bool.false_ne_true
    rcases ite_ok_cases h with ⟨-, h⟩ | ⟨-, h⟩
    · rcases ite_ok_cases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact (ack_before_syn_ack_cr iR iM eR eM _ _ _ _ h :)
      · obtain ⟨⟨reply1, self1⟩, h1, h⟩ := bind_ok_inv h
        try simp only [uncurry_apply_pair] at h
        obtain ⟨k1, kgo⟩ := arrive_ack_with_keeps iR iM eR eM _ _ _ _ _ _ h1
        obtain ⟨b7, hb7, h⟩ := bind_ok_inv h
        rcases ite_ok_cases h with ⟨hb7t, h⟩ | ⟨-, h⟩
        · have hgo : reply1 = .Go := by
            cases reply1
            · rfl
            · rw [← ok_inj hb7] at hb7t; cases hb7t
            · rw [← ok_inj hb7] at hb7t; cases hb7t
          have hne := kgo hgo
          obtain ⟨self2, h2, h⟩ := bind_ok_inv h
          have e2 := heard_kc iR iM eR eM _ _ _ h2
          obtain ⟨self3, h3, h⟩ := bind_ok_inv h
          have e3 : Kc self3 = Kc self2 := by
            rcases ite_ok_cases h3 with ⟨-, h3⟩ | ⟨-, h3⟩
            · obtain ⟨⟨_, _⟩, -, h3⟩ := bind_ok_inv h3
              try simp only [uncurry_apply_pair] at h3
              rcases ite_ok_cases h3 with ⟨-, h3⟩ | ⟨-, h3⟩
              · exact (note_timestamp_kc iR iM eR eM _ _ _ h3 :)
              · rw [← ok_inj h3]
            · rw [← ok_inj h3]
          obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
          try simp only [uncurry_apply_pair] at h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨self4, h4, h⟩ := bind_ok_inv h
          have e4 : Kc self4 = Kc self3 := by
            rcases ite_ok_cases h4 with ⟨-, h4⟩ | ⟨-, h4⟩
            · exact (refresh_cold_mask_kc iR iM eR eM _ _ h4 :)
            · rw [← ok_inj h4]
          have e41 : Kc self4 = Kc self1 := e4.trans (e3.trans e2)
          have hne4 : self4.incarnation.state ≠ .SynReceived :=
            fun he => hne ((congrArg Prod.snd e41).symm.trans he)
          have ec4 : self4.incarnation.send_cold.crossing = c.incarnation.send_cold.crossing :=
            (congrArg Prod.fst e41).trans k1
          obtain ⟨self5, h5, h⟩ := bind_ok_inv h
          have e5 := arrive_text_cr iR iM eR eM _ _ _ _ hne4 h5
          obtain ⟨self6, h6, h⟩ := bind_ok_inv h
          have e6 : self6.incarnation.send_cold.crossing = self5.incarnation.send_cold.crossing := by
            rcases ite_ok_cases h6 with ⟨-, h6⟩ | ⟨-, h6⟩
            · rw [← ok_inj h6]
            · obtain ⟨⟨_, _⟩, -, h6⟩ := bind_ok_inv h6
              try simp only [uncurry_apply_pair] at h6
              obtain ⟨_, -, h6⟩ := bind_ok_inv h6
              rw [← ok_inj h6]
          have ec6 := e6.trans (e5.trans ec4)
          obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
          try simp only [uncurry_apply_pair] at h
          rcases ite_ok_cases h with ⟨-, h⟩ | ⟨-, h⟩
          · rw [← (Prod.mk.inj (ok_inj h)).2]; exact ec6
          · obtain ⟨_, -, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
            try simp only [uncurry_apply_pair] at h
            obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
            try simp only [uncurry_apply_pair] at h
            obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
            try simp only [uncurry_apply_pair] at h
            rcases ite_ok_cases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
              (rw [← (Prod.mk.inj (ok_inj h)).2]; exact ec6)
        · obtain ⟨_, -, h⟩ := bind_ok_inv h
          split at h <;> (rw [← (Prod.mk.inj (ok_inj h)).2]; exact k1)
    · rw [← (Prod.mk.inj (ok_inj h)).2]

end general

/-- **`GeneralKeepsAwaited`**: a run of `arrive_open_general_with` on a SYN-RECEIVED row not
marked `Arrived`, of a segment with neither SYN nor RST, leaves the row unmarked. -/
theorem generalKeepsAwaited : TcpLayerTopHandshakeSynRecvAwaited.GeneralKeepsAwaited := by
  intro B E iR iM eR eM c c1 sg bytes sack sackLen ce reply _ hna hsyn hrst h
  rw [general_crossing iR iM eR eM c c1 sg bytes sack sackLen ce reply hsyn hrst h]
  exact hna

end TcpLayerTopHandshakeSynRecvKeepsAwaited

#print axioms TcpLayerTopHandshakeSynRecvKeepsAwaited.arrive_ack_with_keeps
#print axioms TcpLayerTopHandshakeSynRecvKeepsAwaited.arrive_text_cr
#print axioms TcpLayerTopHandshakeSynRecvKeepsAwaited.arrive_text_keeps
#print axioms TcpLayerTopHandshakeSynRecvKeepsAwaited.general_crossing
#print axioms TcpLayerTopHandshakeSynRecvKeepsAwaited.generalKeepsAwaited
