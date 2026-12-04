import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.AckStage.Gate.AdvanceUnaInnerGate
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Alive.HeardOff

/-! # The `COLD_LIMITED` bit across the receive side of an arrival (`TcpLayerTopArriveTextGate`)

`arrive_text` and its steps (urgent pointer, text into the buffer or the early runs, FIN, the
RCV.NXT ceiling reset) write the cold mask only through `refresh_cold_mask`, which keeps the
`COLD_LIMITED` bit, and through the CLOSE/LISTEN masks of `close_row` and `listen_again`, which
clear other bits. The one exception is the restore of a saved TIME-WAIT incarnation, which only a
SYN-RECEIVED row reaches; no step here makes a row SYN-RECEIVED.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopAckStageGate

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopArriveTextGate

open TcpLayerArrive (ok_inj bind_ok_inv)

section Steps
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The bit kept and no step into SYN-RECEIVED. -/
def BitKeep (x d : conn.Conn B E) : Prop :=
  limBit d = limBit x ∧ (d.incarnation.state = .SynReceived → x.incarnation.state = .SynReceived)

theorem BitKeep.refl (x : conn.Conn B E) : BitKeep x x := ⟨rfl, id⟩

theorem BitKeep.trans {x y z : conn.Conn B E} (h1 : BitKeep x y) (h2 : BitKeep y z) :
    BitKeep x z := ⟨h2.1.trans h1.1, fun s => h1.2 (h2.2 s)⟩

/-- A step from a row with the bit and the state of `x`. -/
theorem BitKeep.mid {x y z : conn.Conn B E} (h2 : BitKeep y z) (hb : limBit y = limBit x)
    (hs : y.incarnation.state = .SynReceived → x.incarnation.state = .SynReceived) :
    BitKeep x z := ⟨h2.1.trans hb, fun s => hs (h2.2 s)⟩

theorem BitKeep.of_refresh {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : BitKeep x d := by
  obtain ⟨m, rfl, bit⟩ := refresh_gate iR iM eR eM x d h
  exact ⟨bit, id⟩

theorem arm_idle_bit (c c' : conn.Conn B E) (h : alive.Conn.arm_idle iR iM eR eM c = ok c') :
    BitKeep c c' := by
  obtain ⟨-, st, -⟩ := TcpLayerArrive.arm_idle_frame iR iM eR eM c c' h
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  refine ⟨?_, fun s => by rw [← st]; exact s⟩
  rw [← ok_inj h]

theorem note_urgent_bit (c c' : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (h : arrive.Conn.note_urgent iR iM eR eM c seg base = ok c') : BitKeep c c' := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      exact BitKeep.mid (BitKeep.of_refresh iR iM eR eM h) rfl id
    · rw [← ok_inj h]; exact ⟨rfl, id⟩
  · rw [← ok_inj h]; exact ⟨rfl, id⟩

theorem write_uncovered_bit (c c' : conn.Conn B E) (pos : U64) (data : Slice U8)
    (h : arrive.Conn.write_uncovered iR iM eR eM c pos data = ok c') : BitKeep c c' := by
  unfold arrive.Conn.write_uncovered at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    rw [← ok_inj h]; exact ⟨rfl, id⟩
  · rw [← ok_inj h]; exact ⟨rfl, id⟩

theorem record_sack_recent_bit (c c' : conn.Conn B E) (s e : U64)
    (h : arrive.Conn.record_sack_recent iR iM eR eM c s e = ok c') : BitKeep c c' := by
  unfold arrive.Conn.record_sack_recent at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]; exact ⟨rfl, id⟩

theorem evict_highest_run_bit (c c' : conn.Conn B E)
    (h : arrive.Conn.evict_highest_run iR iM eR eM c = ok c') : BitKeep c c' := by
  unfold arrive.Conn.evict_highest_run at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h <;> rw [← ok_inj h] <;> exact ⟨rfl, id⟩

theorem hold_early_bit (c c' : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (pos : U64)
    (h : arrive.Conn.hold_early iR iM eR eM c at_ text bytes pos = ok c') : BitKeep c c' := by
  unfold arrive.Conn.hold_early at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, id⟩
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨o, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases o with
      | none => rw [← ok_inj h]; exact ⟨rfl, id⟩
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        have h1 := record_sack_recent_bit iR iM eR eM _ c1 _ _ hc1
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        refine BitKeep.trans (BitKeep.mid h1 rfl id) ?_
        exact BitKeep.mid (BitKeep.of_refresh iR iM eR eM h) rfl id
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      have h1 := write_uncovered_bit iR iM eR eM _ c1 _ _ hc1
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨inserted, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases inserted with
      | none =>
        dsimp only at h
        obtain ⟨snapshot, snapshotRun, h⟩ := bind_ok_inv h
        obtain ⟨c2, evict, snapshotRun⟩ := bind_ok_inv snapshotRun
        have h2 := evict_highest_run_bit iR iM eR eM _ c2 evict
        obtain ⟨⟨added, _⟩, -, snapshotRun⟩ := bind_ok_inv snapshotRun
        simp only [uncurry_apply_pair] at snapshotRun
        rw [← ok_inj snapshotRun] at h
        have h12 : BitKeep c c2 := BitKeep.trans (BitKeep.mid h1 rfl id) (BitKeep.mid h2 rfl id)
        cases added with
        | none => rw [← ok_inj h]; exact BitKeep.trans h12 ⟨rfl, id⟩
        | some idx =>
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
          have h3 := record_sack_recent_bit iR iM eR eM _ c3 _ _ hc3
          refine BitKeep.trans (BitKeep.trans h12 (BitKeep.mid h3 rfl id)) ?_
          exact BitKeep.mid (BitKeep.of_refresh iR iM eR eM h) rfl id
      | some idx =>
        simp only [bind_ok, uncurry_apply_pair] at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        have h2 := record_sack_recent_bit iR iM eR eM _ c2 _ _ hc2
        refine BitKeep.trans (BitKeep.trans (BitKeep.mid h1 rfl id) (BitKeep.mid h2 rfl id)) ?_
        exact BitKeep.mid (BitKeep.of_refresh iR iM eR eM h) rfl id

theorem enter_time_wait_bit (x y : conn.Conn B E) (t : U64)
    (h : conn.Conn.enter_time_wait iR iM eR eM x t = ok y) : BitKeep x y := by
  unfold conn.Conn.enter_time_wait at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, fun e => by cases e⟩

theorem arrive_fin_bit (c c' : conn.Conn B E)
    (h : arrive.Conn.arrive_fin iR iM eR eM c = ok c') : BitKeep c c' := by
  unfold arrive.Conn.arrive_fin at h
  split at h
  · obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h
    have hs : s = c.incarnation.state := by
      cases hx : c.incarnation.state <;> rw [hx] at hsb <;>
        exact (Prod.mk.inj (ok_inj hsb)).1.symm
    subst hs
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      have h1 := enter_time_wait_bit iR iM eR eM _ c1 _ hc1
      rw [← ok_inj h]
      exact BitKeep.mid (BitKeep.trans h1 ⟨rfl, fun e => e⟩) rfl id
    · rw [← ok_inj h]; exact ⟨rfl, id⟩
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    have h1 : BitKeep c c1 := BitKeep.mid (BitKeep.of_refresh iR iM eR eM hc1) rfl id
    obtain ⟨m, hm, -⟩ := refresh_gate iR iM eR eM _ c1 hc1
    subst hm
    cases hst : c.incarnation.state <;> simp only [hst] at h
    all_goals first
      | (rw [← ok_inj h]; exact BitKeep.trans h1 ⟨rfl, fun e => by cases e⟩)
      | (have h2 := enter_time_wait_bit iR iM eR eM _ c' _ h
         exact BitKeep.trans h1 (BitKeep.mid h2 rfl (fun e => by cases e)))
      | (obtain ⟨_, -, h⟩ := bind_ok_inv h
         split at h
         · have h2 := arm_idle_bit iR iM eR eM _ c' h
           exact BitKeep.trans h1 (BitKeep.mid h2 rfl (fun e => by cases e))
         · rw [← ok_inj h]; exact BitKeep.trans h1 ⟨rfl, fun e => by cases e⟩)
      | (obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
         simp only [uncurry_apply_pair] at h
         split at h
         · have h2 := enter_time_wait_bit iR iM eR eM _ c' _ h
           exact BitKeep.trans h1 (BitKeep.mid h2 rfl (fun e => by cases e))
         · obtain ⟨_, -, h⟩ := bind_ok_inv h
           split at h
           · have h2 := arm_idle_bit iR iM eR eM _ c' h
             exact BitKeep.trans h1 (BitKeep.mid h2 rfl (fun e => by cases e))
           · rw [← ok_inj h]; exact BitKeep.trans h1 ⟨rfl, fun e => by cases e⟩)

theorem join_early_held_bit (c c' : conn.Conn B E)
    (h : arrive.Conn.join_early_held iR iM eR eM c = ok c') : BitKeep c c' := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have e1 : BitKeep c c1 := by
    split at hc1
    · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
      simp only [lift, bind_ok] at hc1
      obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
      exact BitKeep.mid (BitKeep.of_refresh iR iM eR eM hc1) rfl id
    · rw [← ok_inj hc1]; exact ⟨rfl, id⟩
  split at h
  · exact e1.trans (arrive_fin_bit iR iM eR eM c1 c' h)
  · rw [← ok_inj h]; exact e1

theorem text_taken_bit (c c' : conn.Conn B E)
    (h : arrive.Conn.text_taken iR iM eR eM c = ok c') : BitKeep c c' := by
  unfold arrive.Conn.text_taken at h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, id⟩
  · unfold arrive.Conn.text_taken_delayed at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact ⟨rfl, id⟩
    · split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        unfold conn.Conn.set_ack at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        rw [← ok_inj h]; exact ⟨rfl, id⟩
      · rw [← ok_inj h]; exact ⟨rfl, id⟩

theorem take_text_bit (c c' : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos : U64)
    (w : Bool) (h : arrive.Conn.take_text iR iM eR eM c seg bytes pos = ok (w, c')) :
    BitKeep c c' := by
  unfold arrive.Conn.take_text at h
  split at h
  · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    have h1 := hold_early_bit iR iM eR eM c c1 _ _ _ _ hc1
    rw [← (Prod.mk.inj (ok_inj h)).2]; exact h1
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]; exact ⟨rfl, id⟩
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨c1, _⟩, hc1, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have h1 : BitKeep c c1 := by
        split at hc1
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨_, _⟩, -, hc1⟩ := bind_ok_inv hc1
          simp only [uncurry_apply_pair, lift, bind_ok] at hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact ⟨rfl, id⟩
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c2, hc2, hc1⟩ := bind_ok_inv hc1
          have h2 := write_uncovered_bit iR iM eR eM c c2 _ _ hc2
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c3, hc3, hc1⟩ := bind_ok_inv hc1
          have h3 : BitKeep c2 c3 := by
            split at hc3
            · rw [← ok_inj hc3]; exact ⟨rfl, id⟩
            · exact BitKeep.mid (join_early_held_bit iR iM eR eM _ c3 hc3) rfl id
          rw [← (Prod.mk.inj (ok_inj hc1)).1]
          exact BitKeep.trans h2 (BitKeep.mid (BitKeep.trans h3 ⟨rfl, id⟩) rfl id)
      obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
      have h2 := text_taken_bit iR iM eR eM _ c2 hc2
      rw [← (Prod.mk.inj (ok_inj h)).2]
      exact BitKeep.trans h1 (BitKeep.mid h2 rfl id)

theorem limBit_and_not (m k : U8) (hk : (~~~k).val &&& conn.COLD_LIMITED.val = conn.COLD_LIMITED.val) :
    ((m &&& ~~~k).val &&& conn.COLD_LIMITED.val) = (m.val &&& conn.COLD_LIMITED.val) := by
  rw [UScalar.val_and, Nat.and_assoc, hk]

theorem listen_again_bit (x d : conn.Conn B E)
    (h : arrive.Conn.listen_again iR iM eR eM x = ok d) : limBit d = limBit x := by
  unfold arrive.Conn.listen_again at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  rw [← ok_inj h]
  exact limBit_and_not _ _ (by unfold conn.COLD_DEFERRED conn.COLD_LIMITED; decide)

theorem close_row_bit (x d : conn.Conn B E)
    (h : arrive.Conn.close_row iR iM eR eM x = ok d) : limBit d = limBit x := by
  unfold arrive.Conn.close_row at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  exact limBit_and_not _ _ (by unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_LIMITED; decide)

/-- `arrive_text` keeps the `COLD_LIMITED` bit of a row that is not SYN-RECEIVED. -/
theorem arrive_text_bit (c c' : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hns : c.incarnation.state ≠ .SynReceived)
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c') : limBit c' = limBit c := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨st0, tt⟩, hst0, h⟩ := bind_ok_inv h
  have hs0 : st0 = c.incarnation.state := by
    cases hx : c.incarnation.state <;> rw [hx] at hst0 <;>
      exact (Prod.mk.inj (ok_inj hst0)).1.symm
  subst hs0
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have h1 : BitKeep c c1 := by
    split at hc1
    · exact BitKeep.mid (note_urgent_bit iR iM eR eM _ c1 _ _ hc1) rfl id
    · rw [← ok_inj hc1]; exact ⟨rfl, id⟩
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have h2 : BitKeep c1 c2 := by
    split at hc2
    · obtain ⟨_, -, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · obtain ⟨⟨_, c3⟩, hc3, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        have h3 := take_text_bit iR iM eR eM c1 c3 _ _ _ _ hc3
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact h3
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨rfl, id⟩
    · split at hc2
      · obtain ⟨⟨_, _⟩, -, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨rfl, id⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨rfl, id⟩
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  have h3 : BitKeep c2 c3 := by
    split at hc3
    · split at hc3
      · exact arrive_fin_bit iR iM eR eM c2 c3 hc3
      · rw [← ok_inj hc3]; exact ⟨rfl, id⟩
    · split at hc3
      · obtain ⟨_, -, hc3⟩ := bind_ok_inv hc3
        rcases TcpLayerTier1.hold_fin_cases iR iM eR eM _ _ _ hc3 with e | ⟨tbl, n, e, -⟩ |
          ⟨n, mask, run, -, -⟩
        · rw [e]; exact ⟨rfl, id⟩
        · rw [e]; exact ⟨rfl, id⟩
        · exact BitKeep.mid (BitKeep.of_refresh iR iM eR eM run) rfl id
      · rw [← ok_inj hc3]; exact ⟨rfl, id⟩
  have h13 : BitKeep c c3 := h1.trans (h2.trans h3)
  have ns3 : c3.incarnation.state ≠ .SynReceived := fun e => hns (h13.2 e)
  split at h
  · unfold arrive.Conn.reset at h
    obtain ⟨⟨s0, b0⟩, hsb, h⟩ := bind_ok_inv h
    have hb : b0 = false := by
      cases hx : c3.incarnation.state <;> rw [hx] at hsb <;>
        first
        | exact absurd hx ns3
        | exact (Prod.mk.inj (ok_inj hsb)).2.symm
    subst hb
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b2, -, h⟩ := bind_ok_inv h
    obtain ⟨⟨o, b3⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨self1, hs1, h⟩ := bind_ok_inv h
    obtain ⟨self2, hs2, h⟩ := bind_ok_inv h
    have k1 : limBit self1 = limBit c3 := by
      split at hs1
      · simp only [lift, bind_ok] at hs1
        obtain ⟨la, hla, hs1⟩ := bind_ok_inv hs1
        have e := listen_again_bit iR iM eR eM _ la hla
        split at hs1
        · rw [← ok_inj hs1]; exact e
        · rw [← ok_inj hs1]; exact e
      · obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
        obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
        obtain ⟨cl, hcl, hs1⟩ := bind_ok_inv hs1
        have e := close_row_bit iR iM eR eM _ cl hcl
        obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
        obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
        obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
        obtain ⟨_, -, hs1⟩ := bind_ok_inv hs1
        rw [← ok_inj hs1]; exact e
    obtain ⟨m, rfl, bit⟩ := refresh_gate iR iM eR eM self1 self2 hs2
    rw [← ok_inj h]
    exact bit.trans (k1.trans h13.1)
  · rw [← ok_inj h]; exact h13.1

theorem heard_bit (c c' : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM c now = ok c') : BitKeep c c' := by
  unfold alive.Conn.heard at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · exact BitKeep.mid (arm_idle_bit iR iM eR eM _ c' h) rfl id
  · rw [TcpLayerAliveHeardOff.off_branch] at h; rw [← ok_inj h]; exact ⟨rfl, id⟩

theorem note_timestamp_bit (c c' : conn.Conn B E) (seg : arrive.Seg)
    (h : arrive.Conn.note_timestamp iR iM eR eM c seg = ok c') : BitKeep c c' := by
  unfold arrive.Conn.note_timestamp at h
  cases hst : seg.stamps with
  | none => rw [hst] at h; rw [← ok_inj h]; exact ⟨rfl, id⟩
  | some p =>
    rw [hst] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]; exact ⟨rfl, id⟩
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        split at h <;> (rw [← ok_inj h]; exact ⟨rfl, id⟩)
    · rw [← ok_inj h]; exact ⟨rfl, id⟩

/-- The receive side before the text (`heard`, the timestamp, the ECN echo): the bit kept. -/
theorem pre_text_bit {c2 c3 c4 c5 : conn.Conn B E} {sg : arrive.Seg} {ce isAcc : Bool}
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : isAcc = true → c3.agreed.stamps = .On →
      arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : (isAcc = true → c3.agreed.stamps = .Off) → c4 = c3)
    (hc5a : isAcc = true → ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } =
          ok c5)
    (hc5b : (isAcc = true → ce = true → c4.agreed.ecn = .Off) →
      c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) :
    BitKeep c2 c5 := by
  have h3 := heard_bit iR iM eR eM c2 c3 _ hc3
  have h4 : BitKeep c3 c4 := by
    by_cases hi : isAcc = true
    · cases hs : c3.agreed.stamps
      · rw [hc4b (fun _ => hs)]; exact ⟨rfl, id⟩
      · exact note_timestamp_bit iR iM eR eM c3 c4 sg (hc4a hi hs)
    · rw [hc4b (fun e => absurd e hi)]; exact ⟨rfl, id⟩
  have h5 : BitKeep c4 c5 := by
    by_cases hi : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · exact BitKeep.mid (BitKeep.of_refresh iR iM eR eM (hc5a hi.1 hi.2.1 hi.2.2)) rfl id
    · rw [hc5b (fun a b => by
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨a, b, he⟩ hi)]
      exact ⟨rfl, id⟩
  exact h3.trans (h4.trans h5)

/-- **The receive tail of a processed arrival keeps the `COLD_LIMITED` bit** of the row the
ACK check leaves, when that row is not SYN-RECEIVED (`aogw_go_tail_shape_full`). -/
theorem go_tail_bit (c c' c2 : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hns : c2.incarnation.state ≠ .SynReceived) : limBit c' = limBit c2 := by
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, -, -, -, h3, h4a, h4b, h5a, h5b, h6, open_, closed⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail_shape_full iR iM eR eM c sg bytes sack sack_len ce reply
      c' c2 h hr hm hpass hsyn hya hgo
  have k5 := pre_text_bit iR iM eR eM h3 h4a h4b h5a h5b
  have b6 := arrive_text_bit iR iM eR eM c5 c6 sg bytes (fun e => hns (k5.2 e)) h6
  have b' : limBit c' = limBit c6 := by
    by_cases cl : c6.state = .Closed
    · rw [(closed cl).2]
    · rw [(open_ cl).2.1]
  exact b'.trans (b6.trans k5.1)

end Steps

end TcpLayerTopArriveTextGate
