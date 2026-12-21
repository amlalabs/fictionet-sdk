import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.AckStage.Gate.AdvanceUnaInnerGate
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.EndLimitedCredit

/-! # HighRxt and the lost-segment resend across the ACK stage (`TcpLayerTopAckStageRetx`)

What the ACK stage of `arrive_ack_with` does to `HighRxt` (`send_cold.rxt`) and to the
`Lost` resend (RFC 6675 `NextSeg` rule 1):

* `HighRxt` is written only on entry to fast recovery (`duplicate`'s fast retransmit,
  `enter_sack_recovery`: `rxt = SND.UNA`); every other step keeps it.
* `LostP`: a `Lost` resend is owed only in fast recovery. `recovery_acked` (every ACK of new
  data in fast recovery) leaves it true whatever came before (outside fast recovery it clears
  the resend); every other step keeps the resend, or the recovery state with it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopAckStageGate

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAckStageRetx

open TcpLayerArrive (ok_inj bind_ok_inv)

variable {B E : Type}

/-- A `Lost` resend is owed only in fast recovery. -/
def LostP (x : conn.Conn B E) : Prop :=
  x.incarnation.resend = .Lost → x.congestion.recovery = .Fast

/-- `HighRxt`, the resend owed and the recovery state kept. -/
structure RK (x d : conn.Conn B E) : Prop where
  rxt_kept : d.send_cold.rxt = x.send_cold.rxt
  resend_kept : d.incarnation.resend = x.incarnation.resend
  recovery_kept : d.congestion.recovery = x.congestion.recovery

theorem RK.refl (x : conn.Conn B E) : RK x x := { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }

theorem RK.trans {x y z : conn.Conn B E} (h1 : RK x y) (h2 : RK y z) : RK x z :=
  { rxt_kept := h2.rxt_kept.trans h1.rxt_kept
    resend_kept := h2.resend_kept.trans h1.resend_kept
    recovery_kept := h2.recovery_kept.trans h1.recovery_kept }

theorem RK.lostP {x d : conn.Conn B E} (h : RK x d) (hx : LostP x) : LostP d := fun l => by
  rw [h.recovery_kept]; exact hx (by rw [← h.resend_kept]; exact l)

/-- A row with no resend owed owes no `Lost` resend. -/
theorem LostP.of_no {d : conn.Conn B E} (h : d.incarnation.resend = .No) : LostP d :=
  fun l => conn.Resend.noConfusion (h.symm.trans l)

theorem Keeps.rk {x d : conn.Conn B E} (h : Keeps x d) : RK x d :=
  { rxt_kept := by rw [h.cold], resend_kept := h.resend, recovery_kept := by rw [h.cong] }

theorem SampleKeeps.rk {x d : conn.Conn B E} (h : SampleKeeps x d) : RK x d :=
  { rxt_kept := by rw [h.cold], resend_kept := h.resend,
    recovery_kept := by rw [h.cong] }

section Steps
variable (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem refresh_rk (x d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : RK x d := by
  obtain ⟨m, rfl, -⟩ := refresh_gate iR iM eR eM x d h
  exact { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }

theorem ep_round_ack_rk (x d : conn.Conn B E) (ack : U64)
    (h : arrive.Conn.ep_round_ack iR iM eR eM x ack = ok d) : RK x d := by
  obtain ⟨cnt, rfl, -⟩ := ep_round_ack_gate iR iM eR eM x d ack h
  exact { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }

theorem clear_limited_rk (x d : conn.Conn B E)
    (h : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) : RK x d := by
  rewrite [conn.Conn.clear_limited_transmit_eq] at h
  simp only [lift, bind_ok] at h
  split at h <;> (rw [← ok_inj h]; exact { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl })

theorem sack_recovery_rxt (x d : conn.Conn B E)
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) :
    d.send_cold.rxt = x.send_cold.rxt ∧ d.congestion.recovery = x.congestion.recovery := by
  obtain ⟨r, cwnd, room, rfl, -⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM x d h
  exact ⟨rfl, rfl⟩

/-- `recovery_acked`: `HighRxt` and the recovery state kept, and a `Lost` resend only in fast
recovery (outside it the resend is cleared). -/
theorem recovery_acked_retx (x d : conn.Conn B E)
    (h : arrive.Conn.recovery_acked iR iM eR eM x = ok d) :
    d.send_cold.rxt = x.send_cold.rxt ∧ d.congestion.recovery = x.congestion.recovery ∧
      LostP d := by
  obtain ⟨notFast, partialCase, sackCase⟩ := TcpLayerArrive.recovery_acked_cases iR iM eR eM x d h
  by_cases hf : x.incarnation.congestion.recovery = .Fast
  · by_cases hp : x.incarnation.congestion.repair = .Partial
    · rw [partialCase hf hp]
      exact ⟨rfl, rfl, fun _ => hf⟩
    · have hs : x.incarnation.congestion.repair = .Sack := by
        cases r : x.incarnation.congestion.repair
        · exact absurd r hp
        · rfl
      obtain ⟨a, b⟩ := sack_recovery_rxt iR iM eR eM x d (sackCase hf hs)
      exact ⟨a, b, fun _ => b.trans hf⟩
  · rw [notFast hf]
    exact ⟨rfl, rfl, fun l => by cases l⟩

/-- `finish_fast_recovery` keeps `HighRxt`, the resend owed and the recovery state. -/
theorem finish_rk (x d : conn.Conn B E) (ack : U64)
    (h : arrive.Conn.finish_fast_recovery iR iM eR eM x ack = ok d) : RK x d := by
  obtain ⟨endEst, rfl, -⟩ := TcpLayerArrive.finish_fast_recovery_result iR iM eR eM x d ack h
  exact { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }

/-- `recovery_ack`, the hot path's ACK of new data in fast recovery. -/
theorem recovery_ack_retx (y d : conn.Conn B E) (acked ack : U64)
    (h : arrive.Conn.recovery_ack iR iM eR eM y acked ack = ok d) :
    d.send_cold.rxt = y.send_cold.rxt ∧ LostP d := by
  unfold arrive.Conn.recovery_ack at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  have k1 := ep_round_ack_rk iR iM eR eM y y1 ack hy1
  obtain ⟨c, hc, h⟩ := bind_ok_inv h
  obtain ⟨d1, hd1, h⟩ := bind_ok_inv h
  obtain ⟨a1, -, a3⟩ := recovery_acked_retx iR iM eR eM _ d1 hd1
  have r1 : d1.send_cold.rxt = y.send_cold.rxt := a1.trans k1.rxt_kept
  by_cases over : ack > y.incarnation.congestion.recover
  · simp only [over, ↓reduceIte] at h
    obtain ⟨fin, hfin, h⟩ := bind_ok_inv h
    have k2 := finish_rk iR iM eR eM d1 fin ack hfin
    have k3 := refresh_rk iR iM eR eM fin d h
    have kept := k2.trans k3
    exact ⟨kept.rxt_kept.trans r1, kept.lostP a3⟩
  · simp only [over, ↓reduceIte] at h
    obtain rfl := (ok_inj h).symm
    exact ⟨r1, a3⟩

/-- `advance_una_cold`, the cold path of an ACK of new data. -/
theorem advance_una_cold_retx (y d : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (ece : Bool)
    (h : arrive.Conn.advance_una_cold iR iM eR eM y una ack acked stamps ece = ok d) :
    d.send_cold.rxt = y.send_cold.rxt ∧ (LostP y → LostP d) := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have kc := clear_limited_rk iR iM eR eM y cleared clearRun
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have k1 : RK y x1 := by
    have kept := SampleKeeps.rk (sample_from_ack_keeps iR iM eR eM _ x1 stamps ack hx1)
    exact kc.trans {
      rxt_kept := kept.rxt_kept, resend_kept := kept.resend_kept
      recovery_kept := kept.recovery_kept }
  obtain ⟨⟨r1, wf⟩, hrw, h⟩ := bind_ok_inv h
  have hr : r1 = x1.incarnation.congestion.recovery ∧
      (wf = true ↔ x1.incarnation.congestion.recovery = .Fast) := by
    cases hx : x1.incarnation.congestion.recovery <;> rw [hx] at hrw <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrw) <;> simp
  obtain ⟨hr1, hwf⟩ := hr
  subst hr1
  dsimp only at h
  obtain ⟨x3, hx3, h⟩ := bind_ok_inv h
  have k3 : RK x1 x3 := by
    split at hx3
    · have kept := ep_round_ack_rk iR iM eR eM _ x3 ack hx3
      exact {
        rxt_kept := kept.rxt_kept
        resend_kept := kept.resend_kept
        recovery_kept := kept.recovery_kept
      }
    · rw [← ok_inj hx3]; exact { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }
  obtain ⟨x4, hx4, h⟩ := bind_ok_inv h
  -- after the congestion update: `HighRxt` kept; in fast recovery `LostP` outright, else the
  -- resend kept
  have s4 : x4.send_cold.rxt = x3.send_cold.rxt ∧
      (wf = true → LostP x4) ∧ (wf = false → x4.incarnation.resend = x3.incarnation.resend) := by
    cases ece <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx4
    · obtain ⟨x5', hx5', hx4⟩ := bind_ok_inv hx4
      have k5 : x5'.incarnation.resend = x3.incarnation.resend ∧
          x5'.send_cold = x3.send_cold := by
        split at hx5'
        · obtain ⟨_, _, hx5'⟩ := bind_ok_inv hx5'
          rw [← ok_inj hx5']; exact ⟨rfl, rfl⟩
        · obtain ⟨-, a, b, -⟩ := advance_una_cubic_keeps iR iM eR eM _ _ _ _ _ hx5'
          exact ⟨a, b⟩
      cases wf <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx4
      · rw [← ok_inj hx4]
        exact ⟨by rw [k5.2], fun e => (by cases e), fun _ => k5.1⟩
      · obtain ⟨a1, -, a3⟩ := recovery_acked_retx iR iM eR eM _ _ hx4
        exact ⟨by rw [a1, k5.2], fun _ => a3, fun e => by cases e⟩
    · cases wf <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx4
      · rw [← ok_inj hx4]
        exact ⟨rfl, fun e => (by cases e), fun _ => rfl⟩
      · by_cases over : ack > x1.incarnation.congestion.recover
        · simp only [over, ↓reduceIte] at hx4
          obtain ⟨_, _, hx4⟩ := bind_ok_inv hx4
          obtain ⟨_, _, hx4⟩ := bind_ok_inv hx4
          rw [← ok_inj hx4]
          exact ⟨rfl, fun _ l => (by cases l), fun e => by cases e⟩
        · simp only [over, ↓reduceIte] at hx4
          obtain ⟨_, _, hx4⟩ := bind_ok_inv hx4
          obtain ⟨_, _, hx4⟩ := bind_ok_inv hx4
          obtain ⟨a1, -, a3⟩ := recovery_acked_retx iR iM eR eM _ _ hx4
          exact ⟨a1, fun _ => a3, fun e => by cases e⟩
  obtain ⟨s4rxt, s4fast, s4keep⟩ := s4
  obtain ⟨x5, hx5, h⟩ := bind_ok_inv h
  have k5 : RK x4 x5 := by
    split at hx5
    · have kept := finish_rk iR iM eR eM x4 x5 ack hx5
      exact {
        rxt_kept := kept.rxt_kept
        resend_kept := kept.resend_kept
        recovery_kept := kept.recovery_kept
      }
    · obtain ⟨_, _, hx5⟩ := bind_ok_inv hx5
      rw [← ok_inj hx5]
      exact { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }
  have k6 := refresh_rk iR iM eR eM x5 d h
  have k56 := k5.trans k6
  refine ⟨k56.rxt_kept.trans (s4rxt.trans (k3.rxt_kept.trans k1.rxt_kept)), fun hy => ?_⟩
  cases wf
  · -- outside fast recovery: the resend is the old one, which is not `Lost`
    have yNot : y.congestion.recovery ≠ .Fast := fun f =>
      absurd (hwf.mpr ((k1.recovery_kept).trans f)) (by simp)
    intro l
    have l4 : x4.incarnation.resend = .Lost := by rw [← k56.resend_kept]; exact l
    rw [s4keep rfl, k3.resend_kept, k1.resend_kept] at l4
    exact absurd (hy l4) yNot
  · exact k56.lostP (s4fast rfl)

/-- `advance_una_inner`, an ACK of new data: `HighRxt` kept, and a `Lost` resend still only in
fast recovery. -/
theorem advance_una_inner_retx (x d : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (ece : Bool) (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps ece = ok d) :
    d.send_cold.rxt = x.send_cold.rxt ∧ (LostP x → LostP d) := by
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have ky : RK x y := by
    split at hy
    · obtain ⟨-, a2, a3, a4, -⟩ := left_handshake_gate iR iM eR eM _ y _ _ hy
      exact { rxt_kept := by rw [a3], resend_kept := a2, recovery_kept := by rw [a4] }
    · rw [← ok_inj hy]; exact { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have s1 : x1.send_cold.rxt = y.send_cold.rxt ∧ (LostP y → LostP x1) := by
    split at hx1
    · exact advance_una_cold_retx iR iM eR eM y x1 _ ack _ stamps ece hx1
    · obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
      have k2 := SampleKeeps.rk (sample_from_ack_keeps iR iM eR eM y x2 stamps ack hx2)
      obtain ⟨⟨r1, b⟩, hrb, hx1⟩ := bind_ok_inv hx1
      have hr : r1 = x2.incarnation.congestion.recovery ∧
          (b = true ↔ x2.incarnation.congestion.recovery = .Fast) := by
        cases hx : x2.incarnation.congestion.recovery <;> rw [hx] at hrb <;>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb) <;> simp
      obtain ⟨hr1, hb⟩ := hr
      subst hr1
      simp only [uncurry_apply_pair] at hx1
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx1
      · obtain ⟨_, _, hx1⟩ := bind_ok_inv hx1
        rw [← ok_inj hx1]
        refine ⟨k2.rxt_kept, fun hy l => ?_⟩
        have l2 : y.incarnation.resend = .Lost := by rw [← k2.resend_kept]; exact l
        exact absurd (hb.mpr (k2.recovery_kept.trans (hy l2))) (by simp)
      · obtain ⟨a1, a2⟩ := recovery_ack_retx iR iM eR eM _ x1 _ ack hx1
        exact ⟨a1.trans k2.rxt_kept, fun _ => a2⟩
  obtain ⟨s1rxt, s1lost⟩ := s1
  -- An ACK of everything sent clears the resend owed (RFC 6298 5.2); otherwise it is kept.
  have tail : d.send_cold.rxt = x1.send_cold.rxt ∧ (LostP x1 → LostP d) := by
    split at h
    · split at h
      · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
        rw [← ok_inj h]
        have kept := Keeps.rk (set_retransmit_keeps iR iM eR eM _ x2 _ hx2)
        exact ⟨kept.rxt_kept, fun _ => LostP.of_no kept.resend_kept⟩
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
            rw [← ok_inj h]
            have kept := Keeps.rk (set_retransmit_keeps iR iM eR eM _ x2 _ hx2)
            exact ⟨kept.rxt_kept, fun _ => LostP.of_no kept.resend_kept⟩
          · rw [← ok_inj h]; exact ⟨rfl, fun _ => LostP.of_no rfl⟩
        · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
          rw [← ok_inj h]
          have kept := Keeps.rk (set_retransmit_keeps iR iM eR eM _ x2 _ hx2)
          exact ⟨kept.rxt_kept, fun _ => LostP.of_no kept.resend_kept⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
      have k2 : RK x1 x2 := by
        split at hx2 <;> (try split at hx2) <;> (try split at hx2) <;> (try split at hx2) <;>
          first
          | (rw [← ok_inj hx2]; exact { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl })
          | (have kept := Keeps.rk (set_retransmit_keeps iR iM eR eM _ x2 _ hx2)
             exact {
               rxt_kept := kept.rxt_kept
               resend_kept := kept.resend_kept
               recovery_kept := kept.recovery_kept
             })
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h <;> (rw [← ok_inj h]; exact ⟨k2.rxt_kept, fun hx l => k2.lostP hx l⟩)
  exact ⟨tail.1.trans (s1rxt.trans ky.rxt_kept), fun hx => tail.2 (s1lost (ky.lostP hx))⟩

/-- `duplicate`, a duplicate ACK: `HighRxt` kept unless the row was not in fast recovery (a new
fast retransmit writes it), and a `Lost` resend still only in fast recovery. -/
theorem duplicate_retx (x d : conn.Conn B E) (window : U16) (ece newSack : Bool)
    (hmss : x.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.duplicate iR iM eR eM x window ece newSack = ok d) :
    (d.send_cold.rxt = x.send_cold.rxt ∨ x.congestion.recovery ≠ .Fast) ∧
      (LostP x → LostP d) := by
  unfold arrive.Conn.duplicate at h
  obtain ⟨⟨r, fast⟩, hrf, h⟩ := bind_ok_inv h
  have hr : r = x.incarnation.congestion.recovery ∧
      (fast = true ↔ x.incarnation.congestion.recovery = .Fast) := by
    cases hx : x.incarnation.congestion.recovery <;> rw [hx] at hrf <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrf) <;> simp
  obtain ⟨hr1, hfa⟩ := hr
  subst hr1
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  have k1 : RK x s1 ∧ s1.congestion = x.congestion := by
    cases fast <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs1
    · rw [← ok_inj hs1]; exact ⟨{ rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }, rfl⟩
    · obtain ⟨cnt, rfl, -⟩ := ep_round_check_gate iR iM eR eM _ s1 false hs1
      exact ⟨{ rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }, rfl⟩
  obtain ⟨k1, s1cong⟩ := k1
  have s1rec : s1.congestion.recovery = x.congestion.recovery := k1.recovery_kept
  split at h
  · obtain ⟨⟨r1, b⟩, hrb, h⟩ := bind_ok_inv h
    have hrb' : r1 = s1.incarnation.congestion.repair := by
      cases hx : s1.incarnation.congestion.repair <;> rw [hx] at hrb <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb) <;> rfl
    subst hrb'
    simp only [uncurry_apply_pair] at h
    by_cases both : (fast && b) = true
    · simp only [both, ↓reduceIte] at h
      have ff : fast = true := by simp only [Bool.and_eq_true] at both; exact both.1
      obtain ⟨a1, a2⟩ := sack_recovery_rxt iR iM eR eM _ d h
      exact ⟨Or.inl (a1.trans k1.rxt_kept), fun _ _ => a2.trans (s1rec.trans (hfa.mp ff))⟩
    · simp only [both, Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact ⟨Or.inl k1.rxt_kept, k1.lostP⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨r1, wf⟩, hrw, h⟩ := bind_ok_inv h
    have hr' : r1 = s1.incarnation.congestion.recovery ∧
        (wf = true ↔ s1.incarnation.congestion.recovery = .Fast) := by
      cases hx : s1.incarnation.congestion.recovery <;> rw [hx] at hrw <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrw) <;> simp
    obtain ⟨hr1', hwf⟩ := hr'
    subst hr1'
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨sc, lf⟩, hsl, h⟩ := bind_ok_inv h
    have hsc : sc = s1.send_cold := by
      split at hsl
      · obtain ⟨_, _, hsl⟩ := bind_ok_inv hsl
        exact (Prod.mk.inj (ok_inj hsl)).1.symm
      · exact (Prod.mk.inj (ok_inj hsl)).1.symm
    subst hsc
    simp only [uncurry_apply_pair] at h
    have hmss1 : s1.incarnation.congestion.mss.val ≤ 65535 := by
      have e : s1.incarnation.congestion.mss.val = x.incarnation.congestion.mss.val :=
        congrArg (fun c : congestion.Congestion => c.mss.val) s1cong
      rw [e]; exact hmss
    obtain ⟨⟨c, c1, resend⟩, hcc, h⟩ := bind_ok_inv h
    have hres : (s1.incarnation.congestion.recovery = .Fast → resend ≠ .First) ∧
        (resend ≠ .First → c.recovery = s1.incarnation.congestion.recovery) := by
      split at hcc
      · obtain ⟨⟨cg, res⟩, hd, hcc⟩ := bind_ok_inv hcc
        obtain ⟨cg', res', hd', -, -, -, -, -, hiff, hfirst, hkeep, _⟩ :=
          TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec _ lf s1.incarnation.send.una
            s1.incarnation.send.max hmss1
        rw [hd'] at hd
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hd)
        have t := ok_inj hcc
        simp only [Prod.mk.injEq] at t
        obtain ⟨rfl, -, rfl⟩ := t
        exact ⟨fun f e => (hiff.mp e).1 f, fun e => (hkeep e).2⟩
      · obtain ⟨⟨cg, cb, res⟩, hd, hcc⟩ := bind_ok_inv hcc
        obtain ⟨cg', cb', res', hd', -, -, -, -, -, hiff, hfirst, hkeep, _⟩ :=
          TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec _ s1.incarnation.cc.cubic lf
            s1.incarnation.send.una s1.incarnation.send.max hmss1
        rw [hd'] at hd
        have t0 := ok_inj hd
        simp only [Prod.mk.injEq] at t0
        obtain ⟨rfl, rfl, rfl⟩ := t0
        have t := ok_inj hcc
        simp only [Prod.mk.injEq] at t
        obtain ⟨rfl, -, rfl⟩ := t
        exact ⟨fun f e => (hiff.mp e).1 f, fun e => (hkeep e).2⟩
    obtain ⟨resFast, resKeep⟩ := hres
    obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
    have hc2' : c2.recovery = c.recovery := by
      split at hc2
      · obtain ⟨_, _, hc2⟩ := bind_ok_inv hc2
        obtain ⟨_, _, hc2⟩ := bind_ok_inv hc2
        rw [← ok_inj hc2]
      · rw [← ok_inj hc2]
    obtain ⟨self2, hself2, h⟩ := bind_ok_inv h
    have h2 : self2.send_cold.rxt = s1.send_cold.rxt ∧
        self2.incarnation.resend = s1.incarnation.resend ∧ self2.congestion = c2 := by
      split at hself2
      · rewrite [conn.Conn.end_limited_credit_eq] at hself2
        rw [← ok_inj hself2]
        exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨⟨sk, sb⟩, _, hself2⟩ := bind_ok_inv hself2
        simp only [uncurry_apply_pair] at hself2
        obtain ⟨i, _, hself2⟩ := bind_ok_inv hself2
        obtain ⟨⟨i1, i2⟩, hii, hself2⟩ := bind_ok_inv hself2
        simp only [uncurry_apply_pair] at hself2
        rw [← ok_inj hself2]
        split at hii
        · obtain ⟨_, _, hii⟩ := bind_ok_inv hii
          simp only [lift, bind_ok] at hii
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hii)
          exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨_, _, hii⟩ := bind_ok_inv hii
          obtain ⟨_, _, hii⟩ := bind_ok_inv hii
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hii)
          exact ⟨rfl, rfl, rfl⟩
    obtain ⟨rxt2, r2e, cg2⟩ := h2
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    have hbv : b = true ↔ resend = .First := by
      cases resend <;> simp at hb <;> subst hb <;> simp
    obtain ⟨self3, hself3, h⟩ := bind_ok_inv h
    have h3 : (resend ≠ .First → self3 = self2) ∧
        (resend = .First → wf = false → self3.incarnation.resend = .First) := by
      split at hself3
      · rename_i bt
        have rf : resend = .First := hbv.mp bt
        have wff : wf = false := by
          cases wf
          · rfl
          · exact absurd rf (resFast (hwf.mp rfl))
        subst wff
        obtain ⟨self4, h4, hself3⟩ := bind_ok_inv hself3
        obtain ⟨-, c42, -⟩ := clear_limited_gate iR iM eR eM _ self4 h4
        obtain ⟨self5, h5, hself3⟩ := bind_ok_inv hself3
        simp only [Bool.false_eq_true, ↓reduceIte] at h5
        obtain ⟨-, d52, -⟩ := init_budget_gate iR iM eR eM _ self5 _ _ _ h5
        obtain ⟨self6, h6, hself3⟩ := bind_ok_inv hself3
        simp only [Bool.false_eq_true, ↓reduceIte] at h6
        obtain ⟨-, d62, -⟩ := cap_successive_loss_gate iR iM eR eM _ self6 _ _ _ h6
        obtain ⟨self7, h7, hself3⟩ := bind_ok_inv hself3
        have k7 : self7.incarnation.resend = self6.incarnation.resend := by
          split at h7
          · obtain ⟨_, _, h7⟩ := bind_ok_inv h7
            simp only [lift, bind_ok] at h7
            obtain ⟨_, _, h7⟩ := bind_ok_inv h7
            rw [← ok_inj h7]
          · rw [← ok_inj h7]
        obtain ⟨⟨e, b1⟩, _, hself3⟩ := bind_ok_inv hself3
        simp only [uncurry_apply_pair] at hself3
        obtain ⟨⟨s', es⟩, hses, hself3⟩ := bind_ok_inv hself3
        simp only [uncurry_apply_pair] at hself3
        obtain ⟨m, rfl, -⟩ := refresh_gate iR iM eR eM _ self3 hself3
        exact ⟨fun nf => absurd rf nf, fun _ _ => rfl⟩
      · rename_i bf
        rw [← ok_inj hself3]
        exact ⟨fun _ => rfl, fun rf => absurd (hbv.mpr rf) bf⟩
    obtain ⟨eq3, ent3⟩ := h3
    obtain ⟨⟨r2, b1⟩, hr2, h⟩ := bind_ok_inv h
    have hr2' : r2 = self3.incarnation.congestion.recovery ∧
        (b1 = true ↔ self3.incarnation.congestion.recovery = .Fast) := by
      cases hx : self3.incarnation.congestion.recovery <;> rw [hx] at hr2 <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hr2) <;> simp
    obtain ⟨hr2e, hb1⟩ := hr2'
    subst hr2e
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨r3, b2⟩, hr3, h⟩ := bind_ok_inv h
    have hr3' : r3 = self3.incarnation.congestion.repair := by
      cases hx : self3.incarnation.congestion.repair <;> rw [hx] at hr3 <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hr3) <;> rfl
    subst hr3'
    simp only [uncurry_apply_pair] at h
    have fin : d.send_cold.rxt = self3.send_cold.rxt ∧
        d.congestion.recovery = self3.congestion.recovery ∧
        (d.incarnation.resend = .First ↔ self3.incarnation.resend = .First) ∧
        (self3.congestion.recovery ≠ .Fast → d = self3) := by
      by_cases both : (b1 && b2) = true
      · simp only [both, ↓reduceIte] at h
        obtain ⟨a1, a2⟩ := sack_recovery_rxt iR iM eR eM _ d h
        have sackFacts := sack_recovery_gate iR iM eR eM _ d h
        have b1t : b1 = true := by simp only [Bool.and_eq_true] at both; exact both.1
        exact ⟨a1, a2, sackFacts.first_owed, fun nf => absurd (hb1.mp b1t) nf⟩
      · simp only [both, Bool.false_eq_true, ↓reduceIte] at h
        rw [← ok_inj h]; exact ⟨rfl, rfl, Iff.rfl, fun _ => rfl⟩
    obtain ⟨frxt, frec, ffirst, fsame⟩ := fin
    refine ⟨?_, fun hx l => ?_⟩
    · by_cases xf : x.congestion.recovery = .Fast
      · left
        have rnf := resFast (s1rec.trans xf)
        rw [frxt, eq3 rnf, rxt2, k1.rxt_kept]
      · exact Or.inr xf
    · by_cases xf : x.congestion.recovery = .Fast
      · have rnf := resFast (s1rec.trans xf)
        rw [frec, eq3 rnf, cg2, hc2', resKeep rnf, s1rec]
        exact xf
      · by_cases rf : resend = .First
        · have wff : wf = false := by
            cases wf
            · rfl
            · exact absurd (hwf.mp rfl) (fun f => xf (s1rec.symm.trans f))
          have df : d.incarnation.resend = .First := ffirst.mpr (ent3 rf wff)
          rw [df] at l; cases l
        · have s3 := eq3 rf
          have nf3 : self3.congestion.recovery ≠ .Fast := by
            rw [s3, cg2, hc2', resKeep rf, s1rec]; exact xf
          rw [fsame nf3, s3, r2e, k1.resend_kept] at l
          exact absurd (hx l) xf

end Steps

section Stage
variable (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- **`HighRxt` and the `Lost` resend across the ACK stage.** `HighRxt` is kept unless the row
was outside fast recovery or the stage entered a new one (`recover` moves to SND.MAX - 1); a
`Lost` resend stays owed only in fast recovery. -/
theorem AckSackStage.retx {lwE : PoolProofs.Lawful eR eM} {before row : conn.Conn B E}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (stage : TcpLayerTopCloseArriveAckSyncSpec.AckSackStage iR iM eR eM lwE before row seg ack
      sack sack_len)
    (mss : before.congestion.mss.val ≤ 65535) (unaPos : 0 < before.send.una.val) :
    (row.send_cold.rxt = before.send_cold.rxt ∨ before.congestion.recovery ≠ .Fast ∨
      row.congestion.recover ≠ before.congestion.recover) ∧
    (LostP before → LostP row) := by
  unfold TcpLayerTopCloseArriveAckSyncSpec.AckSackStage at stage
  dsimp only at stage
  obtain ⟨prepared, acked, selected, facts⟩ := stage
  have frame := facts.ece_frame
  have pUna := facts.prepared_una
  have pMax := facts.prepared_max
  have advSpec := facts.advancing
  have nadvSpec := facts.nonadvancing
  have sackRun := facts.sack_run
  have outcome := facts.sack_outcome
  have aUna := facts.acked_una
  have aMax := facts.acked_max
  have rowCong := facts.row_congestion
  have dupIff := facts.same_duplicate_entry
  have dupRun := facts.duplicate_run
  have rRes := facts.row_resend
  have rCold := facts.row_cold
  have rNext := facts.row_next
  have rBit := facts.row_limited_bit
  have pRes := facts.prepared_resend
  have pNext := facts.prepared_next
  have pCold := facts.prepared_cold
  have pSent := facts.prepared_count
  have pLim := facts.prepared_limited
  have rRepair := facts.row_repair
  have pIss := facts.prepared_iss
  have rIw := facts.row_initial_bit
  have kp : RK before prepared :=
    { rxt_kept := by rw [pCold], resend_kept := pRes, recovery_kept := frame.recovery_kept }
  have pRecover : prepared.congestion.recover = before.congestion.recover := frame.recover_kept
  have pMss : prepared.congestion.mss.val ≤ 65535 := by rw [frame.mss_kept]; exact mss
  have kr : RK selected row :=
    { rxt_kept := by rw [rCold], resend_kept := rRes, recovery_kept := by rw [rowCong] }
  have rowRecover : row.congestion.recover = selected.congestion.recover := by rw [rowCong]
  -- the step to `acked`
  have ka : (acked.send_cold.rxt = prepared.send_cold.rxt ∨
      prepared.congestion.recovery ≠ .Fast) ∧ (LostP prepared → LostP acked) ∧
      (acked.congestion.recover = before.congestion.recover ∨
        prepared.congestion.recovery ≠ .Fast) := by
    by_cases adv : before.send.una.val < ack.val
    · obtain ⟨a1, a2⟩ := advance_una_inner_retx iR iM eR eM _ _ _ _ _ (advSpec adv).1
      exact ⟨Or.inl a1, a2, Or.inl (advSpec adv).2.1⟩
    · have recov : acked.congestion.recover = before.congestion.recover ∨
          prepared.congestion.recovery ≠ .Fast := by
        by_cases en : TcpLayerTopCloseArriveAckSyncSpec.DuplicateAckEntry prepared seg ack
        · exact Or.inr en.2.2.2.1
        · exact Or.inl (((nadvSpec adv).2 en).1.trans pRecover)
      by_cases test : TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest prepared seg ack = true
      · obtain ⟨ns, drun, _⟩ := (dupRun adv).1 test
        obtain ⟨d1, d2⟩ := duplicate_retx iR iM eR eM prepared acked _ _ _ pMss drun
        exact ⟨d1, d2, recov⟩
      · have e := (dupRun adv).2 test
        subst e
        exact ⟨Or.inl rfl, id, recov⟩
  obtain ⟨aRxt, aLost, aRec⟩ := ka
  refine ⟨?_, fun hb => kr.lostP ?_⟩
  · rcases outcome with same | entryFacts
    · rcases aRxt with e | nf
      · exact Or.inl (kr.rxt_kept.trans ((by rw [same.send_cold] : selected.send_cold.rxt = acked.send_cold.rxt).trans (e.trans kp.rxt_kept)))
      · exact Or.inr (Or.inl (fun f => nf (kp.recovery_kept.trans f)))
    · obtain ⟨_, preKept, rec⟩ := entryFacts.recovery
      have guard := rec.guard
      have flight := rec.flight
      have recEnd := rec.boundary
      rw [preKept.congestion, preKept.send] at guard
      rw [preKept.send] at flight recEnd
      rcases aRec with e | nf
      · right; right
        rw [rowRecover]
        intro eq
        have g1 : acked.congestion.recover.val ≤ acked.send.una.val - 1 := guard
        have g2 : acked.send.una.val < acked.send.max.val := flight
        have g3 : selected.congestion.recover.val + 1 = acked.send.max.val := recEnd
        have g4 : acked.congestion.recover.val = before.congestion.recover.val := by rw [e]
        have g5 : selected.congestion.recover.val = before.congestion.recover.val := by rw [eq]
        have g6 : 0 < acked.send.una.val := by
          rw [aUna]; split
          · omega
          · exact unaPos
        omega
      · exact Or.inr (Or.inl (fun f => nf (kp.recovery_kept.trans f)))
  · rcases outcome with same | entryFacts
    · intro l; rw [same.congestion]; exact aLost (kp.lostP hb) (same.resend.symm.trans l)
    · obtain ⟨_, _, rec⟩ := entryFacts.recovery
      intro l; change selected.incarnation.resend = .Lost at l
      have first' : selected.incarnation.resend = .First := rec.first_owed
      rw [first'] at l; cases l

end Stage

end TcpLayerTopAckStageRetx
