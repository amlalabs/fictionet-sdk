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
import TcpLayer.Lemmas.AckStage.Retx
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

/-! # The first resend across the ACK stage (`TcpLayerTopAckStageFirst`)

When the ACK stage of `arrive_ack_with` leaves `resend = First` (the first unacknowledged
segment is owed again):

* an ACK of new data in fast recovery (`recovery_acked`): without SACK the partial ACK owes it
  exactly when SND.UNA is at or past `HighRxt` (RFC 6582 section 3.2 step 3); with SACK a first
  resend already owed stays owed (`sack_recovery` returns early); outside fast recovery the ACK
  path never writes the resend, so it was owed before;
* an ACK that does not advance and enters no recovery keeps the resend, `HighRxt` and the
  recovery state;
* an entry to fast recovery (`duplicate`'s fast retransmit, `enter_sack_recovery`) writes
  `HighRxt = SND.UNA`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopAckStageGate
open TcpLayerTopAckStageRetx

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAckStageFirst

open TcpLayerArrive (ok_inj bind_ok_inv)

variable {B E : Type}

/-- `HighRxt`, the resend owed, the recovery state and SND.UNA kept. -/
structure FK (x d : conn.Conn B E) : Prop where
  recovery : RK x d
  una_kept : d.send.una = x.send.una

theorem FK.refl (x : conn.Conn B E) : FK x x := { recovery := RK.refl x, una_kept := rfl }

theorem FK.trans {x y z : conn.Conn B E} (h1 : FK x y) (h2 : FK y z) : FK x z :=
  { recovery := h1.recovery.trans h2.recovery, una_kept := h2.una_kept.trans h1.una_kept }

theorem Keeps.fk {x d : conn.Conn B E} (h : Keeps x d) : FK x d :=
  { recovery := Keeps.rk h, una_kept := congrArg (fun s : conn.Sending => s.una) h.send }

theorem SampleKeeps.fk {x d : conn.Conn B E} (h : SampleKeeps x d) : FK x d :=
  { recovery := SampleKeeps.rk h, una_kept := congrArg (fun s : conn.Sending => s.una) h.send }

/-- A first resend owed after an ACK of new data: in fast recovery, and owed before or with
`HighRxt` at or below SND.UNA; or owed before, outside fast recovery. -/
def FirstA (x d : conn.Conn B E) : Prop :=
  d.incarnation.resend = .First →
    (d.congestion.recovery = .Fast ∧
      (x.incarnation.resend = .First ∨ d.send_cold.rxt.val ≤ d.send.una.val)) ∨
    (x.congestion.recovery ≠ .Fast ∧ x.incarnation.resend = .First)

theorem FirstA.pre {x y d : conn.Conn B E} (k : RK x y) (h : FirstA y d) : FirstA x d := by
  intro hf
  rcases h hf with ⟨f, e⟩ | ⟨nf, e⟩
  · exact Or.inl ⟨f, e.imp (fun e' => by rw [← k.resend_kept]; exact e') id⟩
  · exact Or.inr ⟨fun f => nf (k.recovery_kept.trans f), by rw [← k.resend_kept]; exact e⟩

theorem FirstA.post {x d e : conn.Conn B E} (h : FirstA x d) (k : FK d e) : FirstA x e := by
  intro hf
  have hfd : d.incarnation.resend = .First := by rw [← k.recovery.resend_kept]; exact hf
  rcases h hfd with ⟨f, e'⟩ | r
  · refine Or.inl ⟨k.recovery.recovery_kept.trans f, e'.imp id (fun le => ?_)⟩
    rw [k.recovery.rxt_kept, k.una_kept]; exact le
  · exact Or.inr r

section Steps
variable (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem refresh_fk (x d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : FK x d := by
  obtain ⟨m, rfl, -⟩ := refresh_gate iR iM eR eM x d h
  exact { recovery := { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }, una_kept := rfl }

theorem ep_round_ack_fk (x d : conn.Conn B E) (ack : U64)
    (h : arrive.Conn.ep_round_ack iR iM eR eM x ack = ok d) : FK x d := by
  obtain ⟨cnt, rfl, -⟩ := ep_round_ack_gate iR iM eR eM x d ack h
  exact { recovery := { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }, una_kept := rfl }

theorem clear_limited_fk (x d : conn.Conn B E)
    (h : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) : FK x d := by
  rewrite [conn.Conn.clear_limited_transmit_eq] at h
  simp only [lift, bind_ok] at h
  split at h <;> (rw [← ok_inj h]; exact { recovery := { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }, una_kept := rfl })

theorem finish_fk (x d : conn.Conn B E) (ack : U64)
    (h : arrive.Conn.finish_fast_recovery iR iM eR eM x ack = ok d) : FK x d := by
  obtain ⟨endEst, rfl, -⟩ := TcpLayerArrive.finish_fast_recovery_result iR iM eR eM x d ack h
  exact { recovery := { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }, una_kept := rfl }

/-- `recovery_acked`: a first resend is owed after it only in fast recovery, and then it was
owed before (SACK repair) or SND.UNA is at or past `HighRxt` (the partial ACK without SACK). -/
theorem recovery_acked_first (x d : conn.Conn B E)
    (h : arrive.Conn.recovery_acked iR iM eR eM x = ok d)
    (hf : d.incarnation.resend = .First) :
    d.congestion.recovery = .Fast ∧
      (x.incarnation.resend = .First ∨ d.send_cold.rxt.val ≤ d.send.una.val) := by
  obtain ⟨notFast, partialCase, sackCase⟩ := TcpLayerArrive.recovery_acked_cases iR iM eR eM x d h
  by_cases hfa : x.incarnation.congestion.recovery = .Fast
  · by_cases hp : x.incarnation.congestion.repair = .Partial
    · have hd := partialCase hfa hp
      subst hd
      refine ⟨hfa, Or.inr ?_⟩
      have hf' : (if x.incarnation.send.una >= x.incarnation.send_cold.rxt then conn.Resend.First
          else conn.Resend.No) = conn.Resend.First := hf
      show x.incarnation.send_cold.rxt.val ≤ x.incarnation.send.una.val
      split at hf'
      · rename_i hc
        simp only [ge_iff_le, UScalar.le_equiv] at hc
        exact hc
      · cases hf'
    · have hs : x.incarnation.congestion.repair = .Sack := by
        cases r : x.incarnation.congestion.repair
        · exact absurd r hp
        · rfl
      have sackFacts := sack_recovery_gate iR iM eR eM x d (sackCase hfa hs)
      exact ⟨sackFacts.recovery.trans hfa, Or.inl (sackFacts.first_owed.mp hf)⟩
  · have hd := notFast hfa
    subst hd
    cases hf

/-- `recovery_ack`, the hot path's ACK of new data in fast recovery. -/
theorem recovery_ack_first (y d : conn.Conn B E) (acked ack : U64)
    (h : arrive.Conn.recovery_ack iR iM eR eM y acked ack = ok d)
    (hf : d.incarnation.resend = .First) :
    d.congestion.recovery = .Fast ∧
      (y.incarnation.resend = .First ∨ d.send_cold.rxt.val ≤ d.send.una.val) := by
  unfold arrive.Conn.recovery_ack at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  have k1 := ep_round_ack_rk iR iM eR eM y y1 ack hy1
  obtain ⟨c, hc, h⟩ := bind_ok_inv h
  obtain ⟨d1, hd1, h⟩ := bind_ok_inv h
  have f1 := recovery_acked_first iR iM eR eM _ d1 hd1
  have pre : ∀ e : y1.incarnation.resend = .First, y.incarnation.resend = .First :=
    fun e => by rw [← k1.resend_kept]; exact e
  by_cases over : ack > y.incarnation.congestion.recover
  · simp only [over, ↓reduceIte] at h
    obtain ⟨fin, hfin, h⟩ := bind_ok_inv h
    have k2 := finish_fk iR iM eR eM d1 fin ack hfin
    have k3 := refresh_fk iR iM eR eM fin d h
    have k23 := k2.trans k3
    obtain ⟨f, e⟩ := f1 (by rw [← k23.recovery.resend_kept]; exact hf)
    refine ⟨k23.recovery.recovery_kept.trans f, e.imp pre (fun le => ?_)⟩
    rw [k23.recovery.rxt_kept, k23.una_kept]; exact le
  · simp only [over, ↓reduceIte] at h
    obtain rfl := (ok_inj h).symm
    obtain ⟨f, e⟩ := f1 hf
    exact ⟨f, e.imp pre id⟩

/-- `advance_una_cold`, the cold path of an ACK of new data. -/
theorem advance_una_cold_first (y d : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (ece : Bool)
    (h : arrive.Conn.advance_una_cold iR iM eR eM y una ack acked stamps ece = ok d) :
    FirstA y d := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have kc := clear_limited_fk iR iM eR eM y cleared clearRun
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have k1 : FK y x1 := by
    have kept := SampleKeeps.fk (sample_from_ack_keeps iR iM eR eM _ x1 stamps ack hx1)
    exact kc.trans {
      recovery := {
        rxt_kept := kept.recovery.rxt_kept, resend_kept := kept.recovery.resend_kept
        recovery_kept := kept.recovery.recovery_kept }
      una_kept := kept.una_kept }
  obtain ⟨⟨r1, wf⟩, hrw, h⟩ := bind_ok_inv h
  have hr : r1 = x1.incarnation.congestion.recovery ∧
      (wf = true ↔ x1.incarnation.congestion.recovery = .Fast) := by
    cases hx : x1.incarnation.congestion.recovery <;> rw [hx] at hrw <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrw) <;> simp
  obtain ⟨hr1, hwf⟩ := hr
  subst hr1
  dsimp only at h
  obtain ⟨x3, hx3, h⟩ := bind_ok_inv h
  have k3 : FK x1 x3 := by
    split at hx3
    · have kept := ep_round_ack_fk iR iM eR eM _ x3 ack hx3
      exact {
        recovery := {
          rxt_kept := kept.recovery.rxt_kept
          resend_kept := kept.recovery.resend_kept
          recovery_kept := kept.recovery.recovery_kept
        }
        una_kept := kept.una_kept
      }
    · rw [← ok_inj hx3]; exact { recovery := { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }, una_kept := rfl }
  obtain ⟨x4, hx4, h⟩ := bind_ok_inv h
  -- after the congestion update: `HighRxt` and SND.UNA kept; in fast recovery the first
  -- resend as `recovery_acked` leaves it, else the resend kept
  have s4 : x4.send_cold.rxt = x3.send_cold.rxt ∧ x4.send.una = x3.send.una ∧
      (wf = true → x4.incarnation.resend = .First →
        x4.congestion.recovery = .Fast ∧
          (x3.incarnation.resend = .First ∨ x4.send_cold.rxt.val ≤ x4.send.una.val)) ∧
      (wf = false → x4.incarnation.resend = x3.incarnation.resend) := by
    cases ece <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx4
    · obtain ⟨x5', hx5', hx4⟩ := bind_ok_inv hx4
      have k5 : x5'.incarnation.resend = x3.incarnation.resend ∧
          x5'.send_cold = x3.send_cold ∧ x5'.send = x3.send := by
        split at hx5'
        · obtain ⟨_, _, hx5'⟩ := bind_ok_inv hx5'
          rw [← ok_inj hx5']; exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨s, a, b, -⟩ := advance_una_cubic_keeps iR iM eR eM _ _ _ _ _ hx5'
          exact ⟨a, b, s⟩
      cases wf <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx4
      · rw [← ok_inj hx4]
        exact ⟨by rw [k5.2.1], by rw [k5.2.2], fun e => (by cases e), fun _ => k5.1⟩
      · obtain ⟨a1, -, -⟩ := recovery_acked_retx iR iM eR eM _ _ hx4
        have ackFacts := recovery_acked_gate iR iM eR eM _ _ hx4
        have f := recovery_acked_first iR iM eR eM _ _ hx4
        refine ⟨by rw [a1, k5.2.1], by rw [ackFacts.send, k5.2.2], fun _ hf => ?_, fun e => by cases e⟩
        obtain ⟨f1, e⟩ := f hf
        exact ⟨f1, e.imp (fun e' => by rw [← k5.1]; exact e') id⟩
    · cases wf <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx4
      · rw [← ok_inj hx4]
        exact ⟨rfl, rfl, fun e => (by cases e), fun _ => rfl⟩
      · by_cases over : ack > x1.incarnation.congestion.recover
        · simp only [over, ↓reduceIte] at hx4
          obtain ⟨_, _, hx4⟩ := bind_ok_inv hx4
          obtain ⟨_, _, hx4⟩ := bind_ok_inv hx4
          rw [← ok_inj hx4]
          exact ⟨rfl, rfl, fun _ l => (by cases l), fun e => by cases e⟩
        · simp only [over, ↓reduceIte] at hx4
          obtain ⟨_, _, hx4⟩ := bind_ok_inv hx4
          obtain ⟨_, _, hx4⟩ := bind_ok_inv hx4
          obtain ⟨a1, -, -⟩ := recovery_acked_retx iR iM eR eM _ _ hx4
          have ackFacts := recovery_acked_gate iR iM eR eM _ _ hx4
          have f := recovery_acked_first iR iM eR eM _ _ hx4
          exact ⟨a1, by rw [ackFacts.send], fun _ hf => f hf, fun e => by cases e⟩
  obtain ⟨s4rxt, s4una, s4fast, s4keep⟩ := s4
  obtain ⟨x5, hx5, h⟩ := bind_ok_inv h
  have k5 : FK x4 x5 := by
    split at hx5
    · have kept := finish_fk iR iM eR eM x4 x5 ack hx5
      exact {
        recovery := {
          rxt_kept := kept.recovery.rxt_kept
          resend_kept := kept.recovery.resend_kept
          recovery_kept := kept.recovery.recovery_kept
        }
        una_kept := kept.una_kept
      }
    · obtain ⟨_, _, hx5⟩ := bind_ok_inv hx5
      rw [← ok_inj hx5]
      exact { recovery := { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }, una_kept := rfl }
  have k6 := refresh_fk iR iM eR eM x5 d h
  have k56 := k5.trans k6
  have k13 := k1.trans k3
  intro hf
  have hf4 : x4.incarnation.resend = .First := by rw [← k56.recovery.resend_kept]; exact hf
  cases wf
  · right
    have h3 : x3.incarnation.resend = .First := by rw [← s4keep rfl]; exact hf4
    exact ⟨fun f => absurd (hwf.mpr (k1.recovery.recovery_kept.trans f)) (by simp),
      by rw [← k13.recovery.resend_kept]; exact h3⟩
  · left
    obtain ⟨f4, e⟩ := s4fast rfl hf4
    refine ⟨k56.recovery.recovery_kept.trans f4, e.imp (fun e3 => by rw [← k13.recovery.resend_kept]; exact e3) (fun le => ?_)⟩
    rw [k56.recovery.rxt_kept, k56.una_kept]; exact le

/-- `advance_una_inner`, an ACK of new data. -/
theorem advance_una_inner_first (x d : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (ece : Bool) (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps ece = ok d) :
    FirstA x d := by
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
  have s1 : FirstA y x1 := by
    split at hx1
    · exact advance_una_cold_first iR iM eR eM y x1 _ ack _ stamps ece hx1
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
        intro hf
        have h2 : x2.incarnation.resend = .First := hf
        exact Or.inr ⟨fun f => absurd (hb.mpr (k2.recovery_kept.trans f)) (by simp),
          by rw [← k2.resend_kept]; exact h2⟩
      · intro hf
        obtain ⟨f1, e⟩ := recovery_ack_first iR iM eR eM _ x1 _ ack hx1 hf
        exact Or.inl ⟨f1, e.imp (fun e' => by rw [← k2.resend_kept]; exact e') id⟩
  have tail : FK x1 d := by
    split at h
    · split at h
      · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
        rw [← ok_inj h]
        have kept := Keeps.fk (set_retransmit_keeps iR iM eR eM _ x2 _ hx2)
        exact {
          recovery := {
            rxt_kept := kept.recovery.rxt_kept
            resend_kept := kept.recovery.resend_kept
            recovery_kept := kept.recovery.recovery_kept
          }
          una_kept := kept.una_kept
        }
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
            rw [← ok_inj h]
            have kept := Keeps.fk (set_retransmit_keeps iR iM eR eM _ x2 _ hx2)
            exact {
              recovery := {
                rxt_kept := kept.recovery.rxt_kept
                resend_kept := kept.recovery.resend_kept
                recovery_kept := kept.recovery.recovery_kept
              }
              una_kept := kept.una_kept
            }
          · rw [← ok_inj h]; exact { recovery := { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }, una_kept := rfl }
        · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
          rw [← ok_inj h]
          have kept := Keeps.fk (set_retransmit_keeps iR iM eR eM _ x2 _ hx2)
          exact {
            recovery := {
              rxt_kept := kept.recovery.rxt_kept
              resend_kept := kept.recovery.resend_kept
              recovery_kept := kept.recovery.recovery_kept
            }
            una_kept := kept.una_kept
          }
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
      have k2 : FK x1 x2 := by
        split at hx2 <;> (try split at hx2) <;> (try split at hx2) <;> (try split at hx2) <;>
          first
          | (rw [← ok_inj hx2]; exact { recovery := { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }, una_kept := rfl })
          | (have kept := Keeps.fk (set_retransmit_keeps iR iM eR eM _ x2 _ hx2)
             exact {
               recovery := {
                 rxt_kept := kept.recovery.rxt_kept
                 resend_kept := kept.recovery.resend_kept
                 recovery_kept := kept.recovery.recovery_kept
               }
               una_kept := kept.una_kept
             })
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h <;> (rw [← ok_inj h]; exact k2.trans { recovery := { rxt_kept := rfl, resend_kept := rfl, recovery_kept := rfl }, una_kept := rfl })
  exact (s1.pre ky).post tail

/-- `duplicate`, a duplicate ACK: a first resend owed after it was owed before, or the row
entered fast recovery from outside it; and outside fast recovery after it, `HighRxt` is kept. -/
theorem duplicate_kept (x d : conn.Conn B E) (window : U16) (ece newSack : Bool)
    (hmss : x.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.duplicate iR iM eR eM x window ece newSack = ok d) :
    (d.incarnation.resend = .First →
      x.incarnation.resend = .First ∨
        (x.congestion.recovery ≠ .Fast ∧ d.congestion.recovery = .Fast)) ∧
      (d.congestion.recovery ≠ .Fast → d.send_cold.rxt = x.send_cold.rxt) := by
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
      have sackFacts := sack_recovery_gate iR iM eR eM _ d h
      exact ⟨fun df => Or.inl (by rw [← k1.resend_kept]; exact sackFacts.first_owed.mp df), fun _ => a1.trans k1.rxt_kept⟩
    · simp only [both, Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact ⟨fun df => Or.inl (by rw [← k1.resend_kept]; exact df), fun _ => k1.rxt_kept⟩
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
        (resend ≠ .First → c.recovery = s1.incarnation.congestion.recovery) ∧
        (resend = .First → c.recovery = .Fast) := by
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
        exact ⟨fun f e => (hiff.mp e).1 f, fun e => (hkeep e).2, fun e => (hfirst e).1⟩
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
        exact ⟨fun f e => (hiff.mp e).1 f, fun e => (hkeep e).2, fun e => (hfirst e).1⟩
    obtain ⟨resFast, resKeep, resEnter⟩ := hres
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
        (resend = .First → wf = false → self3.incarnation.resend = .First) ∧
        (resend = .First → self3.congestion.recovery = self2.congestion.recovery) := by
      split at hself3
      · rename_i bt
        have rf : resend = .First := hbv.mp bt
        have wff : wf = false := by
          cases wf
          · rfl
          · exact absurd rf (resFast (hwf.mp rfl))
        subst wff
        obtain ⟨self4, h4, hself3⟩ := bind_ok_inv hself3
        obtain ⟨-, c42, c43, -⟩ := clear_limited_gate iR iM eR eM _ self4 h4
        obtain ⟨self5, h5, hself3⟩ := bind_ok_inv hself3
        simp only [Bool.false_eq_true, ↓reduceIte] at h5
        obtain ⟨-, d52, -, d54, -⟩ := init_budget_gate iR iM eR eM _ self5 _ _ _ h5
        obtain ⟨self6, h6, hself3⟩ := bind_ok_inv hself3
        simp only [Bool.false_eq_true, ↓reduceIte] at h6
        obtain ⟨-, d62, -, -, d65, -⟩ := cap_successive_loss_gate iR iM eR eM _ self6 _ _ _ h6
        obtain ⟨self7, h7, hself3⟩ := bind_ok_inv hself3
        have k7 : self7.congestion.recovery = self6.congestion.recovery := by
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
        exact ⟨fun nf => absurd rf nf, fun _ _ => rfl, fun _ =>
          k7.trans (d65.trans ((congrArg (fun c : congestion.Congestion => c.recovery) d54).trans
            (congrArg (fun c : congestion.Congestion => c.recovery) c43)))⟩
      · rename_i bf
        rw [← ok_inj hself3]
        exact ⟨fun _ => rfl, fun rf => absurd (hbv.mpr rf) bf, fun _ => rfl⟩
    obtain ⟨eq3, ent3, rec3⟩ := h3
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
    have entered : resend = .First → self3.congestion.recovery = .Fast := fun rf => by
      rw [rec3 rf, cg2, hc2']; exact resEnter rf
    refine ⟨fun df => ?_, fun dnf => ?_⟩
    · by_cases rf : resend = .First
      · have wff : wf = false := by
          cases wf
          · rfl
          · exact absurd rf (resFast (hwf.mp rfl))
        refine Or.inr ⟨fun xf => ?_, by rw [frec]; exact entered rf⟩
        exact absurd (hwf.mpr (s1rec.trans xf)) (by rw [wff]; simp)
      · have s3 := eq3 rf
        have h3f : self3.incarnation.resend = .First := ffirst.mp df
        rw [s3, r2e, k1.resend_kept] at h3f
        exact Or.inl h3f
    · have nf3 : self3.congestion.recovery ≠ .Fast := fun f => dnf (frec.trans f)
      by_cases rf : resend = .First
      · exact absurd (entered rf) nf3
      · rw [fsame nf3, eq3 rf, rxt2, k1.rxt_kept]

/-- `enter_sack_recovery` changes nothing, or writes `HighRxt = SND.UNA`. -/
theorem enter_sack_rxt (x d : conn.Conn B E) (ece adv : Bool)
    (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece adv = ok d) :
    d = x ∨ d.send_cold.rxt = x.send.una := by
  unfold arrive.Conn.enter_sack_recovery at h
  obtain ⟨⟨r, b⟩, hrb, h⟩ := bind_ok_inv h
  have hr : r = x.incarnation.congestion.recovery ∧
      (b = true ↔ x.incarnation.congestion.recovery = .None) := by
    cases hx : x.incarnation.congestion.recovery <;> rw [hx] at hrb <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb) <;> simp
  obtain ⟨hr1, hb⟩ := hr
  subst hr1
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · exact Or.inl (ok_inj h).symm
  obtain ⟨i, _, h⟩ := bind_ok_inv h
  split at h
  · exact Or.inl (ok_inj h).symm
  split at h
  · exact Or.inl (ok_inj h).symm
  obtain ⟨i1, _, h⟩ := bind_ok_inv h
  split at h
  · exact Or.inl (ok_inj h).symm
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  obtain ⟨flight, _, h⟩ := bind_ok_inv h
  obtain ⟨df, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨c, c1⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨c2, _, h⟩ := bind_ok_inv h
  obtain ⟨self1, h1, h⟩ := bind_ok_inv h
  obtain ⟨self2, h2, h⟩ := bind_ok_inv h
  obtain ⟨self3, h3, h⟩ := bind_ok_inv h
  obtain ⟨i2, _, h⟩ := bind_ok_inv h
  obtain ⟨self4, h4, h⟩ := bind_ok_inv h
  obtain ⟨⟨e, b1⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨es, _, h⟩ := bind_ok_inv h
  obtain ⟨m, rfl, bit⟩ := refresh_gate iR iM eR eM _ d h
  exact Or.inr rfl

end Steps

/-- The run of three nested conditions with one fallback is the guarded run or the fallback. -/
theorem ite3 {α : Type} {c1 c2 c3 : Prop} [Decidable c1] [Decidable c2] [Decidable c3]
    {a b : Result α} {r : α}
    (h : (if c1 then if c2 then if c3 then a else b else b else b) = ok r) :
    a = ok r ∨ b = ok r := by
  split_ifs at h <;> first | exact Or.inl h | exact Or.inr h

section Stage
variable (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

open TcpLayerTopCloseArriveAckSyncSpec in
/-- **A first resend owed after the ACK stage.** Either the stage entered fast recovery
(`HighRxt` = SND.UNA after it; on an ACK of new data the old `recover` is below it, else the row
was outside fast recovery); or `HighRxt` and `recover` are kept and: the ACK did not advance, the resend was
owed before and the recovery state is kept; or the ACK advanced and the row is in fast recovery
with the resend owed before or `HighRxt` at or below the new SND.UNA; or the ACK advanced and
the resend was owed before, outside fast recovery. -/
theorem AckSackStage.first {lwE : PoolProofs.Lawful eR eM} {before row : conn.Conn B E}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (stage : AckSackStage iR iM eR eM lwE before row seg ack sack sack_len)
    (mss : before.congestion.mss.val ≤ 65535) (unaPos : 0 < before.send.una.val)
    (hf : row.incarnation.resend = .First) :
    (row.congestion.recovery = .Fast ∧
      row.send_cold.rxt = (if before.send.una.val < ack.val then ack else before.send.una) ∧
      (before.send.una.val < ack.val → before.congestion.recover.val < ack.val) ∧
      (¬ before.send.una.val < ack.val → before.congestion.recovery ≠ .Fast)) ∨
    (row.send_cold.rxt = before.send_cold.rxt ∧
      row.congestion.recover = before.congestion.recover ∧
      ((¬ before.send.una.val < ack.val ∧ before.incarnation.resend = .First ∧
          row.congestion.recovery = before.congestion.recovery) ∨
        (before.send.una.val < ack.val ∧
          ((row.congestion.recovery = .Fast ∧
              (before.incarnation.resend = .First ∨ row.send_cold.rxt.val ≤ ack.val)) ∨
            (before.congestion.recovery ≠ .Fast ∧ before.incarnation.resend = .First))))) := by
  unfold AckSackStage at stage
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
  have pMss : prepared.congestion.mss.val ≤ 65535 := by rw [frame.mss_kept]; exact mss
  have kr : RK selected row :=
    { rxt_kept := by rw [rCold], resend_kept := rRes, recovery_kept := by rw [rowCong] }
  have selF : selected.incarnation.resend = .First := by rw [← rRes]; exact hf
  rcases outcome with same | entryFacts
  · -- no SACK entry
    have kr' : RK acked row := by rw [← same]; exact kr
    have selF' : acked.incarnation.resend = .First := by rw [← same]; exact selF
    by_cases adv : before.send.una.val < ack.val
    · have fa := advance_una_inner_first iR iM eR eM _ _ _ _ _ (advSpec adv).1
      obtain ⟨rx, -⟩ := advance_una_inner_retx iR iM eR eM _ _ _ _ _ (advSpec adv).1
      have aU : acked.send.una = ack := by simpa only [adv, ↓reduceIte] using aUna
      refine Or.inr ⟨kr'.rxt_kept.trans (rx.trans kp.rxt_kept),
        by rw [rowCong, same, (advSpec adv).2.1], Or.inr ⟨adv, ?_⟩⟩
      rcases fa selF' with ⟨f, e⟩ | ⟨nf, e⟩
      · refine Or.inl ⟨kr'.recovery_kept.trans f, e.imp (fun e' => by rw [← kp.resend_kept]; exact e')
          (fun le => ?_)⟩
        rw [kr'.rxt_kept]; rw [aU] at le; exact le
      · exact Or.inr ⟨fun f => nf (kp.recovery_kept.trans f), by rw [← kp.resend_kept]; exact e⟩
    · by_cases en : DuplicateAckEntry prepared seg ack
      · -- the duplicate ACK's fast retransmit
        have dupOut := (nadvSpec adv).1
        dsimp only [AckDuplicateOutcome] at dupOut
        obtain ⟨-, -, -, fresh, -⟩ := dupOut
        obtain ⟨-, -, rxtE, -, fastE, -⟩ := fresh en.1 en.2
        refine Or.inl ⟨kr'.recovery_kept.trans fastE, ?_, fun a => absurd a adv,
          fun _ f => en.2.2.2.1 (kp.recovery_kept.trans f)⟩
        rw [kr'.rxt_kept, rxtE, pUna]
        simp only [adv, ↓reduceIte]
      · obtain ⟨recoverK, recovK⟩ := (nadvSpec adv).2 en
        have kept : (acked.incarnation.resend = .First → prepared.incarnation.resend = .First) ∧
            acked.send_cold.rxt = prepared.send_cold.rxt := by
          by_cases test : duplicateAckTest prepared seg ack = true
          · obtain ⟨ns, drun, _⟩ := (dupRun adv).1 test
            obtain ⟨p1, p2⟩ := duplicate_kept iR iM eR eM prepared acked _ _ _ pMss drun
            obtain ⟨d1, -⟩ := duplicate_retx iR iM eR eM prepared acked _ _ _ pMss drun
            refine ⟨fun af => (p1 af).elim id
              (fun nf => absurd (recovK.symm.trans nf.2) nf.1), ?_⟩
            by_cases pf : prepared.congestion.recovery = .Fast
            · exact d1.elim id (fun nf => absurd pf nf)
            · exact p2 (fun f => pf (recovK.symm.trans f))
          · have e := (dupRun adv).2 test
            subst e
            exact ⟨id, rfl⟩
        exact Or.inr ⟨kr'.rxt_kept.trans (kept.2.trans kp.rxt_kept),
          by rw [rowCong, same, recoverK]; exact frame.recover_kept,
          Or.inl ⟨adv, by rw [← kp.resend_kept]; exact kept.1 selF', kr'.recovery_kept.trans (recovK.trans kp.recovery_kept)⟩⟩
  · have noneRec := entryFacts.recovery.idle
    have guard := entryFacts.recovery.guard
    have flight := entryFacts.recovery.flight
    have fast := entryFacts.recovery.fast
    have first := entryFacts.recovery.first_owed
    have sendEq := entryFacts.recovery.send
    have recEnd := entryFacts.recovery.boundary
    -- the SACK loss entry
    have rx : selected = acked ∨ selected.send_cold.rxt = acked.send.una := by
      rcases ite3 sackRun with e | e
      · exact enter_sack_rxt iR iM eR eM _ _ _ _ e
      · exact Or.inl (ok_inj e).symm
    have rx' : selected.send_cold.rxt = acked.send.una := by
      rcases rx with e | e
      · rw [e] at fast
        have f' : acked.congestion.recovery = .Fast := fast
        rw [noneRec] at f'
        cases f'
      · exact e
    refine Or.inl ⟨kr.recovery_kept.trans fast, by rw [kr.rxt_kept, rx', aUna], fun adv => ?_, fun nadv bf => ?_⟩
    · have g1 : acked.congestion.recover.val ≤ acked.send.una.val - 1 := guard
      have g4 : acked.congestion.recover.val = before.congestion.recover.val := by
        rw [(advSpec adv).2.1]
      have g6 : acked.send.una.val = ack.val := by
        rw [aUna]; simp only [adv, ↓reduceIte]
      omega
    · have pf : prepared.congestion.recovery = .Fast := kp.recovery_kept.trans bf
      by_cases en : DuplicateAckEntry prepared seg ack
      · exact en.2.2.2.1 pf
      · have e := ((nadvSpec nadv).2 en).2
        rw [noneRec, pf] at e
        cases e

end Stage

end TcpLayerTopAckStageFirst
