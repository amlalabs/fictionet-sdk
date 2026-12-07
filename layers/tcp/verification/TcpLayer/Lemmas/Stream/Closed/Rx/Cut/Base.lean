import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceHoldSource
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Cubic.CubicDuplicateAckRfc
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.HandleEceHoldClock
import TcpLayer.Lemmas.SackEcn.HandleEceRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Conn.SetRetransmit

/-! # The ECN-Echo cut's congestion values (`TcpLayerTopStreamClosedRxCutBase`)

RFC 3168 section 6.1.2: an ECN-Echo that cuts (`handle_ece` past its guard) sets cwnd and
ssthresh as on a loss. `handle_ece_cut_cong` reads the bound `StreamClosed`'s `ecn` closure
(`RxClosed`) names from the translated `handle_ece`: cwnd at most `cutCwnd` (Reno
max(cwnd / 2, SMSS), CUBIC max(0.7 FlightSize, SMSS)), ssthresh at most the loss threshold of the
flight, SMSS kept.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStreamClosedRxCutBase

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerTopCloseArriveUnaSpec (isCubic)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The RFC 3168 section 6.1.2 bound on cwnd after a cut, as `RxClosed`'s `ecn` closure reads
it: Reno max(cwnd / 2, SMSS), CUBIC max(0.7 FlightSize, SMSS). -/
def cutCwnd (alg : congestion.Algorithm) (cwnd flight mss : Nat) : Nat :=
  if isCubic alg then max (7 * flight / 10) mss else max (cwnd / 2) mss

/-- A natural number below max(0.7 F, m) (reals, RFC 9438 `β_cubic` = 0.7) is below
max(7 F / 10, m) (natural division). -/
theorem nat_le_beta_max {n F m : Nat}
    (h : (n : ℝ) ≤ max ((F : ℝ) * TcpProtoSpec.Cubic.betaCubic) (m : ℝ)) :
    n ≤ max (7 * F / 10) m := by
  rcases le_total ((F : ℝ) * TcpProtoSpec.Cubic.betaCubic) (m : ℝ) with hm | hm
  · rw [max_eq_right hm] at h
    exact le_max_of_le_right (by exact_mod_cast h)
  · rw [max_eq_left hm] at h
    apply le_max_of_le_left
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h10 : (n : ℝ) * 10 ≤ 7 * F := by
      unfold TcpProtoSpec.Cubic.betaCubic at h; linarith
    exact_mod_cast h10

/-- **The ECN-Echo cut's congestion values** (`handle_ece` past its guard, RFC 3168 section
6.1.2): SMSS kept, cwnd within `cutCwnd` of the flight SND.MAX - SND.UNA, ssthresh at most the
loss threshold of that flight (RFC 5681 equation (4), RFC 9438 section 4.6). Below one SMSS cwnd
is kept and only ssthresh falls. -/
theorem handle_ece_cut_cong {c c' : conn.Conn B E}
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (h : arrive.Conn.handle_ece iR iM eR eM c = ok c')
    (hne : c.send.una.val ≠ c.send.iss.val)
    (h1 : c.ecn.reduced_until.val ≤ c.send.una.val)
    (h2 : c.ecn.reduced_until.val < (TcpLayerTier1.eceDataEnd c.send).val) :
    c'.congestion.mss = c.congestion.mss ∧
      c'.congestion.cwnd.val ≤ cutCwnd c.settings.algorithm c.congestion.cwnd.val
        (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
      c'.congestion.ssthresh.val ≤ lossThresholdFor (isCubic c.settings.algorithm)
        (c.send.max.val - c.send.una.val) c.congestion.mss.val := by
  have hmss : c.congestion.mss.val ≤ 65535 := hwf.1
  obtain ⟨cm, tm, cg, ecn', cb, hrun, -, -, -, -, -, -, -, -, -, -, -, -, hframe⟩ :=
    TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM c hwf
  have hc' := ok_inj (h.symm.trans hrun)
  have hmssEq : c'.congestion.mss = c.congestion.mss := by rw [hc']; exact hframe.mss_kept
  have hcwle : c'.congestion.cwnd.val ≤ c.congestion.cwnd.val := by rw [hc']; exact hframe.cwnd_le
  obtain ⟨-, rc, -⟩ := TcpLayerSackEcn.handle_ece_rfc iR iM eR eM c c' h
  have hne' : c.incarnation.send.una ≠ c.incarnation.send.iss := fun e => hne (congrArg UScalar.val e)
  have h2' : c.incarnation.ecn.reduced_until.val <
      (match c.incarnation.send.fin with
        | .Sent _ => core.num.U64.saturating_sub c.incarnation.send.max 1#u64
        | _ => c.incarnation.send.max).val := by
    exact h2
  obtain ⟨-, -, -, rbig⟩ := rc hne' h1 h2'
  refine ⟨hmssEq, ?_, ?_⟩
  · by_cases hbig : c.congestion.mss.val < c.congestion.cwnd.val
    · obtain ⟨-, -, hreno, hcubic⟩ := rbig hbig
      unfold cutCwnd
      cases halg : c.settings.algorithm
      · rw [(hreno halg).1]; simp [isCubic]
      · obtain ⟨s_rfc, hdec, -, -, -, hcw, -, -⟩ := hcubic halg
        obtain ⟨-, -, hscw, -⟩ := hdec
        rw [hscw] at hcw
        simp only [isCubic, ↓reduceIte]
        exact nat_le_beta_max (by simpa [TcpProtoSpec.Cubic.cubicEceCwnd] using hcw)
    · have hle : c'.congestion.cwnd.val ≤ c.congestion.mss.val := by omega
      unfold cutCwnd
      split <;> exact hle.trans (Nat.le_max_right _ _)
  · by_cases hbig : c.congestion.mss.val < c.congestion.cwnd.val
    · obtain ⟨-, -, hreno, hcubic⟩ := rbig hbig
      cases halg : c.settings.algorithm
      · rw [(hreno halg).2]
        simp only [isCubic, lossThresholdFor, Bool.false_eq_true, ↓reduceIte]
        exact (Nat.min_le_left _ _).trans (Nat.min_le_right _ _)
      · obtain ⟨s_rfc, hdec, -, -, -, -, hss, -⟩ := hcubic halg
        obtain ⟨-, -, -, hsss, -⟩ := hdec
        rw [hsss] at hss
        simp only [isCubic, lossThresholdFor, ↓reduceIte]
        exact nat_le_beta_max (by simpa [TcpProtoSpec.Cubic.cubicSsthresh] using hss)
    · -- at most one SMSS: cwnd kept, ssthresh lowered to at most the loss threshold
      unfold arrive.Conn.handle_ece at h
      rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
      split at h
      · rename_i hg
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hg
        exfalso
        rcases hg with (hi | hl) | hd
        · exact hne' hi
        · exact absurd h1 (Nat.not_le.mpr hl)
        · exact absurd h2 (Nat.not_lt.mpr hd)
      obtain ⟨flight, hflight, h⟩ := bind_ok_inv h
      split at h
      swap
      · rename_i hgt
        exact absurd (show c.incarnation.congestion.cwnd ≤ c.incarnation.congestion.mss from
          Nat.le_of_not_lt hbig) hgt
      obtain ⟨rto, -, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
      obtain ⟨⟨i1, cc1⟩, halgo, h⟩ := bind_ok_inv h
      change conn.Conn.refresh_cold_mask iR iM eR eM _ = ok c' at h
      have hcg := TcpLayerTopDataGeneralGoSameAckFields.refresh_cold_mask_congestion h
      have e1 : self1.incarnation.congestion = c.incarnation.congestion := by
        split at hself1
        · rewrite [conn.Conn.set_retransmit_eq] at hself1
          obtain ⟨_, _, hself1⟩ := bind_ok_inv hself1
          rw [← ok_inj hself1]
        · rw [← ok_inj hself1]
      have flightVal : flight.val = c.send.max.val - c.send.una.val := by
        obtain ⟨f, fRun, fVal⟩ :=
          TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec c.incarnation.send.max c.incarnation.send.una
        have same : congestion.flight c.incarnation.send.una c.incarnation.send.max = ok f := fRun
        rw [same] at hflight
        rw [← ok_inj hflight]; exact fVal
      change c'.incarnation.congestion.ssthresh.val ≤ _
      rw [hcg]
      change i1.val ≤ _
      rw [← flightVal]
      cases halg : c.settings.algorithm <;> rw [halg] at halgo
      · obtain ⟨th, thRun, halgo⟩ := bind_ok_inv halgo
        obtain ⟨i2, i2Run, halgo⟩ := bind_ok_inv halgo
        obtain ⟨i3, i3Run, halgo⟩ := bind_ok_inv halgo
        obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj halgo)
        rw [e1] at thRun
        obtain ⟨th', thRun', thVal⟩ :=
          TcpLayerTopCloseArriveAckSpec.loss_threshold_total_spec flight c.incarnation.congestion.mss hmss
        rw [thRun'] at thRun
        obtain rfl := ok_inj thRun
        rw [TcpEffect.min64_val i3Run, TcpEffect.min64_val i2Run]
        simp only [isCubic, lossThresholdFor, lossThreshold, Bool.false_eq_true, ↓reduceIte]
        rw [← thVal]
        exact (Nat.min_le_left _ _).trans (Nat.min_le_right _ _)
      · obtain ⟨⟨c1, x⟩, hc1, halgo⟩ := bind_ok_inv halgo
        obtain ⟨i2, i2Run, halgo⟩ := bind_ok_inv halgo
        obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj halgo)
        obtain ⟨s_rfc, hdec, -, -, -, -, -, -, hss, -⟩ :=
          TcpLayerCubic.cubic_on_ece_rfc _ _ _ _ flight hc1
        obtain ⟨-, -, -, hsss, -⟩ := hdec
        rw [hsss] at hss
        rw [TcpEffect.min64_val i2Run]
        simp only [isCubic, lossThresholdFor, ↓reduceIte]
        refine (Nat.min_le_right _ _).trans (nat_le_beta_max ?_)
        have hm1 : self1.incarnation.congestion.mss = c.incarnation.congestion.mss := by rw [e1]
        simpa [TcpProtoSpec.Cubic.cubicSsthresh, hm1] using hss

#print axioms handle_ece_cut_cong

end TcpLayerTopStreamClosedRxCutBase
