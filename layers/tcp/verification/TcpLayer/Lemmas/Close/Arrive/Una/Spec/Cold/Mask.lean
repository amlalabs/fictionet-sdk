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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopCloseArriveUnaSpec: ColdMaskSound and coldRx from the row fields -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUnaSpec

section ConnUna
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem coldMaskSound_of_fields {c c' : conn.Conn B E}
    (hc : ColdMaskSound c)
    (h1 : c'.tos = c.tos) (h2 : c'.hop_limit = c.hop_limit) (h3 : c'.ecn = c.ecn)
    (h4 : c'.agreed = c.agreed) (h5 : c'.send_cold.urgent_active = c.send_cold.urgent_active)
    (h6 : c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end)
    (h7 : (match c'.congestion.recovery with | .Fast => true | _ => false) = true →
          (match c.congestion.recovery with | .Fast => true | _ => false) = true)
    (hTimeout : c'.congestion.recovery = .Timeout → c.congestion.recovery = .Timeout)
    (h8 : c'.state = c.state) (h9 : c'.send.window = c.send.window)
    (h10 : c'.early.len = c.early.len) (h11 : c'.settings.algorithm = c.settings.algorithm)
    (h12 : c'.sacked.len = c.sacked.len) (h13 : c'.reopen.from_tw = c.reopen.from_tw)
    (h14 : c'.retrans.r1_advised = true → c.retrans.r1_advised = true)
    (h15 : c'.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled)
    (h16 : c'.cold_mask = c.cold_mask)
    (hdups : 0 < c'.send_cold.sack_dups.val → 0 < c.send_cold.sack_dups.val) :
    ColdMaskSound c' := by
  constructor
  · intro htx
    rw [h16]; apply hc.1
    unfold coldTx at htx ⊢
    rw [h1, h2, h3, h4, h5, h6, h8, h9, h10, h11] at htx
    cases hrec' : c'.congestion.recovery with
    | Fast =>
      have hrf : (match c.congestion.recovery with | .Fast => true | _ => false) = true := h7 (by simp [hrec'])
      cases hrc : c.congestion.recovery <;> simp_all
    | Timeout =>
      simp [hrec', hTimeout hrec']
    | None =>
      simp only [hrec', Bool.or_false] at htx
      cases hrec : c.congestion.recovery <;> simp_all
  · intro hrx
    rw [h16]; apply hc.2
    unfold coldRx at hrx ⊢
    rw [h5, h6, h12, h13, h3, h4, h11, h15] at hrx
    by_cases hsd : 0 < c'.send_cold.sack_dups.val
    · have := hdups hsd; simp [this]
    · simp only [decide_eq_false hsd, Bool.or_false] at hrx
      by_cases hr1 : c'.retrans.r1_advised = true
      · have := h14 hr1; simp [this]
      · simp only [Bool.eq_false_iff.mpr hr1, Bool.or_false] at hrx
        cases hrec' : c'.congestion.recovery with
        | Fast =>
          have hrf : (match c.congestion.recovery with | .Fast => true | _ => false) = true := h7 (by simp [hrec'])
          cases hrc : c.congestion.recovery <;> simp_all
        | None | Timeout =>
          simp only [hrec', Bool.or_false] at hrx
          cases hrec : c.congestion.recovery <;> cases c.retrans.r1_advised <;>
            cases (decide (0 < c.send_cold.sack_dups.val)) <;> simp_all

theorem coldRx_false_of_mask_zero {c : conn.Conn B E}
    (hcms : ColdMaskSound c) (h0 : (c.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8) :
    coldRx c = false := by
  by_contra h
  have ht : coldRx c = true := by cases hx : coldRx c <;> simp_all
  have hne := hcms.2 ht
  have hv : (c.incarnation.cold_mask.val &&& conn.COLD_RX.val) = (c.incarnation.cold_mask &&& conn.COLD_RX).val :=
    (BitVec.toNat_and c.incarnation.cold_mask.bv conn.COLD_RX.bv).symm
  rw [hv, h0] at hne
  exact hne rfl

end ConnUna

end TcpLayerTopCloseArriveUnaSpec
