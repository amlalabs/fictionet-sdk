import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanResend

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj bind_ok_inv)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRoundPlan

section Kind
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## `plan_first` -/

/-- `plan_again` plans the segment at `start` with `text` octets. -/
theorem plan_again_seq (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok p) :
    p.seq = start ∧ p.text = text :=
  TcpEffect.plan_again_fields iR iM eR eM h

/-- `plan_again` carries the FIN when the segment ends at a sent FIN. -/
theorem plan_again_fin_bit (c : conn.Conn B E) (start text at0 : U64) (p : output.Plan)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok p)
    (hfin : c.incarnation.send.fin = .Sent at0) (hat : start.val + text.val = at0.val) :
    p.flags &&& arrive.FIN ≠ 0#u8 := by
  match (TcpEffect.plan_again_effect iR iM eR eM c start text p).mp h with
  | .not_sent hns => exact absurd hfin (hns at0)
  | .sent (finAt := finAt) (endSeq := endSeq) hsf hend =>
    rw [hfin] at hsf
    cases hsf
    have hv := TcpLayerScoreboard.add_ok _ _ _ hend
    have hi' : endSeq = at0 := UScalar.eq_of_val_eq (by rw [hv, hat])
    have hfin_flag : (TcpEffect.planAgainFlags true text &&& arrive.FIN) ≠ 0#u8 := by
      unfold TcpEffect.planAgainFlags TcpEffect.planAgainBaseFlags
      rw [arrive.ACK_eq, arrive.PSH_eq, arrive.FIN_eq]
      by_cases htxt : text > 0#u64 <;> simp [htxt]
    rw [hi', decide_eq_true rfl]
    exact hfin_flag

/-- **`plan_first`'s segment**: it has sequence space (text, or the FIN), and it starts at
SND.UNA unless the scoreboard holds runs (then it starts at the first hole the scoreboard
shows from `HighRxt`). -/
theorem plan_first_shape (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) :
    (0 < pl.text.val ∨ pl.flags &&& arrive.FIN ≠ 0#u8) ∧
      (pl.seq = c.incarnation.send.una ∨ 0 < c.sacked.len.val) := by
  match (TcpEffect.plan_first_effect iR iM eR eM c (some pl)).mp h with
  | .probe .. => exact ⟨Or.inl (show 0 < (1#u64 : U64).val by decide), Or.inl rfl⟩
  | .planned (start := start) (span := hspan) (again_ok := hp) (keep := hkeep) .. =>
    obtain ⟨hseq, -⟩ := plan_again_seq iR iM eR eM _ _ _ pl hp
    have hstart : start = c.incarnation.send.una ∨ 0 < c.sacked.len.val := by
      match hspan with
      | .hole (has_hole := hh) .. =>
        unfold TcpEffect.planFirstHasHole at hh
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        right
        exact hh.1
      | .no_hole .. => left; rfl
    have hnd := (Bool.or_eq_false_iff.mp hkeep).1
    refine ⟨?_, by rw [hseq]; exact hstart⟩
    by_cases ht : pl.text = 0#u64
    · right
      intro h0
      simp [ht, h0] at hnd
    · left
      have : pl.text.val ≠ 0 := fun hv => ht (UScalar.eq_of_val_eq (by rw [hv]; rfl))
      omega

/-- **The first resend owed gives a segment** on a row in fast recovery with something
outstanding, an empty scoreboard, an open send window, a positive data MSS, and text held or our
FIN at SND.UNA. (Without these `plan_first` can give none: a closed window or a data MSS of
zero leaves no octet to send again, and `plan_owed` then runs `plan_new`.) -/
theorem plan_resend_first_some (c : conn.Conn B E)
    (hfirst : c.incarnation.resend = .First)
    (_hfast : c.incarnation.congestion.recovery = .Fast)
    (hlt : c.incarnation.send.una.val < c.incarnation.send.max.val)
    (hboard : c.sacked.len = 0#usize)
    (hwin : 0 < c.incarnation.send.window.val)
    (hmss : ∀ m, output.Conn.data_mss iR iM eR eM c = ok m → 0 < m.val)
    (hheld : c.send_buffer.len.val = 0 →
      ∃ at0 : U64, c.incarnation.send.fin = .Sent at0 ∧ at0.val = c.incarnation.send.una.val) :
    output.Conn.plan_resend iR iM eR eM c ≠ ok none := by
  intro hnone
  match (TcpEffect.plan_resend_effect iR iM eR eM c none).mp hnone with
  | .lost (is_lost := hl) .. => rw [hfirst] at hl; cases hl
  | .first (first_ok := hfirst_ok) .. =>
    match (TcpEffect.plan_first_effect iR iM eR eM c none).mp hfirst_ok with
    | .dropped (mss := m) (start := start) (avail := avail) (availMss := i5) (text := i6)
        (p := p) (mss_ok := hm) (span := hspan) (room_ok := hroom)
        (min1_ok := hi5) (min2_ok := hi6) (again_ok := hp) (dropped := hdrop) .. =>
      have hstart : start = c.incarnation.send.una ∧
          avail.val = min (c.incarnation.send.max.val - c.incarnation.send.una.val)
            c.send_buffer.len.val := by
        match hspan with
        | .hole (has_hole := hh) .. =>
          exfalso
          unfold TcpEffect.planFirstHasHole at hh
          rw [hboard] at hh
          simp at hh
        | .no_hole (sent_ok := hi3) (avail_ok := hi4) .. =>
          refine ⟨rfl, ?_⟩
          rw [TcpEffect.min64_val hi4, TcpLayerScoreboard.sub0_val hi3,
            TcpLayerScoreboard.cast_usize_u64]
      obtain ⟨rfl, havail⟩ := hstart
      unfold TcpEffect.planFirstDropped at hdrop
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt,
        UScalar.lt_equiv, Nat.lt_irrefl, false_and, or_false] at hdrop
      obtain ⟨ht0, hf0⟩ := hdrop
      have hmpos := hmss m hm
      have hroomv := TcpLayerScoreboard.sub0_val hroom
      have hwv : (core.num.U64.saturating_add c.incarnation.send.una c.incarnation.send.window).val =
          min (UScalar.max .U64) (c.incarnation.send.una.val + c.incarnation.send.window.val) :=
        core.num.U64.saturating_add_val_eq _ _
      have hmaxb : c.incarnation.send.max.val ≤ UScalar.max .U64 := by
        have := c.incarnation.send.max.hBounds
        rw [UScalar.max_def]
        simp only [UScalarTy.numBits] at this ⊢
        omega
      have h6 := TcpEffect.min64_val hi6
      have h5 := TcpEffect.min64_val hi5
      obtain ⟨-, htext⟩ := plan_again_seq iR iM eR eM _ _ _ p hp
      have hi6z : i6.val = 0 := by rw [← htext, ht0]; rfl
      have hlen0 : c.send_buffer.len.val = 0 := by omega
      obtain ⟨at0, hat, hatv⟩ := hheld hlen0
      have hbit := plan_again_fin_bit iR iM eR eM c _ i6 at0 p hp hat (by omega)
      exact hbit hf0

end Kind
end TcpLayerTopRoundPlan
