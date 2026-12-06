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
    p.seq = start ∧ p.text = text := by
  unfold output.Conn.plan_again at h
  obtain ⟨fin, -, h⟩ := bind_ok_inv h
  obtain ⟨flags, -, h⟩ := bind_ok_inv h
  split at h
  · simp only [lift, bind_ok] at h
    obtain rfl := ok_inj h
    exact ⟨rfl, rfl⟩
  · obtain rfl := ok_inj h
    exact ⟨rfl, rfl⟩

/-- `plan_again` carries the FIN when the segment ends at a sent FIN. -/
theorem plan_again_fin_bit (c : conn.Conn B E) (start text at0 : U64) (p : output.Plan)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok p)
    (hfin : c.incarnation.send.fin = .Sent at0) (hat : start.val + text.val = at0.val) :
    p.flags &&& arrive.FIN ≠ 0#u8 := by
  unfold output.Conn.plan_again at h
  rw [hfin] at h
  obtain ⟨fin, hfr, h⟩ := bind_ok_inv h
  obtain ⟨i, hi, hfr⟩ := bind_ok_inv hfr
  have hv := TcpLayerScoreboard.add_ok _ _ _ hi
  have hi' : i = at0 := UScalar.eq_of_val_eq (by rw [hv, hat])
  have hfin_t : fin = true := by rw [← ok_inj hfr]; simp [hi']
  subst hfin_t
  obtain ⟨flags, hflags, h⟩ := bind_ok_inv h
  have hfl : flags = arrive.ACK ||| arrive.PSH ∨ flags = arrive.ACK := by
    split at hflags <;> (obtain rfl := ok_inj hflags; first | exact Or.inl rfl | exact Or.inr rfl)
  simp only [↓reduceIte, lift, bind_ok] at h
  obtain rfl := ok_inj h
  rcases hfl with rfl | rfl
  · dsimp only; rewrite [arrive.ACK_eq, arrive.PSH_eq, arrive.FIN_eq]; decide
  · dsimp only; rewrite [arrive.ACK_eq, arrive.FIN_eq]; decide

/-- **`plan_first`'s segment**: it has sequence space (text, or the FIN), and it starts at
SND.UNA unless the scoreboard holds runs (then it starts at the first hole the scoreboard
shows from `HighRxt`). -/
theorem plan_first_shape (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) :
    (0 < pl.text.val ∨ pl.flags &&& arrive.FIN ≠ 0#u8) ∧
      (pl.seq = c.incarnation.send.una ∨ 0 < c.sacked.len.val) := by
  unfold output.Conn.plan_first at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain rfl := Option.some.inj (ok_inj h)
    exact ⟨Or.inl (show 0 < (1#u64 : U64).val by decide), Or.inl rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨⟨h_start, h_end⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨start, avail⟩, hsa, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have hstart : start = c.incarnation.send.una ∨ 0 < c.sacked.len.val := by
      split at hsa
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        right
        have := hc.1
        simp only [gt_iff_lt, UScalar.lt_equiv] at this
        exact this
      · left
        obtain ⟨_, -, hsa⟩ := bind_ok_inv hsa
        obtain ⟨_, -, hsa⟩ := bind_ok_inv hsa
        obtain ⟨_, -, hsa⟩ := bind_ok_inv hsa
        exact (Prod.mk.inj (ok_inj hsa)).1.symm
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨p, hp, h⟩ := bind_ok_inv h
    obtain ⟨i7, hi7, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨hseq, -⟩ := plan_again_seq iR iM eR eM _ _ _ p hp
    split at h
    · cases (ok_inj h)
    · rename_i hne
      obtain rfl := Option.some.inj (ok_inj h)
      have hi7' : i7 = p.flags &&& arrive.FIN := by simpa [lift] using hi7.symm
      refine ⟨?_, by rw [hseq]; exact hstart⟩
      by_cases ht : p.text = 0#u64
      · right
        intro h0
        apply hne
        simp [ht, hi7', h0]
      · left
        have : p.text.val ≠ 0 := fun hv => ht (UScalar.eq_of_val_eq (by rw [hv]; rfl))
        omega

/-- **The first resend owed gives a segment** on a row in fast recovery with something
outstanding, an empty scoreboard, an open send window, a positive data MSS, and text held or our
FIN at SND.UNA. (Without these `plan_first` can give none: a closed window or a data MSS of
zero leaves no octet to send again, and `plan_owed` then runs `plan_new`.) -/
theorem plan_resend_first_some (c : conn.Conn B E)
    (hfirst : c.incarnation.resend = .First)
    (hfast : c.incarnation.congestion.recovery = .Fast)
    (hlt : c.incarnation.send.una.val < c.incarnation.send.max.val)
    (hboard : c.sacked.len = 0#usize)
    (hwin : 0 < c.incarnation.send.window.val)
    (hmss : ∀ m, output.Conn.data_mss iR iM eR eM c = ok m → 0 < m.val)
    (hheld : c.send_buffer.len.val = 0 →
      ∃ at0 : U64, c.incarnation.send.fin = .Sent at0 ∧ at0.val = c.incarnation.send.una.val) :
    output.Conn.plan_resend iR iM eR eM c ≠ ok none := by
  intro hnone
  unfold output.Conn.plan_resend at hnone
  rw [hfirst] at hnone
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hnone
  have hc_eq : ({ c with incarnation := { c.incarnation with resend := conn.Resend.First } } :
      conn.Conn B E) = c := by rw [← hfirst]
  rw [hc_eq] at hnone
  unfold output.Conn.plan_first at hnone
  rw [hfast] at hnone
  simp only [bind_ok, uncurry_apply_pair] at hnone
  have hc_eq2 : ({ c with incarnation := { c.incarnation with
      congestion := { c.incarnation.congestion with recovery := congestion.Recovery.Fast } } } :
      conn.Conn B E) = c := by rw [← hfast]
  rw [hc_eq2] at hnone
  obtain ⟨_, -, h⟩ := bind_ok_inv hnone
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨h_start, h_end⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨start, avail⟩, hsa, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hsa' : start = c.incarnation.send.una ∧
      avail.val = min (c.incarnation.send.max.val - c.incarnation.send.una.val)
        c.send_buffer.len.val := by
    split at hsa
    · rename_i hc
      exfalso
      rw [hboard] at hc
      simp at hc
    · obtain ⟨i3, hi3, hsa⟩ := bind_ok_inv hsa
      obtain ⟨i4, hi4, hsa⟩ := bind_ok_inv hsa
      obtain ⟨i5, hi5, hsa⟩ := bind_ok_inv hsa
      obtain ⟨h1, h2⟩ := Prod.mk.inj (ok_inj hsa)
      refine ⟨h1.symm, ?_⟩
      rw [← h2, TcpEffect.min64_val hi5, TcpLayerScoreboard.sub0_val hi3]
      have : i4 = UScalar.cast .U64 c.send_buffer.len := by simpa [lift] using hi4.symm
      rw [this, TcpLayerScoreboard.cast_usize_u64]
  obtain ⟨hstart, havail⟩ := hsa'
  subst hstart
  obtain ⟨w, hw, h⟩ := bind_ok_inv h
  have hw' : w = core.num.U64.saturating_add c.incarnation.send.una c.incarnation.send.window := by
    simpa [lift] using hw.symm
  obtain ⟨room, hroom, h⟩ := bind_ok_inv h
  obtain ⟨m, hm, h⟩ := bind_ok_inv h
  obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
  obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
  obtain ⟨p, hp, h⟩ := bind_ok_inv h
  obtain ⟨i7, hi7, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  have hi7' : i7 = p.flags &&& arrive.FIN := by simpa [lift] using hi7.symm
  obtain ⟨-, htext⟩ := plan_again_seq iR iM eR eM _ _ _ p hp
  split at h
  · rename_i hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt,
      UScalar.lt_equiv, Nat.lt_irrefl, false_and, or_false] at hc
    obtain ⟨ht0, hf0⟩ := hc
    have hmpos := hmss m hm
    have hroomv := TcpLayerScoreboard.sub0_val hroom
    have hwv : w.val = min (UScalar.max .U64)
        (c.incarnation.send.una.val + c.incarnation.send.window.val) := by
      rw [hw', core.num.U64.saturating_add_val_eq]
    have hmaxb : c.incarnation.send.max.val ≤ UScalar.max .U64 := by
      have := c.incarnation.send.max.hBounds
      rw [UScalar.max_def]
      simp only [UScalarTy.numBits] at this ⊢
      omega
    have h6 := TcpEffect.min64_val hi6
    have h5 := TcpEffect.min64_val hi5
    have hi6z : i6.val = 0 := by rw [← htext, ht0]; rfl
    have hlen0 : c.send_buffer.len.val = 0 := by omega
    obtain ⟨at0, hat, hatv⟩ := hheld hlen0
    have hbit := plan_again_fin_bit iR iM eR eM c _ i6 at0 p hp hat (by omega)
    exact hbit (by rw [← hi7', hf0])
  · cases (ok_inj h)

end Kind
end TcpLayerTopRoundPlan
