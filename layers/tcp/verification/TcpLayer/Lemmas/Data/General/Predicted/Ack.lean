import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.Predicted.Spec
import TcpLayer.Lemmas.Data.General.Predicted.Window
import TcpLayer.Lemmas.Scoreboard

/-! # The ACK check of the general path on a header-predicted segment

`arrive_ack_with`'s own spec (section 3.10.7.4, fifth check, with no SACK
blocks) on an ESTABLISHED row with the idle probe off and no FIN queued or
sent, for a segment with only ACK set among SYN, RST, FIN, URG, ECE, CWR and
ACK, an acknowledgment within SND.UNA - MAX.SND.WND .. SND.MAX and a nonzero
window:

* `arrive_ack_with_pred_data_eq`: SEG.ACK = SND.UNA and text: no duplicate
  is counted, MAX.SND.WND rises, the window update runs at RCV.NXT
  (`take_window` with nothing acknowledged, which is `update_window`), and the
  answer is `Go` with the row `update_window` answered.
* `arrive_ack_with_pred_ack_eq`: SND.UNA < SEG.ACK <= SND.MAX: `advance_una`
  first, then `take_window` with the old SND.UNA, and `Go` with that row (a
  second `zwp_acked` on a zero window changes nothing).

Each reads `arrive_ack_with` through `arrive_ack_with_accept_eq` and unfolds only
`accept_ack`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataGeneralPredictedAck

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopDataGeneralPredictedSpec TcpLayerTopDataGeneralPredictedWindow

theorem arrive_ack_with_pred_data_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c y : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (off mw p : U64)
    (hst : c.state = .Established)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hlift : seq.lift_seq c.send.una seg.ack = ok c.send.una)
    (huna : c.send.una ≤ c.send.max)
    (htpos : seg.text > 0#usize)
    (hoff : core.convert.num.FromU64U16.from seg.window <<< c.agreed.send_shift = ok off)
    (hmw : mw = (if off > c.send.max_window then off else c.send.max_window))
    (hpos : seq.lift_seq c.recv.next seg.seq = ok p)
    (hu : arrive.Conn.update_window iR iM eR eM
      { c with
        incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window,
        incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
      p c.send.una seg.window = ok y)
    (hsw : c.send.window ≠ 0#u64) (hy0 : y.send.window ≠ 0#u64)
    (hyid : y.idle = .Off) (hyfin : y.send.fin = .None) :
    arrive.Conn.arrive_ack_with iR iM eR eM c seg sack 0#u8 = ok (.Go, y) := by
  obtain ⟨-, -, hfin, -, hece, -, -⟩ := pred_has seg.flags hflg
  have hst' : c.incarnation.state = .Established := hst
  have inside : TcpEffect.AckInside c c.send.una :=
    TcpEffect.AckInside.of_una_le (Nat.le_refl _) ((uscalar_le_iff _ _).mp huna)
  have fresh : ¬ (c.incarnation.state = conn.State.SynReceived ∧
      c.send.una.val ≤ c.incarnation.send.una.val) := by
    rintro ⟨h, -⟩; rw [hst'] at h; cases h
  rw [TcpEffect.arrive_ack_with_accept_eq iR iM eR eM c seg sack 0#u8 c.send.una hlift inside fresh]
  clear inside fresh hst'
  have hgt : ¬ (c.send.una > c.send.max) := by
    intro hlt; have := (uscalar_lt_iff _ _).mp hlt; have := (uscalar_le_iff _ _).mp huna; omega
  have hnlt : ¬ (c.send.una < c.send.una) := by
    intro hlt; have := (uscalar_lt_iff _ _).mp hlt; omega
  have hle : c.send.una ≤ c.send.una := (uscalar_le_iff _ _).mpr (Nat.le_refl _)
  have htz : ¬ (seg.text = 0#usize) := by
    intro h0; rw [h0] at htpos; have := (uscalar_lt_iff _ _).mp htpos; simp at this
  have hs00 : ¬ ((0#u8 : U8) > 0#u8) := by
    intro h; have := (uscalar_lt_iff _ _).mp h; simp at this
  have htw : arrive.Conn.take_window iR iM eR eM
      { c with
        incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window,
        incarnation.send := { c.send with max_window := mw }, recovery_exit := none } p c.send.una c.send.una off = ok y := by
    exact take_window_same_ack iR iM eR eM _ y p c.send.una off seg.window hoff hsw hu
  clear hu
  cases c
  cases ‹conn.Incarnation›
  simp only at hst hlift huna hoff hmw hpos htw hsw  hgt hnlt hle ⊢
  subst hst
  cases ‹conn.Sending›
  simp only at huna hlift hoff hmw hpos htw hsw  hgt hnlt hle ⊢
  cases ‹conn.Agreed›
  simp only at hoff htw ⊢
  unfold arrive.Conn.accept_ack
  split at hmw
  all_goals
    rename_i hcmp
    subst hmw
    cases ‹conn.Sack› <;> cases ‹conn.Ecn›
  all_goals
    simp only [hlift, TcpEffect.isSynReceived, bind_ok, lift, hgt, decide_false, Bool.false_or, Bool.or_false,
      ↓reduceIte, Bool.false_eq_true, uncurry_apply_pair, hoff, hcmp, hs00, Bool.false_and, hece,
      Bool.and_false, hnlt, hfin, htz, decide_true, Bool.true_and, Bool.and_true, hle, huna,
      hpos, htw, hsw, hy0, idle_on_off iR iM eR eM y hyid, after_ack_none iR iM eR eM y hyfin,
      not_false_eq_true, decide_not, eq_self_iff_true, Bool.not_false, not_true_eq_false]

theorem arrive_ack_with_pred_ack_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c z y : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (off mw ack p : U64)
    (hst : c.state = .Established) (hsyn : c.send.una ≠ c.send.iss)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hlt : c.send.una < ack) (hle : ack ≤ c.send.max)
    (hoff : core.convert.num.FromU64U16.from seg.window <<< c.agreed.send_shift = ok off)
    (hmw : mw = (if off > c.send.max_window then off else c.send.max_window))
    (ha : arrive.Conn.advance_una_inner iR iM eR eM
      { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
      ack seg.stamps false = ok z)
    (hzmax : ack ≤ z.send.max)
    (hpos : seq.lift_seq z.recv.next seg.seq = ok p)
    (hu : arrive.Conn.take_window iR iM eR eM
      { z with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window }
        p c.send.una ack off =
        ok y)
    (hz0 : z.send.window ≠ 0#u64) (hy0 : y.send.window = 0#u64 →
      alive.Conn.zwp_acked iR iM eR eM y = ok y)
    (hyid : y.idle = .Off) (hyfin : y.send.fin = .None) :
    arrive.Conn.arrive_ack_with iR iM eR eM c seg sack 0#u8 = ok (.Go, y) := by
  obtain ⟨-, -, hfin, -, hece, -, -⟩ := pred_has seg.flags hflg
  have hst' : c.incarnation.state = .Established := hst
  have inside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_una_le (Nat.le_of_lt ((uscalar_lt_iff _ _).mp hlt)) ((uscalar_le_iff _ _).mp hle)
  have fresh : ¬ (c.incarnation.state = conn.State.SynReceived ∧
      ack.val ≤ c.incarnation.send.una.val) := by
    rintro ⟨h, -⟩; rw [hst'] at h; cases h
  rw [TcpEffect.arrive_ack_with_accept_eq iR iM eR eM c seg sack 0#u8 ack hlift inside fresh]
  clear inside fresh hst'
  have hgt : ¬ (ack > c.send.max) := by
    intro h1; have := (uscalar_lt_iff _ _).mp h1; have := (uscalar_le_iff _ _).mp hle; omega
  have hule : c.send.una ≤ ack := (uscalar_le_iff _ _).mpr (by have := (uscalar_lt_iff _ _).mp hlt; omega)
  have hs00 : ¬ ((0#u8 : U8) > 0#u8) := by
    intro h; have := (uscalar_lt_iff _ _).mp h; simp at this
  by_cases hyz : y.send.window = 0#u64
  · have hzw := hy0 hyz
    clear hy0
    cases c
    cases ‹conn.Incarnation›
    simp only at hst hsyn hlift hlt hle hoff hmw ha  hgt hule hu ⊢
    subst hst
    cases ‹conn.Sending›
    simp only at hsyn hlift hlt hle hoff hmw ha  hgt hule hu ⊢
    cases ‹conn.Agreed›
    simp only at hoff ha hu ⊢
    unfold arrive.Conn.accept_ack
    split at hmw
    all_goals
      rename_i hcmp
      subst hmw
      cases ‹conn.Sack› <;> cases ‹conn.Ecn›
    all_goals
      simp only [hlift, TcpEffect.isSynReceived, bind_ok, lift, hgt, decide_false, Bool.false_or, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, uncurry_apply_pair, hoff, hcmp, hs00, Bool.false_and, hece,
        Bool.and_false, hsyn, hlt, hle, decide_true, Bool.true_and, Bool.and_true, ha, hule, hzmax,
        hpos, hu, hz0, hyz, hzw, idle_on_off iR iM eR eM y hyid, after_ack_none iR iM eR eM y hyfin,
        not_false_eq_true, decide_not, eq_self_iff_true, Bool.not_false, not_true_eq_false,
        Bool.or_true]
  clear hy0
  cases c
  cases ‹conn.Incarnation›
  simp only at hst hsyn hlift hlt hle hoff hmw ha  hgt hule hu ⊢
  subst hst
  cases ‹conn.Sending›
  simp only at hsyn hlift hlt hle hoff hmw ha  hgt hule ⊢
  cases ‹conn.Agreed›
  simp only at hoff ha ⊢
  unfold arrive.Conn.accept_ack
  split at hmw
  all_goals
    rename_i hcmp
    subst hmw
    cases ‹conn.Sack› <;> cases ‹conn.Ecn›
  all_goals
    simp only [hlift, TcpEffect.isSynReceived, bind_ok, lift, hgt, decide_false, Bool.false_or, Bool.or_false,
      ↓reduceIte, Bool.false_eq_true, uncurry_apply_pair, hoff, hcmp, hs00, Bool.false_and, hece,
      Bool.and_false, hsyn, hlt, hle, decide_true, Bool.true_and, Bool.and_true, ha, hule, hzmax,
      hpos, hu, hz0, hyz, idle_on_off iR iM eR eM y hyid, after_ack_none iR iM eR eM y hyfin,
      not_false_eq_true, decide_not, eq_self_iff_true, Bool.not_false, not_true_eq_false]

end TcpLayerTopDataGeneralPredictedAck
