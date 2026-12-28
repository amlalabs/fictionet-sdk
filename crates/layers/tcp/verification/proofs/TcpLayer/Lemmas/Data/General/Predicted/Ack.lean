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
import TcpLayer.Effect.Arrive.AcceptAck
import TcpLayer.Effect.Arrive.Has

/-! # The ACK check of the general path on a header-predicted segment

`arrive_ack_with`'s own spec (section 3.10.7.4, fifth check, with no SACK
blocks) on an ESTABLISHED row with the idle probe off and no FIN queued or
sent, for a segment with only ACK set among SYN, RST, FIN, URG, ECE, CWR and
ACK, an acknowledgment within SND.UNA - MAX.SND.WND .. SND.MAX and a nonzero
window:

* `arrive_ack_with_pred_data_eq`: SEG.ACK = SND.UNA and text: no duplicate
  is counted, MAX.SND.WND rises, the window update runs at RCV.NXT
  (`take_window` with nothing acknowledged, which is `update_window`), and the
  answer is `Go` with the row `update_window` answered, after `start_wait`.
* `arrive_ack_with_pred_ack_eq`: SND.UNA < SEG.ACK <= SND.MAX: `advance_una`
  first, then `take_window` with the old SND.UNA, and `Go` with that row (a
  second `zwp_acked` on a zero window changes nothing).

Each reads `arrive_ack_with` through `arrive_ack_with_accept_kept` and unfolds only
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
    (hst : c.state = .Established) (synAcked : c.send.iss.val < c.send.una.val)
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
  obtain ⟨hsynbit, -, hfin, -, hece, -, -⟩ := pred_has seg.flags hflg
  have offered := (TcpEffect.offeredBy_of_no_syn c seg
    (ok_inj ((TcpLayerHas.has_eq seg.flags arrive.SYN).symm.trans hsynbit))).trans hoff
  have hst' : c.incarnation.state = .Established := hst
  have inside : TcpEffect.AckInside c c.send.una :=
    TcpEffect.AckInside.of_una_le synAcked (Nat.le_refl _) ((uscalar_le_iff _ _).mp huna)
  have fresh : ¬ (c.incarnation.state = conn.State.SynReceived ∧
      c.send.una.val ≤ c.incarnation.send.una.val) := by
    rintro ⟨h, -⟩; rw [hst'] at h; cases h
  have notDue : ¬ TcpEffect.AckOfSynDue c c.send.una := fun h => Nat.lt_irrefl _ h.2
  rw [TcpEffect.arrive_ack_with_accept_kept iR iM eR eM c seg sack 0#u8 c.send.una hlift inside fresh
    notDue]
  clear inside fresh hst' notDue
  have hgt : ¬ (c.send.una > c.send.max) := by
    intro hlt; have := (uscalar_lt_iff _ _).mp hlt; have := (uscalar_le_iff _ _).mp huna; omega
  have hnlt : ¬ (c.send.una < c.send.una) := by
    intro hlt; have := (uscalar_lt_iff _ _).mp hlt; omega
  have hle : c.send.una ≤ c.send.una := (uscalar_le_iff _ _).mpr (Nat.le_refl _)
  have htz : seg.text ≠ 0#usize := by
    intro h0; rw [h0] at htpos; have := (uscalar_lt_iff _ _).mp htpos; simp at this
  have hece0 : (seg.flags &&& arrive.ECE) = 0#u8 := by
    rw [TcpLayerHas.has_eq] at hece
    by_contra hne
    have htrue : ((seg.flags &&& arrive.ECE) != 0#u8) = true := bne_iff_ne.mpr hne
    rw [htrue] at hece
    cases ok_inj hece
  have hnot_sr : c.incarnation.state ≠ .SynReceived := by
    intro h; rw [show c.state = c.incarnation.state from rfl] at hst; rw [hst] at h; cases h
  have hnot_tw : c.incarnation.state ≠ .TimeWait := by
    intro h; rw [show c.state = c.incarnation.state from rfl] at hst; rw [hst] at h; cases h
  have htw : arrive.Conn.take_window iR iM eR eM
      { c with
        incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window,
        incarnation.send := { c.send with max_window := mw }, recovery_exit := none } p c.send.una c.send.una off =
        ok y := by
    exact take_window_same_ack iR iM eR eM _ y p c.send.una off seg.window hoff hsw hy0 hu
  subst hmw
  refine (TcpEffect.accept_ack_effect iR iM eR eM c seg sack 0#u8 c.incarnation.send.una
    (.Go, y)).mpr ?_
  exact .active offered hnot_tw (.skip (Or.inl rfl)) (.plain (Or.inr hece0))
    (.keep (Or.inl (Nat.le_refl _)) (Or.inr (Or.inl
      (·.elim (Nat.lt_irrefl _ ·.1) (htz ·.1))))) (.keep (Or.inl rfl))
    (.take (Nat.le_refl _) huna hpos htw) (.of_open _ _ _ _ hsw hy0)
    (.off (idle_on_off iR iM eR eM y hyid))
    (after_ack_none iR iM eR eM y hyfin)

theorem arrive_ack_with_pred_ack_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c z y : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (off mw ack p : U64)
    (hst : c.state = .Established) (issUna : c.send.iss.val ≤ c.send.una.val) (hsyn : c.send.una ≠ c.send.iss)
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
    (again : TcpEffect.resendIntoClosed y = y)
    (hyid : y.idle = .Off) (hyfin : y.send.fin = .None) :
    arrive.Conn.arrive_ack_with iR iM eR eM c seg sack 0#u8 = ok (.Go, y) := by
  obtain ⟨hsynbit, -, hfin, -, hece, -, -⟩ := pred_has seg.flags hflg
  have offered := (TcpEffect.offeredBy_of_no_syn c seg
    (ok_inj ((TcpLayerHas.has_eq seg.flags arrive.SYN).symm.trans hsynbit))).trans hoff
  have hst' : c.incarnation.state = .Established := hst
  have inside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_advancing issUna ((uscalar_lt_iff _ _).mp hlt) ((uscalar_le_iff _ _).mp hle)
  have fresh : ¬ (c.incarnation.state = conn.State.SynReceived ∧
      ack.val ≤ c.incarnation.send.una.val) := by
    rintro ⟨h, -⟩; rw [hst'] at h; cases h
  have notDue : ¬ TcpEffect.AckOfSynDue c ack := fun h =>
    h.1.elim (fun h1 => by rw [hst'] at h1; cases h1) hsyn
  rw [TcpEffect.arrive_ack_with_accept_kept iR iM eR eM c seg sack 0#u8 ack hlift inside fresh notDue]
  clear inside fresh hst' notDue
  have hgt : ¬ (ack > c.send.max) := by
    intro h1; have := (uscalar_lt_iff _ _).mp h1; have := (uscalar_le_iff _ _).mp hle; omega
  have hule : c.send.una ≤ ack := (uscalar_le_iff _ _).mpr (by have := (uscalar_lt_iff _ _).mp hlt; omega)
  have hnot_tw : c.incarnation.state ≠ .TimeWait := by
    intro h; rw [show c.state = c.incarnation.state from rfl] at hst; rw [hst] at h; cases h
  have hece0 : (seg.flags &&& arrive.ECE) = 0#u8 := by
    rw [TcpLayerHas.has_eq] at hece
    by_contra hne
    have htrue : ((seg.flags &&& arrive.ECE) != 0#u8) = true := bne_iff_ne.mpr hne
    rw [htrue] at hece
    cases ok_inj hece
  subst hmw
  have hzwp : TcpEffect.AcceptAckZwp iR iM eR eM z (TcpEffect.resendIntoClosed y) y := by
    rw [again]
    by_cases hyz : y.send.window = 0#u64
    · exact .acked (Or.inr hyz) (hy0 hyz)
    · exact .keep ⟨hz0, hyz⟩
  refine (TcpEffect.accept_ack_effect iR iM eR eM c seg sack 0#u8 ack (.Go, y)).mpr ?_
  exact .active offered hnot_tw (.skip (Or.inl rfl)) (.plain (Or.inr hece0))
    (.advance hlt hle ha) (.keep (Or.inl rfl)) (.take hule hzmax hpos hu)
    hzwp (.off (idle_on_off iR iM eR eM y hyid)) (after_ack_none iR iM eR eM y hyfin)

end TcpLayerTopDataGeneralPredictedAck
