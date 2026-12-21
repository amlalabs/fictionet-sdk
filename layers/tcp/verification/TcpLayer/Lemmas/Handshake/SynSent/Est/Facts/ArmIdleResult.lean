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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentEstFacts

theorem ite_ecn_stamps (p : Prop) [Decidable p] (a : conn.Agreed) :
    (if p then { a with ecn := conn.Ecn.On } else a).stamps = a.stamps := by
  split <;> rfl

theorem synAckAgreed_stamps (a : conn.Agreed) (e : conn.Ecn) (f : U8) :
    (TcpLayerTopHandshakeSynSentEstRow.synAckAgreed a e f).stamps = a.stamps := by
  unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
  exact ite_ecn_stamps _ a

theorem or_iw_deferred (x : U8) :
    ((x ||| conn.COLD_IW).val &&& conn.COLD_DEFERRED.val) = (x.val &&& conn.COLD_DEFERRED.val) := by
  have h8 : conn.COLD_IW.val = 8 := conn.COLD_IW_val
  have h4 : conn.COLD_DEFERRED.val = 4 := conn.COLD_DEFERRED_val
  simp only [UScalar.val_or, h8, h4]
  rw [Nat.and_or_distrib_right, show (8 : Nat) &&& 4 = 0 by decide, Nat.or_zero]

theorem or_iw_limited (x : U8) :
    ((x ||| conn.COLD_IW).val &&& conn.COLD_LIMITED.val) = (x.val &&& conn.COLD_LIMITED.val) := by
  have h8 : conn.COLD_IW.val = 8 := conn.COLD_IW_val
  have h16 : conn.COLD_LIMITED.val = 16 := conn.COLD_LIMITED_val
  simp only [UScalar.val_or, h8, h16]
  rw [Nat.and_or_distrib_right, show (8 : Nat) &&& 16 = 0 by decide, Nat.or_zero]

theorem or_iw_iw (x : U8) :
    ((x ||| conn.COLD_IW).val &&& conn.COLD_IW.val) = conn.COLD_IW.val := by
  rw [UScalar.val_or]
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases conn.COLD_IW.val.testBit bit <;> simp

/-- `arm_idle` as one record update, with the deadlines it sets. -/
theorem arm_idle_result {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (y r : conn.Conn B E) (h : alive.Conn.arm_idle bR bM eR eM y = ok r) :
    ∃ ka ut idle1 w : U64,
      r = { y with incarnation.timers := { y.incarnation.timers with idle := idle1, wake := w },
                   incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } ∧
      idle1.val = min ka.val ut.val ∧
      w.val = min y.incarnation.timers.retransmit.val (min y.incarnation.timers.persist.val
                (min y.incarnation.timers.time_wait.val (min y.incarnation.timers.ack.val idle1.val))) ∧
      ka.val = keepAliveDeadline y ∧
      ((y.incarnation.probe_answered = .Yes → y.incarnation.send.iss.val ≤ y.incarnation.send.una.val) →
        ut.val = userTimeoutDeadline y) := by
  obtain ⟨ka, ut, idle1, w, harm, hidle, hw, -, hka, hut⟩ :=
    TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM y
  rw [harm] at h
  exact ⟨ka, ut, idle1, w, (ok_inj h).symm, hidle, hw, hka, hut⟩

/-- The estimator `sample_from_ack` leaves is bounded. -/
theorem sample_from_ack_bounded {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x r : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (hvalid : (RttProofs.config x.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp x.incarnation.rtt).Bounded)
    (h : arrive.Conn.sample_from_ack bR bM eR eM x stamps ack = ok r) :
    (RttProofs.tcp r.incarnation.rtt).Bounded := by
  have hiss : x.incarnation.send.iss.val + 1 ≤ U64.max := by
    have first : ∃ i, x.incarnation.send.iss + 1#u64 = ok i := by
      cases (TcpEffect.sample_from_ack_effect bR bM eR eM x r stamps ack).mp h with
      | timed first _ _ _ => exact ⟨_, first⟩
      | echoed first _ _ _ _ => exact ⟨_, first⟩
      | unechoed first _ _ _ => exact ⟨_, first⟩
      | untimed first _ _ => exact ⟨_, first⟩
    obtain ⟨i, hi⟩ := first
    have e := UScalar.add_equiv x.incarnation.send.iss 1#u64
    rw [hi] at e
    simp only [Result.match.ok] at e
    have h1 : (1#u64 : U64).val = 1 := rfl
    have hmax : i.val ≤ U64.max := by scalar_tac
    omega
  obtain ⟨rtt', m, kact, _, _, h2, -, hb, -⟩ :=
    TcpLayerTopCloseArriveAckSpec.sample_from_ack_total_spec bR bM eR eM x stamps ack hvalid hbnd hiss
  rw [h2] at h
  obtain rfl := ok_inj h
  exact hb

/-- Whether `agree` turns Timestamps on: our SYN offered them and the
segment carries a TSopt (RFC 7323 section 3.2). -/
def stampedBy {B E : Type} (c : conn.Conn B E) (seg : arrive.Seg) : Bool :=
  TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome

end TcpLayerTopHandshakeSynSentEstFacts
