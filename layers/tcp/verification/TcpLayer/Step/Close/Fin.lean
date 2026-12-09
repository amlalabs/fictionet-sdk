import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import StorageLaws
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import TcpProtoSpec.Endpoint
import CodecMeaning.Copy
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Flight.HasRetry
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.SackBlocksCap
import TcpLayer.Effect.Output.DataMssCold
import TcpLayer.Effect.Output.TsByteRoom
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.FinGoes
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.EpHoldsNew
import TcpLayer.Effect.Output.EpRepairing
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNew
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.User.CloseRefusal
import TcpLayer.Effect.User.Close
import TcpLayer.Effect.Conn.Unsent

/-! # An accepted CLOSE queues a FIN, against `rfc/tcp`

RFC 9293 section 3.10.4:

     SYN-RECEIVED STATE

     *  If no SENDs have been issued and there is no pending data to send,
        then form a FIN segment and send it, and enter FIN-WAIT-1 state;
        otherwise, queue for processing after entering ESTABLISHED state.

     ESTABLISHED STATE

     *  Queue this until all preceding SENDs have been segmentized, then
        form a FIN segment and send it.  In any case, enter FIN-WAIT-1
        state.

     CLOSE-WAIT STATE

     *  Queue this request until all preceding SENDs have been
        segmentized; then send a FIN segment, enter LAST-ACK state.

`TcpLayerUser.calls_rfc` covers the CLOSEs the row refuses. This file covers
the ones it takes:

* `close_rfc`: a CLOSE the row takes in SYN-RECEIVED, ESTABLISHED or
  CLOSE-WAIT is one `rfc/tcp`'s `UserCallsStateOk` allows (a live
  connection, not closing); after it the row's FIN is queued, so the row
  reads against the log with the CLOSE exactly as `calls_rfc`,
  `send_after_close_rfc` and `fin_after_close_rfc` take it (the FIN is
  queued or sent exactly when the log has a CLOSE); the queued text and
  the send positions are kept, so the FIN goes after every octet queued
  before the CLOSE; and the state is the one the RFC names.
* `fin_queued_goes`: a row whose FIN is queued, in a synchronized state,
  with every queued octet sent, sends the FIN on its next pull: the plan is
  a segment at SND.NXT with the FIN bit and no text. With
  `TcpLayerSegmentFin.segment_fin_rfc` (a FIN goes only after every queued
  octet) this is "form a FIN segment and send it" once all preceding SENDs
  have been segmentized. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerCloseFin

open TcpLayerArrive (ok_inj bind_ok_inv)

/-- The live connection of an endpoint log: OPENed (or reopened from
TIME-WAIT) and not ended (`TcpProtoSpec.connectionLive`). -/
local notation "LIVE " a:max tr:max =>
  (TcpProtoSpec.connectionLive a tr = true)

section close
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- RFC 9293 section 3.10.4 as `rfc/tcp` states it: a CLOSE the row takes in
SYN-RECEIVED, ESTABLISHED or CLOSE-WAIT is serviced where `UserCallsStateOk`
allows it (a live connection that is not closing), queues the FIN (the row's
FIN is `Queued`, so that, with the CLOSE entered in the log, the row's FIN
is queued or sent exactly when the log has a CLOSE), keeps the queued text
and the send positions (the FIN goes after them), and enters FIN-WAIT-1 from
ESTABLISHED, FIN-WAIT-1 from SYN-RECEIVED when nothing is queued and
SYN-RECEIVED otherwise ("queue for processing after entering ESTABLISHED
state"), and stays in CLOSE-WAIT until the FIN goes.

The row is read against the log as `TcpLayerUser.calls_rfc` reads it: a
row that is neither CLOSED nor LISTEN holds a live connection, not
listening (`heldR`), and a CLOSE in the log means the row's FIN is queued
or sent (`closeR`). -/
theorem close_rfc {M : Type} (c c' : conn.Conn B E) (a : TcpProtoSpec.Agreed)
    (tr : List (TcpProtoSpec.Entry M)) (t : Nat)
    (hs : c.incarnation.state = conn.State.SynReceived ∨ c.incarnation.state = conn.State.Established ∨
      c.incarnation.state = conn.State.CloseWait)
    (prior : TcpProtoSpec.UserCallsStateOk a tr)
    (heldR : c.incarnation.state ≠ conn.State.Closed → c.incarnation.state ≠ conn.State.Listen →
      LIVE a tr ∧ TcpProtoSpec.listening tr = false)
    (closeR : List.any tr TcpProtoSpec.Entry.closeCall = true → c.incarnation.send.fin ≠ conn.Fin.None)
    (hclose : user.Conn.close iR iM eR eM c = ok (core.result.Result.Ok (), c')) :
    TcpProtoSpec.UserCallsStateOk a (tr ++ [TcpProtoSpec.Entry.user t TcpProtoSpec.UserCall.close]) ∧
    c'.incarnation.send.fin = conn.Fin.Queued ∧
    (List.any (tr ++ [TcpProtoSpec.Entry.user t TcpProtoSpec.UserCall.close])
        TcpProtoSpec.Entry.closeCall = true ↔ c'.incarnation.send.fin ≠ conn.Fin.None) ∧
    c'.send_buffer = c.send_buffer ∧ c'.incarnation.send.una = c.incarnation.send.una ∧ c'.incarnation.send.next = c.incarnation.send.next ∧
    c'.incarnation.send.max = c.incarnation.send.max ∧
    (c.incarnation.state = conn.State.Established → c'.incarnation.state = conn.State.FinWait1) ∧
    (c.incarnation.state = conn.State.CloseWait → c'.incarnation.state = conn.State.CloseWait) ∧
    (c.incarnation.state = conn.State.SynReceived → c'.incarnation.state = conn.State.SynReceived) := by
  have hnc : c.incarnation.state ≠ conn.State.Closed := by rcases hs with h | h | h <;> rw [h] <;> simp
  have hnl : c.incarnation.state ≠ conn.State.Listen := by rcases hs with h | h | h <;> rw [h] <;> simp
  simp only [TcpEffect.close_eq, TcpEffect.closePrepared, TcpEffect.finQueued, TcpEffect.closeFinish] at hclose
  simp only [TcpLayerTopCloseSpec.close_finish_spec] at hclose
  obtain ⟨o, ho, hclose⟩ := bind_ok_inv hclose
  -- A CLOSE taken was not refused: no FIN was queued or sent before it.
  have hnone : c.incarnation.send.fin = conn.Fin.None := by
    cases hf : c.incarnation.send.fin with
    | None => rfl
    | Queued =>
      simp only [TcpEffect.close_refusal_eq, TcpEffect.closeRefusal] at ho
      simp [hf] at ho
      subst ho; simp at hclose
    | Sent _ =>
      simp only [TcpEffect.close_refusal_eq, TcpEffect.closeRefusal] at ho
      simp [hf] at ho
      subst ho; simp at hclose
  have hon : o = none := by
    simp only [TcpEffect.close_refusal_eq, TcpEffect.closeRefusal] at ho
    rcases hs with h | h | h <;> simp [hnone, h] at ho <;> exact ho.symm
  subst hon
  have hncl : List.any tr TcpProtoSpec.Entry.closeCall = false := by
    cases hc : List.any tr TcpProtoSpec.Entry.closeCall
    · rfl
    · exact absurd hnone (closeR hc)
  have hcall : TcpProtoSpec.UserCallsStateOk a
      (tr ++ [TcpProtoSpec.Entry.user t TcpProtoSpec.UserCall.close]) := by
    unfold TcpProtoSpec.UserCallsStateOk
    rw [TcpLayerUser.forall_snoc]
    refine ⟨prior, ?_⟩
    simp only
    refine ⟨(heldR hnc hnl).1, ?_⟩
    rw [hncl]; simp
  have hany : List.any (tr ++ [TcpProtoSpec.Entry.user t TcpProtoSpec.UserCall.close])
      TcpProtoSpec.Entry.closeCall = true := by
    simp [TcpProtoSpec.Entry.closeCall]
  simp only at hclose
  rcases hs with h | h | h
  · rw [h] at hclose
    simp only [bind_ok] at hclose
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hclose)
    refine ⟨hcall, rfl, by simp [hany], rfl, rfl, rfl, rfl, by simp [h], by simp [h],
      fun _ => rfl⟩
  · rw [h] at hclose
    simp only at hclose
    obtain ⟨self1, hself1, hclose⟩ := bind_ok_inv hclose
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hclose)
    obtain ⟨b, _, hself1⟩ := bind_ok_inv hself1
    cases b with
    | true =>
      simp only [↓reduceIte] at hself1
      rw [TcpEffect.arm_idle_eq] at hself1
      have hself1' := ok_inj hself1
      subst hself1'
      refine ⟨hcall, rfl, by simp [hany], rfl, rfl, rfl, rfl, fun _ => rfl, by simp [h],
        by simp [h]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hself1
      obtain rfl := ok_inj hself1
      refine ⟨hcall, rfl, by simp [hany], rfl, rfl, rfl, rfl, fun _ => rfl, by simp [h],
        by simp [h]⟩
  · rw [h] at hclose
    simp only [bind_ok] at hclose
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hclose)
    refine ⟨hcall, rfl, by simp [hany], rfl, rfl, rfl, rfl, by simp [h], fun _ => rfl,
      by simp [h]⟩

/-- RFC 9293 section 3.10.4, "then form a FIN segment and send it": a row in
a synchronized state (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT,
CLOSING or LAST-ACK) whose FIN is queued and whose queued octets are all
sent (SND.NXT is past them) sends the FIN on its next pull: the plan is a
segment at SND.NXT with no text and the FIN bit. The pull is not one held
for another segment: the SYN,ACK not yet sent (SND.NXT = ISS), a fast
retransmit owed, the ECN timer hold, or the repair of a packet a smaller
path refused (RFC 1191 section 6.4: no repair is armed, or the armed one
plans nothing on this pull); nor, in fast recovery, one whose
round is spent or keeps its budget for a partial-ACK repair (RFC 5681
section 4.3, RFC 6582 section 3.2 step 3). -/
theorem fin_queued_goes (c : conn.Conn B E)
    (hst : c.incarnation.state ≠ conn.State.Closed ∧ c.incarnation.state ≠ conn.State.Listen ∧
      c.incarnation.state ≠ conn.State.SynSent ∧ c.incarnation.state ≠ conn.State.SynReceived ∧
      c.incarnation.state ≠ conn.State.TimeWait)
    (hfin : c.incarnation.send.fin = conn.Fin.Queued)
    (hsent : c.incarnation.send.una.val + c.send_buffer.len.val ≤ c.incarnation.send.next.val)
    (hiss : c.incarnation.send.next ≠ c.incarnation.send.iss)
    (hres : c.incarnation.resend = conn.Resend.No)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535)
    (he : c.ecn.timer_hold = false)
    (hpath : c.flight.retry_end = 0#u64 ∨
      output.Conn.plan_path_retry iR iM eR eM c = ok none)
    (hbud : c.incarnation.congestion.recovery ≠ congestion.Recovery.Fast ∨
      (c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val ∧
        ¬ (c.incarnation.congestion.repair = congestion.Repair.Partial ∧
          c.incarnation.send_cold.ep_partial = conn.PartialAck.Seen))) :
    ∃ pl : output.Plan, output.Conn.plan iR iM eR eM c = ok (.Segment pl) ∧
      pl.flags.val.testBit 0 = true ∧ pl.seq = c.incarnation.send.next ∧ pl.text.val = 0 := by
  have hu_any : ∀ X : conn.Conn B E, X.incarnation.send = c.incarnation.send →
      X.send_buffer = c.send_buffer → conn.Conn.unsent iR iM eR eM X = ok 0#u64 := by
    intro X hX buffer
    rewrite [conn.Conn.unsent_eq]
    obtain ⟨s1, hs1, hs1v⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.sub0_spec X.incarnation.send.next X.incarnation.send.una)
    rw [hs1]; simp only [bind_ok, lift]
    obtain ⟨s2, hs2, hs2v⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.sub0_spec (UScalar.cast .U64 X.send_buffer.len) s1)
    rw [hs2]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [hs2v, TcpLayerArrive.cast_usize_u64, hs1v, hX, buffer]; simp; omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := hst
  have hdm_cold : ∀ X : conn.Conn B E, ∃ dm, output.Conn.data_mss_cold iR iM eR eM X = ok dm := by
    intro X
    by_cases hzn : TcpEffect.sackBlocksCapNat X true = 0
    · exact ⟨X.incarnation.agreed.send_mss,
        (TcpEffect.data_mss_cold_effect iR iM eR eM X _).mpr (.no_blocks hzn)⟩
    · have hn4 := TcpEffect.sackBlocksCapNat_le4 X true
      have h36 : (match X.incarnation.agreed.stamps with
          | .On => 8 * TcpEffect.sackBlocksCapNat X true
          | .Off => 4 + 8 * TcpEffect.sackBlocksCapNat X true) < 2 ^ UScalarTy.U64.numBits := by
        cases X.incarnation.agreed.stamps <;> (simp only [UScalarTy.numBits]; omega)
      let extra : U64 := UScalar.ofNatCore _ h36
      have hex : extra.val = match X.incarnation.agreed.stamps with
          | .On => 8 * TcpEffect.sackBlocksCapNat X true
          | .Off => 4 + 8 * TcpEffect.sackBlocksCapNat X true :=
        UScalar.ofNatCore_val_eq _
      obtain ⟨z, hz, -⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.sub0_spec X.incarnation.agreed.send_mss extra)
      exact ⟨z, (TcpEffect.data_mss_cold_effect iR iM eR eM X z).mpr (.with_blocks hzn hex hz)⟩
  have hts_room : ∀ X : conn.Conn B E, ∃ r, output.Conn.ts_byte_room iR iM eR eM X = ok r := by
    intro X
    cases hst_x : X.incarnation.agreed.stamps with
    | Off =>
      exact ⟨seq.FAR, (TcpEffect.ts_byte_room_effect iR iM eR eM X seq.FAR).mpr (.stamps_off hst_x)⟩
    | On =>
      obtain ⟨r, hr, -⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.sub0_spec 2147483647#u64 (TcpEffect.tsByteUsed X))
      exact ⟨r, (TcpEffect.ts_byte_room_effect iR iM eR eM X r).mpr (.stamps_on hst_x hr)⟩
  have noLimited : ∀ X : conn.Conn B E, X.incarnation.congestion.mss = c.incarnation.congestion.mss →
      output.Conn.plan_limited_transmit iR iM eR eM X 0#u64 = ok none := by
    intro X hmssEq
    obtain ⟨flight, flightRun, _⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.sub0_spec X.incarnation.send.max X.incarnation.send.una)
    by_cases hskip : TcpEffect.planLimitedTransmitSkipped X flight = true
    · exact (TcpEffect.plan_limited_transmit_effect iR iM eR eM X 0#u64 none).mpr
        (.skipped flightRun hskip)
    · have hnskip : TcpEffect.planLimitedTransmitSkipped X flight = false :=
        Bool.eq_false_iff.mpr hskip
      obtain ⟨mss, mssRun⟩ := hdm_cold X
      obtain ⟨umin, uminRun, huminv⟩ := TcpEffect.min64_exists 0#u64 mss
      have humin0 : umin = 0#u64 := UScalar.eq_of_val_eq (by simpa using huminv)
      obtain ⟨room, roomRun⟩ := hts_room X
      obtain ⟨text, textRun, htextv⟩ := TcpEffect.min64_exists umin room
      have htext0 : text = 0#u64 := UScalar.eq_of_val_eq (by rw [humin0] at htextv; simpa using htextv)
      have doubleFits : (2#u64).val * X.incarnation.congestion.mss.val ≤ UScalar.max .U64 := by
        rw [hmssEq]
        have width : UScalar.max .U64 = 2 ^ 64 - 1 := by
          rw [UScalar.max_def]; simp [UScalarTy.numBits]
        rw [width]
        change 2 * c.incarnation.congestion.mss.val ≤ 2 ^ 64 - 1
        omega
      obtain ⟨bonus, bonusRun, _⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.mul_spec (x := 2#u64) (y := X.incarnation.congestion.mss) doubleFits)
      obtain ⟨lim, limRun, _⟩ := TcpEffect.min64_exists X.incarnation.send.window
        (core.num.U64.saturating_add X.incarnation.congestion.cwnd bonus)
      obtain ⟨slack, slackRun, _⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.sub0_spec lim flight)
      have hblk : TcpEffect.planLimitedTransmitBlocked text slack = true := by
        simp [TcpEffect.planLimitedTransmitBlocked, htext0]
      exact (TcpEffect.plan_limited_transmit_effect iR iM eR eM X 0#u64 none).mpr
        (.blocked flightRun hnskip mssRun uminRun roomRun textRun bonusRun limRun slackRun hblk)
  have hfg0 : output.Conn.fin_goes iR iM eR eM c 0#u64 0#u64 = ok true := by
    rw [TcpEffect.fin_goes_eq]; simp [TcpEffect.finGoesValue, hfin]
  have hnot0 : ¬ ((0#u64 : U64) > 0#u64) := by
    rw [gt_iff_lt, UScalar.lt_equiv]; exact Nat.lt_irrefl _
  have htext_ok : output.Conn.plan_new_text iR iM eR eM c 0#u64 0#u64 =
      ok (.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }) := by
    have hseg : (decide ((0#u64 : U64) > 0#u64) || true) = true := by simp
    have hfl : TcpEffect.planNewTextFlags 0#u64 true = arrive.ACK ||| arrive.FIN := by
      simp [TcpEffect.planNewTextFlags, hnot0]
    rw [← hfl]
    exact (TcpEffect.plan_new_text_effect iR iM eR eM c 0#u64 0#u64 _).mpr (.segment hfg0 hseg)
  have htx_ok : ∀ counted : Bool, output.Conn.plan_new_tx iR iM eR eM c 0#u64 counted =
      ok (.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }) := by
    intro counted
    obtain ⟨mss, hmss_ok⟩ := hdm_cold c
    obtain ⟨tsRoom, hts_ok⟩ := hts_room c
    have hcan : TcpEffect.planNewTxCanSend c 0#u64
        (decide (c.incarnation.send_cold.ep_seg_sent ≥ c.incarnation.send_cold.ep_seg_budget) ||
          TcpEffect.episodeRepairing c)
        (TcpEffect.episodeRepairing c) = true := by
      rcases hbud with hne | ⟨hlt, hnp⟩
      · have hnf : TcpEffect.planNewTxInFast c = false := by
          unfold TcpEffect.planNewTxInFast
          cases hr : c.incarnation.congestion.recovery with
          | Fast => exact absurd hr hne
          | None | Timeout => rfl
        simp [TcpEffect.planNewTxCanSend, hnf]
      · have hepr : TcpEffect.episodeRepairing c = false := by
          rw [Bool.eq_false_iff, ne_eq, TcpEffect.episodeRepairing_eq_true]
          rintro ⟨hr, hp | hfst⟩
          · exact hnp ⟨hr, hp⟩
          · rw [hres] at hfst; cases hfst
        have hnge : ¬ (c.incarnation.send_cold.ep_seg_sent ≥ c.incarnation.send_cold.ep_seg_budget) := by
          show ¬ (c.incarnation.send_cold.ep_seg_budget.val ≤ c.incarnation.send_cold.ep_seg_sent.val)
          omega
        simp [TcpEffect.planNewTxCanSend, hepr, hnge]
    have hroom_no : TcpEffect.planNewTxHasRoom 0#u64 tsRoom = false := by
      simp [TcpEffect.planNewTxHasRoom, hnot0]
    have hfl : TcpEffect.planNewTxFlags 0#u64 true = arrive.ACK ||| arrive.FIN := by
      simp [TcpEffect.planNewTxFlags, hnot0]
    rw [← hfl]
    exact (TcpEffect.plan_new_tx_effect iR iM eR eM c 0#u64 counted _).mpr
      (.send he hmss_ok hts_ok (TcpEffect.ep_holds_new_spec iR iM eR eM c)
        (TcpEffect.ep_repairing_spec iR iM eR eM c) hcan (.no_room hroom_no) hfg0 (Or.inr rfl))
  have hinit_ok : output.Conn.plan_new_initial iR iM eR eM c 0#u64 =
      ok (.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }) := by
    by_cases htx : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
    · exact (TcpEffect.plan_new_initial_effect iR iM eR eM c 0#u64 _).mpr (.hot_zero htx rfl htext_ok)
    · exact (TcpEffect.plan_new_initial_effect iR iM eR eM c 0#u64 _).mpr (.cold_tx htx (htx_ok true))
  have hcold_ok : output.Conn.plan_new_cold iR iM eR eM c 0#u64 =
      ok (.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }) := by
    by_cases hiw : (c.incarnation.cold_mask &&& conn.COLD_IW) = 0#u8
    · exact (TcpEffect.plan_new_cold_effect iR iM eR eM c 0#u64 _).mpr
        (.tx (noLimited c rfl) hiw (htx_ok false))
    · exact (TcpEffect.plan_new_cold_effect iR iM eR eM c 0#u64 _).mpr
        (.initial (noLimited c rfl) hiw hinit_ok)
  have hopen : output.Conn.plan_open iR iM eR eM c =
      ok (.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }) := by
    have noPathRetry : flight.Flight.has_retry c.flight = ok false ∨
        (flight.Flight.has_retry c.flight = ok true ∧
          output.Conn.plan_path_retry iR iM eR eM c = ok none) := by
      rw [TcpEffect.flight_has_retry_eq]
      by_cases unarmed : c.flight.retry_end = 0#u64
      · exact Or.inl (by simp [unarmed])
      · exact Or.inr ⟨by simp [unarmed], hpath.resolve_left unarmed⟩
    refine (TcpEffect.plan_open_effect iR iM eR eM c _).mpr (.fresh hiss hres noPathRetry ?_)
    by_cases hmask : (c.incarnation.cold_mask &&& TcpEffect.planNewColdMask) = 0#u8
    · exact (TcpEffect.plan_new_effect iR iM eR eM c _).mpr
        (.warm_zero (hu_any c rfl rfl) (fun ⟨hf, _⟩ => by rw [hfin] at hf; cases hf) hmask htext_ok)
    · exact (TcpEffect.plan_new_effect iR iM eR eM c _).mpr
        (.cold (hu_any c rfl rfl) (fun _ ⟨hf, _⟩ => by rw [hfin] at hf; cases hf) hmask hcold_ok)
  refine ⟨{ seq := c.incarnation.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }, ?_, ?_, rfl, rfl⟩
  · refine (TcpEffect.plan_effect iR iM eR eM c _).mpr (.opened ?_ hopen)
    unfold TcpEffect.Opened
    cases hs : c.incarnation.state <;> simp_all
  · simp [arrive.ACK_eq, arrive.FIN_eq]

end close

end TcpLayerCloseFin

#print axioms TcpLayerCloseFin.close_rfc
#print axioms TcpLayerCloseFin.fin_queued_goes
