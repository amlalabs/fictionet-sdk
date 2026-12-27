import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.Kept
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.AckStage.Gate.AdvanceUnaInnerGate
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitDupIdle
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentIdleFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupCursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupleKept
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Sent.AfterTupleCong
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Sent.SentCong
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowEmitRecordsFastGate: `RowRecovery.fast_gate` across a row emit

`Conn::sent` (`output.rs`) keeps the congestion state, the agreement, the round budget and the
partial-ACK mark, never raises the Limited Transmit credit, counts a send that occupies
sequence space in fast recovery (`ep_seg_sent + 1`), and keeps a pending resend only for an
empty ACK, or a `Lost` resend while the round has room for one more segment
(`Conn::resent`: `ep_seg_sent + 1 < ep_seg_budget`). SND.NXT and SND.MAX both move to the end
of a send past SND.MAX. The log gains one `.sent` entry, which keeps `established` and the loss
episode's opening. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto)
open TcpLayerTopRowRecovery (RowRecovery FastGate SeenAck)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## `Conn::sent`, the Limited Transmit credit and the partial-ACK mark -/

/-- The credit does not rise and the partial-ACK mark is kept. -/
def CreditKeep (sc sc' : conn.SendCold) : Prop :=
  sc'.limited_credit.val ≤ sc.limited_credit.val ∧ sc'.ep_partial = sc.ep_partial

theorem CreditKeep.refl (sc : conn.SendCold) : CreditKeep sc sc := ⟨Nat.le_refl _, rfl⟩

theorem CreditKeep.trans {a b c : conn.SendCold} (h1 : CreditKeep a b) (h2 : CreditKeep b c) :
    CreditKeep a c := ⟨Nat.le_trans h2.1 h1.1, h2.2.trans h1.2⟩

theorem CreditKeep.of_left {a a' b : conn.SendCold} (h : CreditKeep a' b)
    (credit : a'.limited_credit = a.limited_credit) (epPart : a'.ep_partial = a.ep_partial) :
    CreditKeep a b := ⟨by rw [← credit]; exact h.1, h.2.trans epPart⟩

section CreditNative

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_walk_prefix_karn
  sent_tail_shape)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-- The cold tail of `Conn::sent_cold` keeps the credit and the partial-ACK mark. -/
private theorem coldTail_credit (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM row plan pm endSeq now = ok row') :
    CreditKeep row.incarnation.send_cold row'.incarnation.send_cold := by
  unfold TcpLayerTopTimersEmitSent.sentColdTail at h
  obtain ⟨self1, h1, h⟩ := bind_ok_inv h
  have k1 : self1.incarnation.send_cold = row.incarnation.send_cold := by
    split at h1
    · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at h1
      obtain rfl := ok_inj h1
      split
      · rfl
      · dsimp only
        split <;> rfl
    · obtain rfl := ok_inj h1; rfl
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  simp only [lift, bind_ok] at h
  obtain ⟨self2, h2, h⟩ := bind_ok_inv h
  have k2 : self2.incarnation.send_cold = self1.incarnation.send_cold := by
    split at h2
    · obtain ⟨hrow, _⟩ := TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM _ _ h2
      rw [hrow]
    · obtain rfl := ok_inj h2; rfl
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨sc, hsc, h⟩ := bind_ok_inv h
  have k3 : CreditKeep self2.incarnation.send_cold sc := by
    split at hsc
    · obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      obtain rfl := ok_inj hsc; exact CreditKeep.refl _
    · obtain rfl := ok_inj hsc; exact CreditKeep.refl _
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨sc1, hsc1, h⟩ := bind_ok_inv h
  have k4 : CreditKeep sc sc1 := by
    split at hsc1
    · obtain ⟨_, rfl⟩ := TcpLayerTopTimersEmitSent.round_sent_ok hsc1
      exact CreditKeep.refl _
    · obtain rfl := ok_inj hsc1; exact CreditKeep.refl _
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have k5 : CreditKeep sc1 row'.incarnation.send_cold := by
    split at h
    · split at h
      · obtain rfl := ok_inj h; exact CreditKeep.refl _
      · obtain rfl := ok_inj h; exact CreditKeep.refl _
    · obtain rfl := ok_inj h; exact CreditKeep.refl _
  rw [← k1, ← k2]
  exact (k3.trans k4).trans k5

/-- `scLimited` spends at most one credit and keeps the partial-ACK mark. -/
private theorem scLimited_credit (row : conn.Conn B E) (plan : output.Plan) (pm : U64)
    (counted : Bool) :
    CreditKeep row.incarnation.send_cold (TcpLayerTopTimersEmitSent.scLimited row plan pm counted) := by
  refine ⟨?_, rfl⟩
  dsimp only [TcpLayerTopTimersEmitSent.scLimited]
  split
  · have bound := row.incarnation.send_cold.limited_credit.hBounds
    simp only [core.num.U8.saturating_sub, UScalar.saturating_sub, UScalar.val,
      BitVec.toNat_ofNat] at *
    simp only [UScalarTy.numBits] at *
    omega
  · exact Nat.le_refl _

/-- `Conn::sent_cold` keeps the credit from rising and the partial-ACK mark. -/
private theorem sentCold_credit (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : output.Conn.sent_cold iR iM eR eM row plan pm endSeq now = ok row') :
    CreditKeep row.incarnation.send_cold row'.incarnation.send_cold := by
  obtain ⟨counted, hcnt⟩ := TcpLayerTopTimersEmitSent.sent_cold_counted iR iM eR eM h
  have base := scLimited_credit row plan pm counted
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq iR iM eR eM row plan pm endSeq now hcnt] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h; exact base
    · exact base.trans (coldTail_credit iR iM eR eM _ _ _ _ _ _ h)
  · exact base.trans (coldTail_credit iR iM eR eM _ _ _ _ _ _ h)

/-- The retry block of `Conn::sent` keeps the credit from rising and the partial-ACK mark. -/
private theorem tup_credit (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup) :
    CreditKeep self5.incarnation.send_cold (tupToConn tup).incarnation.send_cold := by
  unfold sentTupStep at run
  split at run
  · obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨tup2, htup2, run⟩ := bind_ok_inv run
    have htup2_c : CreditKeep self5.incarnation.send_cold
        (tupToConn tup2).incarnation.send_cold := by as_aux_lemma =>
      split at htup2
      · obtain ⟨largest, _, htup2⟩ := bind_ok_inv htup2
        simp only [lift, bind_ok] at htup2
        obtain ⟨self6_t, hs6_t, htup2⟩ := bind_ok_inv htup2
        obtain ⟨⟨_, _⟩, _, htup2⟩ := bind_ok_inv htup2; simp only [uncurry_apply_pair] at htup2
        obtain rfl := ok_inj htup2
        dsimp only [tupToConn]
        split at hs6_t
        · have k := sentCold_credit iR iM eR eM _ _ _ _ _ _ hs6_t
          exact k.of_left rfl rfl
        · obtain rfl := ok_inj hs6_t; exact ⟨Nat.le_refl _, rfl⟩
      · obtain rfl := ok_inj htup2; exact ⟨Nat.le_refl _, rfl⟩
    have hcold : (tupToConn tup).incarnation.send_cold =
        (tupToConn tup2).incarnation.send_cold := by as_aux_lemma =>
      rcases tup2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, _, _, _, _⟩, _, run⟩ := bind_ok_inv run; simp only [uncurry_apply_pair] at run
      obtain rfl := ok_inj run
      dsimp only [tupToConn]
    rw [hcold]
    exact htup2_c
  · obtain rfl := ok_inj run
    exact CreditKeep.refl _

/-- The steps of `Conn::sent` after the retry block keep the credit from rising and the
partial-ACK mark. -/
private theorem after_tuple_credit (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    CreditKeep before.incarnation.send_cold sent.incarnation.send_cold := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : CreditKeep before.incarnation.send_cold coldRow.incarnation.send_cold := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · exact sentCold_credit iR iM eR eM _ _ _ _ _ _ coldRun
        · obtain rfl := ok_inj coldRun; exact CreditKeep.refl _
      · obtain rfl := ok_inj coldRun; exact CreditKeep.refl _
    · obtain rfl := ok_inj coldRun; exact CreditKeep.refl _
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨self6, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨self7, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨self8, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape self6 self7 self8 sent tc2 more unsent settleRun queuedRun tail
  let beforeIdle := { coldRow with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) =
      ok self6 := idleRun
  have idleKept : self6.incarnation.send_cold = coldRow.incarnation.send_cold := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
      obtain rfl := ok_inj idleRun'
      rfl
    | true =>
      simp only [↓reduceIte] at idleRun'
      obtain ⟨_, _, _, _, executed, _⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
      rw [idleRun'] at executed
      obtain rfl := ok_inj executed
      rfl
  have sentCold : sent.incarnation.send_cold = coldRow.incarnation.send_cold := by
    rw [tailShape.1, tailShape.2.1]
    exact idleKept
  rw [sentCold]
  exact coldKept

/-- **`Conn::sent` keeps the Limited Transmit credit from rising and the partial-ACK mark.** -/
theorem sent_credit (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    CreditKeep old.incarnation.send_cold sent.incarnation.send_cold := by
  apply sent_walk_prefix_karn iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun
    remainder cold1 _karn keep _cwnd5
  have cold5 : self5.incarnation.send_cold = { self1.incarnation.send_cold with
      first_syn_ack := self5.incarnation.send_cold.first_syn_ack } := by
    rw [shape5, shape4, shape3, shape2]
  have k1 : CreditKeep old.incarnation.send_cold self1.incarnation.send_cold :=
    ⟨Nat.le_of_eq (congrArg UScalar.val cold1.2.2.1), keep.2.2.2.2.2.2.2.2⟩
  have T := tup_credit iR iM eR eM self5 built.plan end1 old.incarnation.send.max now tc1 tuple
    tupleRun
  have A := after_tuple_credit iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder
  unfold CreditKeep at T
  rw [show self5.incarnation.send_cold.limited_credit = self1.incarnation.send_cold.limited_credit from
      congrArg (·.limited_credit) cold5,
    show self5.incarnation.send_cold.ep_partial = self1.incarnation.send_cold.ep_partial from
      congrArg (·.ep_partial) cold5] at T
  exact (k1.trans T).trans A

/-! ## `Conn::sent` and the `COLD_LIMITED` bit -/

open TcpLayerTopAckStageGate (limBit refresh_gate)

/-- The cold tail of `Conn::sent_cold` keeps the `COLD_LIMITED` bit (`refresh_cold_mask` keeps
it). -/
private theorem coldTail_mask (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM row plan pm endSeq now = ok row') :
    limBit row' = limBit row := by
  unfold TcpLayerTopTimersEmitSent.sentColdTail at h
  obtain ⟨self1, h1, h⟩ := bind_ok_inv h
  have k1 : limBit self1 = limBit row := by
    split at h1
    · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at h1
      obtain rfl := ok_inj h1
      split
      · rfl
      · dsimp only
        split <;> rfl
    · obtain rfl := ok_inj h1; rfl
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  simp only [lift, bind_ok] at h
  obtain ⟨self2, h2, h⟩ := bind_ok_inv h
  have k2 : limBit self2 = limBit self1 := by
    split at h2
    · obtain ⟨_, _, hb⟩ := refresh_gate iR iM eR eM _ _ h2
      exact hb
    · obtain rfl := ok_inj h2; rfl
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have k5 : limBit row' = limBit self2 := by
    split at h
    · split at h
      · obtain rfl := ok_inj h; rfl
      · obtain rfl := ok_inj h; rfl
    · obtain rfl := ok_inj h; rfl
  rw [k5, k2, k1]

/-- `Conn::sent_cold` keeps the `COLD_LIMITED` bit. -/
private theorem sentCold_mask (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : output.Conn.sent_cold iR iM eR eM row plan pm endSeq now = ok row') :
    limBit row' = limBit row := by
  obtain ⟨_, hcnt⟩ := TcpLayerTopTimersEmitSent.sent_cold_counted iR iM eR eM h
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq iR iM eR eM row plan pm endSeq now hcnt] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h; rfl
    · have k := coldTail_mask iR iM eR eM _ _ _ _ _ _ h
      exact k
  · have k := coldTail_mask iR iM eR eM _ _ _ _ _ _ h
    exact k

/-- The retry block of `Conn::sent` keeps the `COLD_LIMITED` bit. -/
private theorem tup_mask (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup) :
    limBit (tupToConn tup) = limBit self5 := by
  unfold sentTupStep at run
  split at run
  · obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨tup2, htup2, run⟩ := bind_ok_inv run
    have htup2_c : limBit (tupToConn tup2) = limBit self5 := by as_aux_lemma =>
      split at htup2
      · obtain ⟨largest, _, htup2⟩ := bind_ok_inv htup2
        simp only [lift, bind_ok] at htup2
        obtain ⟨self6_t, hs6_t, htup2⟩ := bind_ok_inv htup2
        obtain ⟨⟨_, _⟩, _, htup2⟩ := bind_ok_inv htup2; simp only [uncurry_apply_pair] at htup2
        obtain rfl := ok_inj htup2
        dsimp only [tupToConn]
        split at hs6_t
        · have k := sentCold_mask iR iM eR eM _ _ _ _ _ _ hs6_t
          exact k
        · obtain rfl := ok_inj hs6_t; rfl
      · obtain rfl := ok_inj htup2; rfl
    have hcold : (tupToConn tup).incarnation.cold_mask =
        (tupToConn tup2).incarnation.cold_mask := by as_aux_lemma =>
      rcases tup2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, _, _, _, _⟩, _, run⟩ := bind_ok_inv run; simp only [uncurry_apply_pair] at run
      obtain rfl := ok_inj run
      dsimp only [tupToConn]
    exact (congrArg (fun m : U8 => m.val &&& conn.COLD_LIMITED.val) hcold).trans htup2_c
  · obtain rfl := ok_inj run
    rfl

/-- The steps of `Conn::sent` after the retry block keep the `COLD_LIMITED` bit. -/
private theorem after_tuple_mask (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    limBit sent = limBit before := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : limBit coldRow = limBit before := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · exact sentCold_mask iR iM eR eM _ _ _ _ _ _ coldRun
        · obtain rfl := ok_inj coldRun; rfl
      · obtain rfl := ok_inj coldRun; rfl
    · obtain rfl := ok_inj coldRun; rfl
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨self6, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨self7, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨self8, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape self6 self7 self8 sent tc2 more unsent settleRun queuedRun tail
  let beforeIdle := { coldRow with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) =
      ok self6 := idleRun
  have idleKept : self6.incarnation.cold_mask = coldRow.incarnation.cold_mask := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
      obtain rfl := ok_inj idleRun'
      rfl
    | true =>
      simp only [↓reduceIte] at idleRun'
      obtain ⟨_, _, _, _, executed, _⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
      rw [idleRun'] at executed
      obtain rfl := ok_inj executed
      rfl
  have sentMask : sent.incarnation.cold_mask = coldRow.incarnation.cold_mask := by
    rw [tailShape.1, tailShape.2.1]
    exact idleKept
  exact (congrArg (fun m : U8 => m.val &&& conn.COLD_LIMITED.val) sentMask).trans coldKept

/-- **`Conn::sent` keeps the `COLD_LIMITED` bit.** -/
theorem sent_limBit (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    limBit sent = limBit old := by
  apply sent_walk_prefix_karn iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun
    remainder _cold1 _karn _keep _cwnd5
  have mask5 : self5.incarnation.cold_mask = old.incarnation.cold_mask := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have T := tup_mask iR iM eR eM self5 built.plan end1 old.incarnation.send.max now tc1 tuple
    tupleRun
  have A := after_tuple_mask iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder
  exact A.trans (T.trans (congrArg (fun m : U8 => m.val &&& conn.COLD_LIMITED.val) mask5))

end CreditNative

/-! ## The log side -/

/-- A `.sent` entry keeps the loss episode's opening. -/
theorem lossEpisodeStart_snoc_sent (a : Agreed) (tr : List (Entry Msg)) (x : Tx) (m : SendMore) :
    lossEpisodeStart a (tr ++ [.sent x m]) = lossEpisodeStart a tr := by
  cases h0 : (lossEpisode a tr).1 with
  | some ep =>
    refine TcpLayerTopRowRecovery.lossEpisodeStart_snoc_of_eq a tr _ ?_ (fun t y => by
      intro he; cases he)
    rw [TcpLayerTopTimersRowEmitResidual.lossEpisode_snoc_sent]
    simp only [h0]
  | none =>
    have h1 : (lossEpisode a (tr ++ [.sent x m])).1 = none := by
      rw [TcpLayerTopTimersRowEmitResidual.lossEpisode_snoc_sent]
      rw [h0]
      split <;> (try split) <;> (try split) <;> simp_all
    unfold lossEpisodeStart
    rw [h0, h1]
    rfl

/-! ## The clauses across the emit -/

section EmitGate

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

private theorem u64_max_val'' : UScalar.max .U64 = 18446744073709551615 := by
  rw [UScalar.max_def]
  simp [UScalarTy.numBits]

private theorem sat_add_one_val' (a : U64) :
    (core.num.U64.saturating_add a 1#u64).val = min 18446744073709551615 (a.val + 1) := by
  rw [core.num.U64.saturating_add_val_eq, u64_max_val'']
  rfl

/-- **`RowRecovery.fast_gate` across the emit.** -/
theorem emit_fast_gate (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    FastGate row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  intro _
  obtain ⟨n0, s0, lm0, fa0⟩ := h.fast_gate C.hfour
  have sound := C.hRowsP.1.cold_mask_sound at_ row C.hslot
  obtain ⟨e1, he1, -, -, hbud, -, -, hcnt, hkp⟩ :=
    TcpLayerTopTimersRowEmitResidual.sent_cong _ _ _ _ s'.clock row row' s'.built C.hsent sound
  have hcur := C.hcur
  have he : e1 = end1 := UScalar.eq_of_val_eq (by rw [he1, hcur.end_val])
  subst he
  have hag : row'.incarnation.agreed = row.incarnation.agreed := C.hcore.agreed_eq
  have hcred := sent_credit _ _ _ _ s'.clock row row' s'.built C.hsent
  have hseq_le : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
    C.ready.plan_facts.seq_le_max
  obtain ⟨-, -, hnm0, -, -⟩ := emit_send_wf C
  have hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := hnm0
  have hend_ge : s'.built.plan.seq.val ≤ e1.val := by rw [hcur.end_val]; omega
  have hnext' := hcur.next_val
  have hmax' := hcur.max_val
  -- SND.NXT = SND.MAX before gives SND.NXT = SND.MAX after.
  have eqKeep : row.incarnation.send.next = row.incarnation.send.max →
      row'.incarnation.send.next = row'.incarnation.send.max := by
    intro heq
    have hv : row.incarnation.send.next.val = row.incarnation.send.max.val := by rw [heq]
    apply UScalar.eq_of_val_eq
    rw [hnext', hmax']
    split
    · rename_i hes
      have : e1.val = s'.built.plan.seq.val := by rw [hes]
      omega
    · omega
  have hstate : row'.incarnation.state = .SynSent ↔ row.incarnation.state = .SynSent := by
    rw [C.hpost.state_eq]
    split
    · cases row.incarnation.state <;> simp
    · exact Iff.rfl
  refine ⟨fun hne => ?_, fun hs ho => ?_, fun hc => ?_, fun hfa => ?_⟩
  · -- SND.NXT below SND.MAX after: it was below before, and the send stayed at or below SND.MAX.
    have hne0 : row.send.next ≠ row.send.max := fun heq => hne (eqKeep heq)
    have hrec := n0 hne0
    change row'.incarnation.congestion.recover.val + 1 = row'.incarnation.send.max.val
    change row.incarnation.congestion.recover.val + 1 = row.incarnation.send.max.val at hrec
    rw [C.hpost.recover_eq, hmax']
    by_cases hgt : row.incarnation.send.max.val < e1.val
    · exfalso
      apply hne
      apply UScalar.eq_of_val_eq
      change row'.incarnation.send.next.val = row'.incarnation.send.max.val
      rw [hnext', hmax']
      have hne1 : ¬ e1 = s'.built.plan.seq := fun hes => by
        have : e1.val = s'.built.plan.seq.val := by rw [hes]
        omega
      rw [ite_eq_right hne1]
      omega
    · omega
  · change row'.incarnation.congestion.repair = .Sack
    rw [C.hpost.repair_eq]
    exact s0 (fun e => hs (hstate.mpr e)) (by
      change row'.incarnation.agreed.sack = .On at ho
      rw [hag] at ho; exact ho)
  · -- credit left after the send was left before; the send keeps the bit
    have hbit := sent_limBit _ _ _ _ s'.clock row row' s'.built C.hsent
    change TcpLayerTopAckStageGate.limBit row' ≠ 0
    rw [hbit]
    apply lm0
    intro h0
    apply hc
    apply UScalar.eq_of_val_eq
    have h0' : row.incarnation.send_cold.limited_credit = 0#u8 := h0
    have := hcred.1
    rw [h0'] at this
    have hz : (0#u8 : U8).val = 0 := rfl
    change row'.incarnation.send_cold.limited_credit.val = (0#u8 : U8).val
    omega
  · change row'.incarnation.congestion.recovery = .Fast at hfa
    rw [C.hpost.recovery_eq] at hfa
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fa0 hfa
    -- the count after the send
    have hsent : row'.incarnation.send_cold.ep_seg_sent.val = row.incarnation.send_cold.ep_seg_sent.val ∨
        row'.incarnation.send_cold.ep_seg_sent.val = min 18446744073709551615
          (row.incarnation.send_cold.ep_seg_sent.val + 1) := by
      by_cases hc : row.incarnation.congestion.recovery = .Fast ∧ s'.built.plan.seq.val < e1.val
      · right; rw [(hcnt hc).1, sat_add_one_val']
      · left; rw [(hkp hc).1]
    -- an empty ACK occupies nothing: the count is kept
    have hackKeep : s'.built.plan.flags = arrive.ACK → s'.built.plan.text = 0#u64 →
        row'.incarnation.send_cold.ep_seg_sent = row.incarnation.send_cold.ep_seg_sent := by
      intro hf ht
      have hz : (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
        rw [hf]; rewrite [arrive.ACK_eq, arrive.SYN_eq, arrive.FIN_eq]; rfl
      have hocc : ¬ s'.built.plan.seq.val < e1.val := by
        have hne : ¬ e1 ≠ s'.built.plan.seq := fun hne => by
          rcases hcur.end_ne.mp hne with h1 | h1
          · rw [ht] at h1; exact absurd h1 (by simp)
          · exact h1 hz
        have : e1 = s'.built.plan.seq := Classical.not_not.mp hne
        rw [this]; exact Nat.lt_irrefl _
      exact (hkp (fun c => hocc c.2)).1
    have hbudv : row'.incarnation.send_cold.ep_seg_budget = row.incarnation.send_cold.ep_seg_budget :=
      hbud
    refine ⟨eqKeep f1, ?_, ?_, fun hl => ?_, fun hf => ?_, fun hp he => ?_⟩
    · change row'.incarnation.send_cold.limited_credit = 0#u8
      change row.incarnation.send_cold.limited_credit = 0#u8 at f2
      apply UScalar.eq_of_val_eq
      have := hcred.1
      rw [f2] at this
      have h0 : (0#u8 : U8).val = 0 := rfl
      omega
    · change 0 < row'.incarnation.send_cold.ep_seg_budget.val
      rw [hbudv]; exact f3
    · change row'.incarnation.resend = .Lost at hl
      obtain ⟨hres, hcase⟩ := hcur.resend_kept (by rw [hl]; intro c; cases c)
      change row'.incarnation.send_cold.ep_seg_sent.val < row'.incarnation.send_cold.ep_seg_budget.val
      rw [hbudv]
      rcases hcase with ⟨hf, ht⟩ | ⟨-, hb, -⟩
      · rw [hackKeep hf ht]
        exact f4 (by rw [← hres, hl])
      · rcases hsent with h1 | h1 <;> omega
    · change row'.incarnation.resend = .First at hf
      obtain ⟨hres, hcase⟩ := hcur.resend_kept (by rw [hf]; intro c; cases c)
      rcases hcase with ⟨hfl, ht⟩ | ⟨hl, -⟩
      · change row'.incarnation.send_cold.ep_seg_sent.val < row'.incarnation.send_cold.ep_seg_budget.val ∨
          (row'.incarnation.congestion.repair = .Partial ∧ row'.incarnation.send_cold.ep_partial = .Seen)
        rw [hbudv, hackKeep hfl ht, C.hpost.repair_eq, hcred.2]
        exact f5 (by rw [← hres, hf])
      · rw [← hres, hf] at hl; cases hl
    · change row'.incarnation.send_cold.ep_partial = .Seen at hp
      rw [hcred.2] at hp
      have hest : established inc.agreed inc.proto = true := by
        have he' := he
        change established inc.agreed (Inc.appendOwn inc [.entry (.sent tx more)]).proto = true at he'
        rw [appendOwn_proto] at he'
        change established inc.agreed (inc.proto ++ [.sent tx]) = true at he'
        rw [TcpLayerTopTimersSendRfc.established_snoc_sent] at he'
        exact he'
      have hs := f6 hp hest
      change SeenAck inc.agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log)
      rw [appendOwn_entries]
      exact hs.append (lossEpisodeStart_snoc_sent _ _ _ _)

#print axioms emit_fast_gate

end EmitGate

end TcpLayerTopRowEmitRecords
