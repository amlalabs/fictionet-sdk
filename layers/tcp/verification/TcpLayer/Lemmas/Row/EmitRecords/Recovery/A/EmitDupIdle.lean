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
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.Reads.FinMaskTestBit
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Stream.CwndBnd.Row
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentIdleFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupCursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupleKept
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto)
open TcpLayerTopRowsInvPlus (RowsInvPlus)
open TcpLayerTopRowRecovery (RowRecovery FlightCover)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved rowSendMore emitCallsEvs)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitAuxNil RowEmitStepResidual)
open TcpLayerTopTimersRowEmitResidual (SentPost PlanFlagFacts HeldBelow)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # TcpLayerTopRowEmitRecordsRecoveryA: `newreno_sync` and `flight_cover` of the changed row across a row emit

`RowRecovery.newreno_sync` and `RowRecovery.flight_cover` of the row a `Layer.emit` changed, against its log with the send
appended, from the old row's records and the facts of the emit (`EmitRecCtx`), through the send
frames of `TcpLayerTopRowRecovery` (`newreno_sync_sent`, `flightCover_sent`, `flightCover_of`), with the native fact
that `Conn::sent` raises `largest_flight_segment` to the segment's text (`sent_largest`). -/

/-- `x` and `x - 1` differ in `UInt32`. -/
theorem ofNat_ne_sub_one' (m : Nat) :
    (UInt32.ofNat m == UInt32.ofNat m - 1) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro h
  have h2 := congrArg UInt32.toNat h
  rw [UInt32.toNat_sub] at h2
  simp only [UInt32.toNat_ofNat'] at h2
  have : (1 : UInt32).toNat = 1 := rfl
  rw [this] at h2
  omega

section Native

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_walk_prefix
  sent_tail_shape)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## `Conn::sent` and `largest_flight_segment`

`Conn::sent` (output.rs) raises `largest_flight_segment` to a segment's text in its retry
block (`max64`) and writes it nowhere else: `resent`, `sent_cold` and the steps after the
retry block keep it. -/

/-- The cold tail of `Conn::sent_cold` keeps `largest_flight_segment`. -/
private theorem coldTail_largest (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM row plan pm endSeq now = ok row') :
    row'.incarnation.send_cold.largest_flight_segment =
      row.incarnation.send_cold.largest_flight_segment := by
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
  have k3 : sc.largest_flight_segment = self2.incarnation.send_cold.largest_flight_segment := by
    split at hsc
    · obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      obtain rfl := ok_inj hsc; rfl
    · obtain rfl := ok_inj hsc; rfl
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨sc1, hsc1, h⟩ := bind_ok_inv h
  have k4 : sc1.largest_flight_segment = sc.largest_flight_segment := by
    split at hsc1
    · obtain ⟨_, rfl⟩ := TcpLayerTopTimersEmitSent.round_sent_ok hsc1; rfl
    · obtain rfl := ok_inj hsc1; rfl
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have k5 : row'.incarnation.send_cold.largest_flight_segment = sc1.largest_flight_segment := by
    split at h
    · split at h
      · obtain rfl := ok_inj h; rfl
      · obtain rfl := ok_inj h; rfl
    · obtain rfl := ok_inj h; rfl
  rw [k5, k4, k3, k2, k1]

/-- `Conn::sent_cold` keeps `largest_flight_segment`. -/
private theorem sentCold_largest (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : output.Conn.sent_cold iR iM eR eM row plan pm endSeq now = ok row') :
    row'.incarnation.send_cold.largest_flight_segment =
      row.incarnation.send_cold.largest_flight_segment := by
  obtain ⟨_, hcnt⟩ := TcpLayerTopTimersEmitSent.sent_cold_counted iR iM eR eM h
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq iR iM eR eM row plan pm endSeq now hcnt] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h; rfl
    · have k := coldTail_largest iR iM eR eM _ _ _ _ _ _ h
      exact k
  · have k := coldTail_largest iR iM eR eM _ _ _ _ _ _ h
    exact k

/-- The retry block of `Conn::sent` raises `largest_flight_segment` to the text. -/
private theorem tup_largest (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup) :
    (tupToConn tup).incarnation.send_cold.largest_flight_segment.val =
      if 0 < plan.text.val then
        max self5.incarnation.send_cold.largest_flight_segment.val plan.text.val
      else self5.incarnation.send_cold.largest_flight_segment.val := by
  unfold sentTupStep at run
  split at run
  · obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨tup2, htup2, run⟩ := bind_ok_inv run
    have htup2_c : (tupToConn tup2).incarnation.send_cold.largest_flight_segment.val =
        if 0 < plan.text.val then
          max self5.incarnation.send_cold.largest_flight_segment.val plan.text.val
        else self5.incarnation.send_cold.largest_flight_segment.val := by as_aux_lemma =>
      split at htup2
      · rename_i hpos
        have hpos' : 0 < plan.text.val := by
          simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff] using hpos
        obtain ⟨largest, hlg, htup2⟩ := bind_ok_inv htup2
        simp only [lift, bind_ok] at htup2
        obtain ⟨self6_t, hs6_t, htup2⟩ := bind_ok_inv htup2
        have hs6 : self6_t.incarnation.send_cold.largest_flight_segment = largest := by
          split at hs6_t
          · exact sentCold_largest iR iM eR eM _ _ _ _ _ _ hs6_t
          · obtain rfl := ok_inj hs6_t; rfl
        obtain ⟨⟨_, _⟩, _, htup2⟩ := bind_ok_inv htup2; simp only [uncurry_apply_pair] at htup2
        obtain rfl := ok_inj htup2
        dsimp only [tupToConn]
        rw [hs6, ite_eq_left_of_eq_true _ _ (eq_true hpos')]
        exact TcpEffect.max64_val hlg
      · rename_i hnpos
        have hnpos' : ¬ 0 < plan.text.val := by
          simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff] using hnpos
        obtain rfl := ok_inj htup2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnpos')]
        dsimp only [tupToConn]
    have hcold : (tupToConn tup).incarnation.send_cold =
        (tupToConn tup2).incarnation.send_cold := by as_aux_lemma =>
      rcases tup2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, _, _, _, _⟩, _, run⟩ := bind_ok_inv run; simp only [uncurry_apply_pair] at run
      obtain rfl := ok_inj run
      dsimp only [tupToConn]
    rw [hcold]
    exact htup2_c
  · rename_i hno
    have hnpos : ¬ 0 < plan.text.val := fun hp =>
      hno (by simp [TcpLayerTopTimersTickRow.uscalar_gt_iff, hp])
    obtain rfl := ok_inj run
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnpos)]
    dsimp only [tupToConn]

/-- The steps of `Conn::sent` after the retry block keep `largest_flight_segment`. -/
private theorem after_tuple_largest (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    sent.incarnation.send_cold.largest_flight_segment =
      before.incarnation.send_cold.largest_flight_segment := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : coldRow.incarnation.send_cold.largest_flight_segment =
      before.incarnation.send_cold.largest_flight_segment := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · exact sentCold_largest iR iM eR eM _ _ _ _ _ _ coldRun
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

/-- **`Conn::sent` and `largest_flight_segment`**: it does not fall, and a segment with text
leaves it at least that text. -/
theorem sent_largest (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    old.incarnation.send_cold.largest_flight_segment.val ≤
        sent.incarnation.send_cold.largest_flight_segment.val ∧
      (0 < built.plan.text.val →
        built.plan.text.val ≤ sent.incarnation.send_cold.largest_flight_segment.val) := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun
    remainder cold1
  have cold5 : self5.incarnation.send_cold = { self1.incarnation.send_cold with
      first_syn_ack := self5.incarnation.send_cold.first_syn_ack } := by
    rw [shape5, shape4, shape3, shape2]
  have tupL := tup_largest iR iM eR eM self5 built.plan end1 old.incarnation.send.max now tc1
    tuple tupleRun
  have afterL := after_tuple_largest iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder
  rw [show self5.incarnation.send_cold.largest_flight_segment =
      self1.incarnation.send_cold.largest_flight_segment from
    congrArg (·.largest_flight_segment) cold5, cold1.1] at tupL
  rw [afterL, tupL]
  split_ifs with hpos
  · exact ⟨Nat.le_max_left _ _, fun _ => Nat.le_max_right _ _⟩
  · exact ⟨Nat.le_refl _, fun h => absurd h hpos⟩

end Native

section LimitedNative

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_walk_prefix
  sent_tail_shape)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## `Conn::sent` and `limited_sent`

`Conn::sent_cold` adds a segment's text to `limited_sent` when it spends Limited Transmit credit
(`scLimited`: credit left, text, at SND.MAX, the flight at or above cwnd) and nothing else in
`Conn::sent` writes it, so it never falls; the retry block calls `sent_cold` for a segment with
text when one of `COLD_TX`, `COLD_IW`, `COLD_LIMITED` is set. -/

private theorem satAdd_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) U64.max := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U64 = U64.max := by scalar_tac
  rw [hmax]
  change min U64.max (a.val + b.val) % 2 ^ UScalarTy.U64.numBits = min (a.val + b.val) U64.max
  have hlt : min U64.max (a.val + b.val) < 2 ^ UScalarTy.U64.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

/-- The cold tail of `Conn::sent_cold` keeps `limited_sent`. -/
private theorem coldTail_limited (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM row plan pm endSeq now = ok row') :
    row'.incarnation.send_cold.limited_sent = row.incarnation.send_cold.limited_sent := by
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
  have k3 : sc.limited_sent = self2.incarnation.send_cold.limited_sent := by
    split at hsc
    · obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      obtain rfl := ok_inj hsc; rfl
    · obtain rfl := ok_inj hsc; rfl
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨sc1, hsc1, h⟩ := bind_ok_inv h
  have k4 : sc1.limited_sent = sc.limited_sent := by
    split at hsc1
    · obtain ⟨_, rfl⟩ := TcpLayerTopTimersEmitSent.round_sent_ok hsc1; rfl
    · obtain rfl := ok_inj hsc1; rfl
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have k5 : row'.incarnation.send_cold.limited_sent = sc1.limited_sent := by
    split at h
    · split at h
      · obtain rfl := ok_inj h; rfl
      · obtain rfl := ok_inj h; rfl
    · obtain rfl := ok_inj h; rfl
  rw [k5, k4, k3, k2, k1]

/-- `Conn::sent_cold` sets `limited_sent` as `scLimited` does. -/
private theorem sentCold_limited (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64) {counted : Bool}
    (hcnt : TcpEffect.sentColdCounted iR iM eR eM row = ok counted)
    (h : output.Conn.sent_cold iR iM eR eM row plan pm endSeq now = ok row') :
    row'.incarnation.send_cold.limited_sent =
      (TcpLayerTopTimersEmitSent.scLimited row plan pm counted).limited_sent := by
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq iR iM eR eM row plan pm endSeq now hcnt] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h; rfl
    · exact coldTail_limited iR iM eR eM _ _ _ _ _ _ h
  · exact coldTail_limited iR iM eR eM _ _ _ _ _ _ h

/-- `scLimited` never lowers `limited_sent`, and a spend adds the text (saturating). -/
private theorem scLimited_limited (row : conn.Conn B E) (plan : output.Plan) (pm : U64)
    (counted : Bool) :
    row.incarnation.send_cold.limited_sent.val ≤
        (TcpLayerTopTimersEmitSent.scLimited row plan pm counted).limited_sent.val ∧
      (row.incarnation.send_cold.limited_credit ≠ 0#u8 → 0 < plan.text.val → plan.seq = pm →
        row.incarnation.congestion.cwnd.val ≤ pm.val - row.incarnation.send.una.val →
        (TcpLayerTopTimersEmitSent.scLimited row plan pm counted).limited_sent.val =
          min (row.incarnation.send_cold.limited_sent.val + plan.text.val) U64.max) := by
  have hb : row.incarnation.send_cold.limited_sent.val ≤ U64.max := by scalar_tac
  dsimp only [TcpLayerTopTimersEmitSent.scLimited]
  refine ⟨?_, fun hc ht hs hw => ?_⟩
  · split
    · rw [satAdd_val]; omega
    · exact Nat.le_refl _
  · have hsub : (core.num.U64.saturating_sub pm row.incarnation.send.una).val =
        pm.val - row.incarnation.send.una.val := by
      simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
      have ha := pm.hBounds
      simp only [UScalar.val, BitVec.toNat_ofNat] at *
      simp only [UScalarTy.numBits] at *
      omega
    split
    · exact satAdd_val _ _
    · rename_i hn
      exfalso
      apply hn
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨?_, ?_⟩, hs⟩, Or.inl ?_⟩
      · have : row.incarnation.send_cold.limited_credit.val ≠ 0 := fun h0 =>
          hc (UScalar.eq_of_val_eq h0)
        scalar_tac
      · scalar_tac
      · have : row.incarnation.congestion.cwnd.val ≤
            (core.num.U64.saturating_sub pm row.incarnation.send.una).val := by rw [hsub]; exact hw
        scalar_tac

/-- The retry block of `Conn::sent` on `limited_sent`. -/
private theorem tup_limited (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup) :
    self5.incarnation.send_cold.limited_sent.val ≤
        (tupToConn tup).incarnation.send_cold.limited_sent.val ∧
      (self5.incarnation.send_cold.limited_credit ≠ 0#u8 → 0 < plan.text.val →
        plan.seq = prev_max →
        self5.incarnation.congestion.cwnd.val ≤ prev_max.val - self5.incarnation.send.una.val →
        (self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) ≠ 0#u8 →
        min (self5.incarnation.send_cold.limited_sent.val + plan.text.val) U64.max ≤
          (tupToConn tup).incarnation.send_cold.limited_sent.val) := by
  unfold sentTupStep at run
  split at run
  · obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨tup2, htup2, run⟩ := bind_ok_inv run
    have htup2_c : self5.incarnation.send_cold.limited_sent.val ≤
          (tupToConn tup2).incarnation.send_cold.limited_sent.val ∧
        (self5.incarnation.send_cold.limited_credit ≠ 0#u8 → 0 < plan.text.val →
          plan.seq = prev_max →
          self5.incarnation.congestion.cwnd.val ≤ prev_max.val - self5.incarnation.send.una.val →
          (self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) ≠ 0#u8 →
          min (self5.incarnation.send_cold.limited_sent.val + plan.text.val) U64.max ≤
            (tupToConn tup2).incarnation.send_cold.limited_sent.val) := by as_aux_lemma =>
      split at htup2
      · obtain ⟨largest, _, htup2⟩ := bind_ok_inv htup2
        simp only [lift, bind_ok] at htup2
        obtain ⟨self6_t, hs6_t, htup2⟩ := bind_ok_inv htup2
        obtain ⟨⟨_, _⟩, _, htup2⟩ := bind_ok_inv htup2; simp only [uncurry_apply_pair] at htup2
        obtain rfl := ok_inj htup2
        dsimp only [tupToConn]
        split at hs6_t
        · rename_i hmask
          obtain ⟨counted, hcnt⟩ := TcpLayerTopTimersEmitSent.sent_cold_counted iR iM eR eM hs6_t
          rw [sentCold_limited iR iM eR eM _ _ _ _ _ _ hcnt hs6_t]
          have sc := scLimited_limited
            { self5 with incarnation.send_cold.largest_flight_segment := largest } plan prev_max counted
          exact ⟨sc.1, fun hc ht hs hw _ => Nat.le_of_eq (sc.2 hc ht hs hw).symm⟩
        · rename_i hmask
          obtain rfl := ok_inj hs6_t
          exact ⟨Nat.le_refl _, fun _ _ _ _ hm => absurd (bne_iff_ne.mpr hm) hmask⟩
      · rename_i hnpos
        have hnpos' : ¬ 0 < plan.text.val := by
          simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff] using hnpos
        obtain rfl := ok_inj htup2
        exact ⟨Nat.le_refl _, fun _ ht => absurd ht hnpos'⟩
    have hcold : (tupToConn tup).incarnation.send_cold =
        (tupToConn tup2).incarnation.send_cold := by as_aux_lemma =>
      rcases tup2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, _, _, _, _⟩, _, run⟩ := bind_ok_inv run; simp only [uncurry_apply_pair] at run
      obtain rfl := ok_inj run
      dsimp only [tupToConn]
    rw [hcold]
    exact htup2_c
  · rename_i hno
    have hnpos : ¬ 0 < plan.text.val := fun hp =>
      hno (by simp [TcpLayerTopTimersTickRow.uscalar_gt_iff, hp])
    obtain rfl := ok_inj run
    exact ⟨Nat.le_refl _, fun _ ht => absurd ht hnpos⟩

/-- The steps of `Conn::sent` after the retry block never lower `limited_sent`. -/
private theorem after_tuple_limited (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    before.incarnation.send_cold.limited_sent.val ≤
      sent.incarnation.send_cold.limited_sent.val := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : before.incarnation.send_cold.limited_sent.val ≤
      coldRow.incarnation.send_cold.limited_sent.val := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · obtain ⟨counted, hcnt⟩ := TcpLayerTopTimersEmitSent.sent_cold_counted iR iM eR eM coldRun
          rw [sentCold_limited iR iM eR eM _ _ _ _ _ _ hcnt coldRun]
          exact (scLimited_limited before plan prevMax counted).1
        · obtain rfl := ok_inj coldRun; exact Nat.le_refl _
      · obtain rfl := ok_inj coldRun; exact Nat.le_refl _
    · obtain rfl := ok_inj coldRun; exact Nat.le_refl _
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

/-- **`Conn::sent` and `limited_sent`**: it does not fall, and a segment with text at SND.MAX
that spends Limited Transmit credit (credit left, the flight at or above cwnd, a cold bit set)
adds its text, saturating. -/
theorem sent_limited (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    old.incarnation.send_cold.limited_sent.val ≤ sent.incarnation.send_cold.limited_sent.val ∧
      (old.incarnation.send_cold.limited_credit ≠ 0#u8 → 0 < built.plan.text.val →
        built.plan.seq = old.incarnation.send.max →
        old.incarnation.congestion.cwnd.val ≤
          old.incarnation.send.max.val - old.incarnation.send.una.val →
        (old.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) ≠ 0#u8 →
        min (old.incarnation.send_cold.limited_sent.val + built.plan.text.val) U64.max ≤
          sent.incarnation.send_cold.limited_sent.val) := by
  apply TcpLayerTopTimersBurstSent.sent_walk_prefix_karn iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun
    remainder cold1 _karn _keep cwnd45
  have cold5 : self5.incarnation.send_cold = { self1.incarnation.send_cold with
      first_syn_ack := self5.incarnation.send_cold.first_syn_ack } := by
    rw [shape5, shape4, shape3, shape2]
  have cwnd5 : self5.incarnation.congestion.cwnd.val ≤ self1.incarnation.congestion.cwnd.val := by
    exact Nat.le_trans cwnd45 (by rw [shape4, shape3, shape2])
  have cwndOld : self5.incarnation.congestion.cwnd.val ≤ old.incarnation.congestion.cwnd.val := by
    rw [← cold1.2.2.2]
    exact cwnd5
  have mask5 : self5.incarnation.cold_mask = old.incarnation.cold_mask := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have una5 : self5.incarnation.send.una = old.incarnation.send.una := by
    rw [shape5, shape4, shape3, shape2, shape1]
  obtain ⟨tupMono, tupSpend⟩ := tup_limited iR iM eR eM self5 built.plan end1 old.incarnation.send.max
    now tc1 tuple tupleRun
  have afterL := after_tuple_limited iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder
  have sent5 : self5.incarnation.send_cold.limited_sent =
      self1.incarnation.send_cold.limited_sent := congrArg (·.limited_sent) cold5
  have credit5 : self5.incarnation.send_cold.limited_credit =
      self1.incarnation.send_cold.limited_credit := congrArg (·.limited_credit) cold5
  rw [sent5] at tupMono tupSpend
  rw [credit5] at tupSpend
  rw [cold1.2.1] at tupMono
  rw [cold1.2.1, cold1.2.2.1, mask5, una5] at tupSpend
  exact ⟨Nat.le_trans tupMono afterL,
    fun hc ht hs hw hm => Nat.le_trans (tupSpend hc ht hs (Nat.le_trans cwndOld hw) hm) afterL⟩

end LimitedNative

section Emit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- The end of the emitted segment's sequence space from its SYN and FIN bits. -/
theorem emit_end_val (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    end1.val = s'.built.plan.seq.val + s'.built.plan.text.val +
      (if s'.built.plan.flags.val.testBit 1 then 1 else 0) +
      (if s'.built.plan.flags.val.testBit 0 then 1 else 0) := by
  have hev := C.hcur.end_val
  rw [TcpLayerTopTimersRowEmitActive.synMask_testBit, finMask_testBit] at hev
  exact hev

/-- The emitted segment's sequence space is the plan's: from SND of the plan up to `end1`. -/
theorem emit_segLen (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    tx.seg.segLen + s'.built.plan.seq.val = end1.val := by
  have htxseg : tx.seg = seg := by rw [C.htx]
  rw [emit_end_val C, htxseg]
  unfold Segment.segLen
  rw [C.hdlen, C.hsyn, C.hfin]
  split_ifs <;> omega

/-- The SND fields of the old row its slot invariant bounds. -/
theorem emit_send_wf (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.next.val ∧
      row.send.next.val ≤ row.send.max.val ∧ row.send.max.val < seq.LIMIT.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826 := by
  have h1 := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).iss_le_una
  have h2 := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).una_le_next
  have h3 := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).next_le_max
  have h4 := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).max_lt_limit
  have h5 := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).send_room
  exact ⟨h1, h2, h3, h4, (span_of_room h5)⟩

/-- The old row's reads. -/
theorem emit_old_reads (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    RowReads deviceMtu row inc :=
  C.hRowsP.reads C.hslot (by rw [C.hcs_nm]; simp)

/-- A row whose SYN is unacknowledged is in SYN-SENT, SYN-RECEIVED, FIN-WAIT-1 or CLOSING. -/
theorem emit_syn_unacked_state (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (hui : row.send.una = row.send.iss) :
    row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
      row.state = .Closing :=
  (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot C.hfour).2 hui

/-- `Conn::sent` does not lower `largest_flight_segment` and raises it to the segment's text. -/
theorem emit_largest (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    row.send_cold.largest_flight_segment.val ≤ row'.send_cold.largest_flight_segment.val ∧
      (0 < s'.built.plan.text.val →
        s'.built.plan.text.val ≤ row'.send_cold.largest_flight_segment.val) :=
  sent_largest _ _ _ _ s'.clock row row' s'.built C.hsent

/-! ## `limited_sync` -/

theorem limitedSent_snoc_sent (a : Agreed) (tr : List (Entry Msg)) (x : Tx) (m : SendMore) :
    limitedSent a (tr ++ [.sent x m]) =
      if (limitedTransmitAllowed a tr &&
          (congestionNow tr).any (fun c => decide (c.cwnd ≤ flightSize a (proj tr))) &&
          (x.seg.header.seq == (sndState a (proj tr)).nxt)) = true then
        limitedSent a tr + newOctets a (proj tr) x.seg
      else limitedSent a tr := by
  unfold limitedSent
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem sentNew_snoc (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg) :
    sentNew a (tr ++ [e]) = sentNew a tr +
      (match e with
       | .sent x _ => newOctets a (proj tr) x.seg
       | _ => 0) := by
  unfold sentNew
  rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  cases e <;> rfl

private theorem limitedSent_snoc_le (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg) :
    limitedSent a (tr ++ [e]) ≤ limitedSent a tr +
      (match e with
       | .sent x _ => newOctets a (proj tr) x.seg
       | _ => 0) := by
  unfold limitedSent
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e <;> dsimp only <;> (try split) <;> omega

/-- The Limited Transmit octets are new octets sent: at most `sentNew`. -/
theorem limitedSent_le_sentNew (a : Agreed) (tr : List (Entry Msg)) :
    limitedSent a tr ≤ sentNew a tr := by
  induction tr using List.reverseRecOn with
  | nil => exact Nat.le_of_eq (by unfold limitedSent sentNew; rfl)
  | append_singleton tr e ih =>
    rw [sentNew_snoc]
    have step := limitedSent_snoc_le a tr e
    omega

theorem newOctets_le_length (a : Agreed) (p : List Event) (s : Segment) :
    newOctets a p s ≤ s.data.length := by
  unfold newOctets
  split
  · exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  · exact Nat.zero_le _

private theorem sndStep_synAcked_none (a : Agreed) (st : SndState) (pe : List Event × Event)
    (hiss : st.iss = none) (hsa : st.synAcked = false)
    (hnsyn : ∀ x, pe.2 = .sent x → x.seg.isSyn = false) :
    (sndStep a st pe).synAcked = false := by
  unfold sndStep
  cases he : pe.2 with
  | sent x =>
    have hns := hnsyn x he
    dsimp only
    by_cases h1 : x.seg.header.flags.rst || keepAliveForm st x.seg
    · simp [h1, hiss, hsa]
    · simp [h1, hiss, hns, hsa]
  | received r => simp [hiss, hsa]
  | _ => simp [hsa]

/-- With none of our SYNs in the log the send state never sees our SYN acknowledged. -/
theorem sndState_synAcked_of_ourSyns_nil (a : Agreed) (p : List Event)
    (h : ourSyns p = []) : (sndState a p).synAcked = false := by
  have hfold : ∀ (xs : List (List Event × Event)) (st : SndState),
      st.iss = none → st.synAcked = false →
      (∀ pe ∈ xs, ∀ x, pe.2 = .sent x → x.seg.isSyn = false) →
      (xs.foldl (sndStep a) st).synAcked = false := by
    intro xs
    induction xs with
    | nil => intro st _ hsa _; exact hsa
    | cons pe rest ih =>
      intro st hst hsa hall
      simp only [List.foldl_cons]
      exact ih (sndStep a st pe)
        (TcpLayerTopTimersTickRow.sndStep_iss_none a st pe hst (hall pe List.mem_cons_self))
        (sndStep_synAcked_none a st pe hst hsa (hall pe List.mem_cons_self))
        (fun q hq => hall q (List.mem_cons_of_mem pe hq))
  unfold sndState
  apply hfold (withPrefix p) SndState.init rfl rfl
  intro pe hpe x hx
  by_contra hsyn
  have hsyn_t : x.seg.isSyn = true := by cases h' : x.seg.isSyn <;> simp_all
  have hmem_p : Event.sent x ∈ p := by
    have := TcpLayerTopTimersTickRow.mem_withPrefixAux_snd hpe
    rwa [hx] at this
  have hmem_tx : x ∈ txs p := List.mem_filterMap.mpr ⟨.sent x, hmem_p, rfl⟩
  have : x.seg ∈ ourSyns p := by
    unfold ourSyns
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hmem_tx, rfl⟩, hsyn_t⟩
  rw [h] at this
  cases this

theorem sentNew_le_max {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l0 : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {i : Inc Msg}
    (hrm : RowMatchesInc deviceMtu lwB lwE l0 nm r i) (hf : HasFourTuple r.state)
    (hum : r.send.una.val ≤ r.send.max.val) :
    sentNew i.agreed (entries i.log) ≤ r.send.max.val :=
  (TcpLayerTopStreamCwndBndRow.sentNew_le_max_sub_iss hrm hf hum).trans (Nat.sub_le ..)

theorem u32_sub_toNat {x y : Nat} (hle : y ≤ x) (hlt : x - y < 2 ^ 32) :
    (UInt32.ofNat x - UInt32.ofNat y).toNat = x - y := by
  rw [UInt32.toNat_sub]
  simp only [UInt32.toNat_ofNat']
  omega

/-- **`RowRecovery.dup_idle` across the emit.** A send is no receipt and no timeout, so the
count is kept; SND.UNA is kept and SND.MAX does not shrink, so nothing outstanding after the
send means nothing outstanding before it. -/
theorem emit_dup_idle (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    TcpLayerTopRowRecovery.DupIdle row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  intro _ hidle
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have hag : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  rw [hag, hent, TcpLayerTopRowRecovery.dupAcks_snoc_nonrx _ _ _ (fun _ _ e => by cases e)
    (fun _ e => by cases e)]
  apply h.dup_idle C.hfour
  have hu : row'.incarnation.send.una = row.incarnation.send.una := C.hcur.una
  have hm := C.hcur.max_val
  have unaMax : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
  have hv := congrArg UScalar.val hidle
  change row'.incarnation.send.una.val = row'.incarnation.send.max.val at hv
  rw [hu, hm] at hv
  apply UScalar.eq_of_val_eq
  change row.incarnation.send.una.val = row.incarnation.send.max.val
  omega

end Emit

#print axioms emit_dup_idle
end TcpLayerTopRowEmitRecords
