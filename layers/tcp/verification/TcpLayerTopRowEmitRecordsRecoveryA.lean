import TcpLayerTopRowEmitRecordsReads

/-! # TcpLayerTopRowEmitRecordsRecoveryA: `newreno_sync` and `flight_cover` of the changed row across a row emit

`RowRecovery.newreno_sync` and `RowRecovery.flight_cover` of the row a `Layer.emit` changed, against its log with the send
appended, from the old row's records and the facts of the emit (`EmitRecCtx`), through the send
frames of `TcpLayerTopRowRecovery` (`newreno_sync_sent`, `flightCover_sent`, `flightCover_of`), with the native fact
that `Conn::sent` raises `largest_flight_segment` to the segment's text (`sent_largest`). -/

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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

/-- `x` and `x - 1` differ in `UInt32`. -/
private theorem ofNat_ne_sub_one' (m : Nat) :
    (UInt32.ofNat m == UInt32.ofNat m - 1) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro h
  have h2 := congrArg UInt32.toNat h
  rw [UInt32.toNat_sub] at h2
  simp only [UInt32.toNat_ofNat'] at h2
  have : (1 : UInt32).toNat = 1 := rfl
  rw [this] at h2
  omega

/-! ## `Conn::sent` and `largest_flight_segment`

`Conn::sent` (output.rs) raises `largest_flight_segment` to a segment's text in its retry
block (`max64`) and writes it nowhere else: `resent`, `sent_cold` and the steps after the
retry block keep it. -/

section Native

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_walk_prefix
  sent_tail_shape)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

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
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at h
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
        exact TcpLayerSegmentOut.max64_val _ _ _ hlg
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
        _, _, _, _, _, _, _, _, _, _, _, _, _⟩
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
  have cold5 : self5.incarnation.send_cold = self1.incarnation.send_cold := by
    rw [shape5, shape4, shape3, shape2]
  have tupL := tup_largest iR iM eR eM self5 built.plan end1 old.incarnation.send.max now tc1
    tuple tupleRun
  have afterL := after_tuple_largest iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder
  rw [cold5, cold1.1] at tupL
  rw [afterL, tupL]
  split_ifs with hpos
  · exact ⟨Nat.le_max_left _ _, fun _ => Nat.le_max_right _ _⟩
  · exact ⟨Nat.le_refl _, fun h => absurd h hpos⟩

end Native

/-! ## `Conn::sent` and `limited_sent`

`Conn::sent_cold` adds a segment's text to `limited_sent` when it spends Limited Transmit credit
(`scLimited`: credit left, text, at SND.MAX, the flight at or above cwnd) and nothing else in
`Conn::sent` writes it, so it never falls; the retry block calls `sent_cold` for a segment with
text when one of `COLD_TX`, `COLD_IW`, `COLD_LIMITED` is set. -/

section LimitedNative

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_walk_prefix
  sent_tail_shape)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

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
    (pm endSeq now : U64)
    (h : output.Conn.sent_cold iR iM eR eM row plan pm endSeq now = ok row') :
    row'.incarnation.send_cold.limited_sent =
      (TcpLayerTopTimersEmitSent.scLimited row plan pm).limited_sent := by
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h; rfl
    · exact coldTail_limited iR iM eR eM _ _ _ _ _ _ h
  · exact coldTail_limited iR iM eR eM _ _ _ _ _ _ h

/-- `scLimited` never lowers `limited_sent`, and a spend adds the text (saturating). -/
private theorem scLimited_limited (row : conn.Conn B E) (plan : output.Plan) (pm : U64) :
    row.incarnation.send_cold.limited_sent.val ≤
        (TcpLayerTopTimersEmitSent.scLimited row plan pm).limited_sent.val ∧
      (row.incarnation.send_cold.limited_credit ≠ 0#u8 → 0 < plan.text.val → plan.seq = pm →
        row.incarnation.congestion.cwnd.val ≤ pm.val - row.incarnation.send.una.val →
        (TcpLayerTopTimersEmitSent.scLimited row plan pm).limited_sent.val =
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
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨?_, ?_⟩, hs⟩, ?_⟩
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
          rw [sentCold_limited iR iM eR eM _ _ _ _ _ _ hs6_t]
          have sc := scLimited_limited
            { self5 with incarnation.send_cold.largest_flight_segment := largest } plan prev_max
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
        _, _, _, _, _, _, _, _, _, _, _, _, _⟩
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
        · rw [sentCold_limited iR iM eR eM _ _ _ _ _ _ coldRun]
          exact (scLimited_limited before plan prevMax).1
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
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun
    remainder cold1
  have cold5 : self5.incarnation.send_cold = self1.incarnation.send_cold := by
    rw [shape5, shape4, shape3, shape2]
  have cwnd5 : self5.incarnation.congestion.cwnd = self1.incarnation.congestion.cwnd := by
    rw [shape5, shape4, shape3, shape2]
  have mask5 : self5.incarnation.cold_mask = old.incarnation.cold_mask := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have una5 : self5.incarnation.send.una = old.incarnation.send.una := by
    rw [shape5, shape4, shape3, shape2, shape1]
  obtain ⟨tupMono, tupSpend⟩ := tup_limited iR iM eR eM self5 built.plan end1 old.incarnation.send.max
    now tc1 tuple tupleRun
  have afterL := after_tuple_limited iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder
  rw [cold5, cold1.2.1] at tupMono
  rw [cold5, cold1.2.1, cold1.2.2.1, cwnd5, cold1.2.2.2, mask5, una5] at tupSpend
  exact ⟨Nat.le_trans tupMono afterL,
    fun hc ht hs hw hm => Nat.le_trans (tupSpend hc ht hs hw hm) afterL⟩

end LimitedNative

section Emit

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- The end of the emitted segment's sequence space from its SYN and FIN bits. -/
theorem emit_end_val (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    end1.val = s'.built.plan.seq.val + s'.built.plan.text.val +
      (if s'.built.plan.flags.val.testBit 1 then 1 else 0) +
      (if s'.built.plan.flags.val.testBit 0 then 1 else 0) := by
  have hev := C.hcur.end_val
  rw [TcpLayerTopTimersRowEmitActive.synMask_testBit, finMask_testBit] at hev
  exact hev

/-- The emitted segment's sequence space is the plan's: from SND of the plan up to `end1`. -/
theorem emit_segLen (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    tx.seg.segLen + s'.built.plan.seq.val = end1.val := by
  have htxseg : tx.seg = seg := by rw [C.htx]
  rw [emit_end_val C, htxseg]
  unfold Segment.segLen
  rw [C.hdlen, C.hsyn, C.hfin]
  split_ifs <;> omega

/-- The SND fields of the old row its slot invariant bounds. -/
theorem emit_send_wf (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.next.val ∧
      row.send.next.val ≤ row.send.max.val ∧ row.send.max.val < seq.LIMIT.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826 := by
  obtain ⟨_, h1, h2, h3, h4, h5, _⟩ :=
    (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 C.hfour
  exact ⟨h1, h2, h3, h4, (span_of_room h5)⟩

/-- The old row's reads. -/
theorem emit_old_reads (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    RowReads row inc :=
  C.hRowsP.reads C.hslot (by rw [C.hcs_nm]; simp)

/-- A row whose SYN is unacknowledged is in SYN-SENT, SYN-RECEIVED, FIN-WAIT-1 or CLOSING. -/
theorem emit_syn_unacked_state (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (hui : row.send.una = row.send.iss) :
    row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
      row.state = .Closing :=
  (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot C.hfour).2 hui

/-- **NewReno's `recover` on a row whose SYN has not gone** (SND.MAX = ISS): it is the ISS.
SYN-SENT has it (`SynSentFresh.recover_iss`), a seated SYN-RECEIVED row too (`SynRecvCong.recover_unsent`); a FIN-WAIT-1 or CLOSING row has sent its FIN, so
SND.MAX is past ISS. -/
theorem emit_recover_unsent (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (hmi : row.send.max = row.send.iss) :
    row.congestion.recover = row.send.iss := by
  have hR := emit_old_reads C
  obtain ⟨hiu, hun, hnm, _, _⟩ := emit_send_wf C
  have hmiv : row.send.max.val = row.send.iss.val := congrArg (·.val) hmi
  have hui : row.send.una = row.send.iss := by
    apply UScalar.eq_of_val_eq
    change row.incarnation.send.una.val = row.incarnation.send.iss.val
    change row.incarnation.send.max.val = row.incarnation.send.iss.val at hmiv
    change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at hiu
    have : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
    ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
  rcases emit_syn_unacked_state C hui with st | st | st | st
  · exact (hR.syn_sent st).recover_iss
  · exact (hR.syn_recv_fresh st).recover_unsent hmi (fun hd => C.ready.syn_seated ⟨hd, Or.inr st, hmi⟩)
  all_goals
    exfalso
    have hcl : row.state = .FinWait1 ∨ row.state = .Closing := by
      first | exact Or.inl st | exact Or.inr st
    have hne : row.send.fin ≠ conn.Fin.None := by
      rcases hcl with e | e
      · exact C.hrm0.fin_in_closing (Or.inl e)
      · exact C.hrm0.fin_in_closing (Or.inr (Or.inr (Or.inl e)))
    have hnq : row.send.fin ≠ conn.Fin.Queued := C.hrm0.syn_unacked_fin_sent C.hfour hui hcl
    cases hf : row.send.fin with
    | None => exact hne hf
    | Queued => exact hnq hf
    | Sent at0 =>
      have := hR.fin_past_iss C.hfour at0 hf
      ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)

theorem emit_newreno_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      (∀ e, newRenoRecoveryEnd (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
          (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = some e →
        e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        (row'.congestion.recover.val + 1 ≤ row'.send.max.val ∨
          (row'.send.una.val = row'.send.max.val ∧ row'.congestion.recover.val = row'.send.una.val ∧
            row'.congestion.recovery ≠ .Fast))) ∧
      (newRenoRecoveryEnd (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
          (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = none →
        row'.congestion.recover.val + 1 < row'.send.una.val) := by
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ .sent tx more :: [] := by rw [appendOwn_entries]; rfl
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hu : row'.send.una = row.send.una := C.hcur.una
  have hiss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
  have hcong : row'.congestion = row.congestion := C.hpost.congestion_eq
  have hm := C.hcur.max_val
  obtain ⟨hiu, hun, hnm, _, _⟩ := emit_send_wf C
  have hum : row.send.una.val ≤ row.send.max.val := C.ready.una_max
  have hmax_ge : row.send.max.val ≤ row'.send.max.val := by
    show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
    rw [hm]; exact Nat.le_max_right _ _
  have hend := emit_end_val C
  -- the SYN bit and its facts when our SYN has not gone
  have unsentFacts : row.send.max.val = row.send.iss.val →
      s'.built.plan.flags.val.testBit 1 = true := by
    intro hmi
    have hnx : row.send.next = row.send.iss := by
      apply UScalar.eq_of_val_eq
      change row.incarnation.send.next.val = row.incarnation.send.iss.val
      have : row.incarnation.send.iss.val ≤ row.incarnation.send.next.val := C.ready.iss_next
      change row.incarnation.send.next.val ≤ row.incarnation.send.max.val at hnm
      change row.incarnation.send.max.val = row.incarnation.send.iss.val at hmi
      ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    have hmx : row.send.max = row.send.iss := UScalar.eq_of_val_eq hmi
    have hui : row.send.una = row.send.iss := by
      apply UScalar.eq_of_val_eq
      change row.incarnation.send.una.val = row.incarnation.send.iss.val
      change row.incarnation.send.max.val = row.incarnation.send.iss.val at hmi
      change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at hiu
      change row.incarnation.send.una.val ≤ row.incarnation.send.max.val at hum
      ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    have ntw : row.state ≠ .TimeWait := by
      rcases emit_syn_unacked_state C hui with st | st | st | st <;> rw [st] <;> (intro e; cases e)
    exact C.ready.unsent_syn hnx hmx ntw
  apply TcpLayerTopRowRecovery.newreno_sync_sent (x := tx) (m := more) (es := []) h
    (fun _ => C.hfour) (fun _ => hu) (fun _ => hmax_ge)
    (fun _ => congrArg congestion.Congestion.recover hcong)
  · -- `pre`
    by_cases hlt : row.send.iss.val < row.send.max.val
    · exact Or.inl hlt
    · right
      have hmi : row.send.max.val = row.send.iss.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
      obtain ⟨hnil, _⟩ := C.hrm0.unsent_syn_no_syns C.hfour hmi
      refine ⟨TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil _ _ hnil, ?_⟩
      have hb := unsentFacts hmi
      rw [htxseg]
      unfold Segment.isSyn
      rw [C.hsyn, hb]
  · -- `firstSyn`
    intro hnone hsynx
    have hmi : row.send.max.val = row.send.iss.val := by
      by_contra hne
      have hlt : row.send.iss.val < row.send.max.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
      obtain ⟨hi, _⟩ := C.hrm0.snd_sync C.hfour hlt
      change (sndState inc.agreed inc.proto).iss = none at hnone
      rw [hi] at hnone
      cases hnone
    have hb1 := unsentFacts hmi
    obtain ⟨hseqI, htext0, hb0⟩ := C.hplan.1.syn_at_iss hb1
    have hrec : row'.congestion.recover = row.send.iss := by
      rw [hcong]; exact emit_recover_unsent C (UScalar.eq_of_val_eq hmi)
    have hseqv : s'.built.plan.seq.val = row.send.iss.val := congrArg (·.val) hseqI
    have htextv : s'.built.plan.text.val = 0 := by rw [htext0]; rfl
    rw [hb1, hb0] at hend
    simp only [↓reduceIte, Bool.false_eq_true] at hend
    have hrv : row'.congestion.recover.val = row.send.iss.val := congrArg (·.val) hrec
    have hmax' : row'.send.max.val = max end1.val row.send.max.val := hm
    refine ⟨?_, ?_, ?_⟩
    · rw [htxseg, C.hseq, hrv, hseqv, UInt32.ofNat_add]
      rfl
    · rw [hrv, hu]; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    · rw [hrv, hmax']; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
  · intro hf; rw [hcong] at hf; exact hf
  · rfl
  · rw [hent]
  · intro e he; cases he

/-! ## `flight_cover` -/

/-- A FIN already sent goes again at the same position: an emit keeps `Fin.Sent`. -/
theorem emit_fin_kept (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (p : U64) (hp : row.send.fin = .Sent p) : row'.send.fin = .Sent p := by
  have hfe := C.hpost.fin_eq
  rw [finMask_testBit] at hfe
  cases hb : s'.built.plan.flags.val.testBit 0
  · rw [hb] at hfe
    simp only [Bool.false_eq_true, ↓reduceIte] at hfe
    change row'.incarnation.send.fin = _
    rw [hfe]; exact hp
  · rw [hb] at hfe
    simp only [↓reduceIte] at hfe
    change row'.incarnation.send.fin = _
    rw [hfe]
    obtain ⟨hiu, hun, hnm, hlim, _⟩ := emit_send_wf C
    have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
    obtain ⟨_, hb1, huseq, hulen, htlen⟩ := C.hfinOk hb
    -- the position the FIN goes at
    have hpos : s'.built.plan.seq.val + s'.built.plan.text.val = p.val := by
      rcases hflags.fin_sent_fresh hb p hp with e | ⟨hsn, hne⟩
      · exact e
      · have hsnv : s'.built.plan.seq.val = row.send.next.val := congrArg (·.val) hsn
        have hnev : row.send.next.val ≠ row.send.iss.val := fun e => hne (UScalar.eq_of_val_eq e)
        rcases hflags.fin_sent_at_ge hb p hp with e | hnp
        · exact e
        · have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 C.hfour
          have hfa := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp
          have hge : row.send.una.val ≤ p.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
          have hat := hfa.1 hge
          unfold textStart at hat
          by_cases hacked : row.send.iss.val + 1 ≤ row.send.una.val
          · have hat' : p.val = row.send.una.val + row.send_buffer.len.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            by_cases tp : 0 < s'.built.plan.text.val
            · have := htlen tp; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            · ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
          · have hui : row.send.una = row.send.iss := by
              apply UScalar.eq_of_val_eq
              change row.incarnation.send.una.val = row.incarnation.send.iss.val
              change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at hiu
              change ¬ (row.incarnation.send.iss.val + 1 ≤ row.incarnation.send.una.val) at hacked
              ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            have hlen0 : row.send_buffer.len.val = 0 := by
              rcases emit_syn_unacked_state C hui with st | st | st | st
              · exact absurd hb (by rw [(hflags.synSent_only st).2.1]; decide)
              · rw [hflags.synRecv_fin_empty st hb]; rfl
              · rw [C.hrm0.syn_unacked_no_text C.hfour hui st]; rfl
              · rw [(emit_old_reads C).closing_no_text st hui]; rfl
            by_cases tp : 0 < s'.built.plan.text.val
            · have := htlen tp; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            · ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    apply congrArg conn.Fin.Sent
    apply UScalar.eq_of_val_eq
    have hlt64 : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
      rw [hpos]; exact p.hBounds
    change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = p.val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, hpos]

/-- `Conn::sent` does not lower `largest_flight_segment` and raises it to the segment's text. -/
theorem emit_largest (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    row.send_cold.largest_flight_segment.val ≤ row'.send_cold.largest_flight_segment.val ∧
      (0 < s'.built.plan.text.val →
        s'.built.plan.text.val ≤ row'.send_cold.largest_flight_segment.val) :=
  sent_largest _ _ _ _ s'.clock row row' s'.built C.hsent

/-- An emit that occupies sequence space is a stream send (no RST, no keep-alive). -/
theorem emit_stream (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (occ : ¬ end1 = s'.built.plan.seq) :
    streamSend inc.agreed (proj (entries inc.log)) tx.seg = true := by
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hend := emit_end_val C
  have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
  have hoccv : end1.val ≠ s'.built.plan.seq.val := fun e => occ (UScalar.eq_of_val_eq e)
  obtain ⟨hiu, hun, hnm, hlim, hspan⟩ := emit_send_wf C
  have hseq_le : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  -- a stream send: no RST, no keep-alive
  obtain ⟨_, _, hrst_bit, _⟩ :=
    TcpLayerTopTimersRowEmitInputs.emit_ports_from_pair
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built hd.len out out' seg inc.pair C.ready C.hspan
      ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩ (C.hrm0.pair_eq C.hfour) C.hwr C.hencs
  have hno_rst : seg.header.flags.rst = false := hrst_bit.trans hflags.no_rst
  unfold streamSend
  rw [htxseg, hno_rst]
  have kaf : keepAliveForm (sndState inc.agreed (proj (entries inc.log))) seg = false := by
    unfold keepAliveForm
    cases hs : seg.header.flags.syn
    · cases hf : seg.header.flags.fin
      · have hb1 : s'.built.plan.flags.val.testBit 1 = false := by rw [← C.hsyn, hs]
        have hb0 : s'.built.plan.flags.val.testBit 0 = false := by rw [← C.hfin, hf]
        rw [hb1, hb0] at hend
        simp only [Bool.false_eq_true, ↓reduceIte] at hend
        have tpos : 0 < s'.built.plan.text.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
        obtain ⟨hspan_u, _, _⟩ := C.hspan tpos
        have issLt : row.send.iss.val < row.send.max.val :=
          TcpLayerTopTimersRowEmitResidual.prepared_text_has_iss C.ready tpos
        obtain ⟨_, huna0, hnxt0, _⟩ := C.hrm0.snd_sync C.hfour issLt
        have hlast : (((sndState inc.agreed (proj (entries inc.log))).una ==
            (sndState inc.agreed (proj (entries inc.log))).nxt) &&
            (seg.header.seq == (sndState inc.agreed (proj (entries inc.log))).nxt - 1)) =
            false := by
          show (((sndState inc.agreed inc.proto).una == (sndState inc.agreed inc.proto).nxt) &&
            (seg.header.seq == (sndState inc.agreed inc.proto).nxt - 1)) = false
          rw [huna0, hnxt0, C.hseq]
          by_cases hsm : s'.built.plan.seq.val = row.send.max.val
          · rw [hsm, ofNat_ne_sub_one']; simp
          · have hne : (UInt32.ofNat row.send.una.val == UInt32.ofNat row.send.max.val) =
                false := by
              apply beq_eq_false_iff_ne.mpr
              intro e
              have e2 := congrArg UInt32.toNat e
              simp only [UInt32.toNat_ofNat'] at e2
              have hp : (2 : Nat) ^ 32 = 4294967296 := rfl
              rw [hp] at e2
              ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            rw [hne]; simp
        cases hb : ((sndState inc.agreed (proj (entries inc.log))).una ==
            (sndState inc.agreed (proj (entries inc.log))).nxt)
        · simp [hb]
        · have hh : (seg.header.seq == (sndState inc.agreed (proj (entries inc.log))).nxt - 1) =
              false := by
            rw [hb] at hlast; simpa using hlast
          simp [hh]
      · simp
    · simp
  rw [kaf]; rfl


theorem emit_flight_cover (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    FlightCover row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hu : row'.send.una = row.send.una := C.hcur.una
  have hiss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
  have hm := C.hcur.max_val
  obtain ⟨hiu, hun, hnm, hlim, hspan⟩ := emit_send_wf C
  have hseq_le : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  obtain ⟨hlg, htl⟩ := emit_largest C
  have hend := emit_end_val C
  have hseglen := emit_segLen C
  have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
  by_cases occ : end1 = s'.built.plan.seq
  · -- no sequence space: SND.MAX stays
    have hev : end1.val = s'.built.plan.seq.val := congrArg (·.val) occ
    refine TcpLayerTopRowRecovery.flightCover_of h.flight_cover (fun _ => C.hfour) hiss
      (Nat.le_of_eq (congrArg (·.val) hu.symm)) ?_ (emit_fin_kept C) hlg rfl ⟨_, hent⟩
    show row'.incarnation.send.max.val ≤ row.incarnation.send.max.val
    rw [hm]; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
  · have hoccv : end1.val ≠ s'.built.plan.seq.val := fun e => occ (UScalar.eq_of_val_eq e)
    have hseg_ge : s'.built.plan.seq.val ≤ end1.val := by rw [hend]; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    have hstream := emit_stream C occ
    refine TcpLayerTopRowRecovery.flightCover_sent (σ := s'.built.plan.seq.val) h.flight_cover
      (fun _ => C.hfour) hiss (Nat.le_of_eq (congrArg (·.val) hu.symm)) (emit_fin_kept C) hlg rfl
      hent hstream (by rw [htxseg]; exact C.hseq) hseq_le ?_
    intro k hk1 hk2 hk3 hk4
    have hmax' : row'.send.max.val = max end1.val row.send.max.val := hm
    have hkend : k < end1.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    refine ⟨by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega), ?_⟩
    have hiss' : row'.send.iss.val = row.send.iss.val := congrArg (·.val) hiss
    cases hb1 : s'.built.plan.flags.val.testBit 1
    · cases hb0 : s'.built.plan.flags.val.testBit 0
      · rw [hb1, hb0] at hend
        simp only [Bool.false_eq_true, ↓reduceIte] at hend
        have tpos : 0 < s'.built.plan.text.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
        have := htl tpos
        ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
      · -- the FIN's own position is excluded
        rw [hb1, hb0] at hend
        simp only [Bool.false_eq_true, ↓reduceIte] at hend
        have hfe := C.hpost.fin_eq
        rw [finMask_testBit, hb0] at hfe
        simp only [↓reduceIte] at hfe
        have hlt64 : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
          have : end1.val < 2 ^ 64 := end1.hBounds
          ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
        have hkf := hk4 _ hfe
        have hval : (UScalar.mk (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)) : U64).val =
            s'.built.plan.seq.val + s'.built.plan.text.val := by
          change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = _
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt64
        rw [hval] at hkf
        by_cases tpos : 0 < s'.built.plan.text.val
        · have := htl tpos
          ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
        · ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    · -- the SYN alone, at ISS
      obtain ⟨hseqI, htext0, hb0⟩ := hflags.syn_at_iss hb1
      have hseqv : s'.built.plan.seq.val = row.send.iss.val := congrArg (·.val) hseqI
      have htextv : s'.built.plan.text.val = 0 := by rw [htext0]; rfl
      rw [hb1, hb0] at hend
      simp only [Bool.false_eq_true, ↓reduceIte] at hend
      ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)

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

/-- New data octets are the octets of the send stream below SND.MAX, counted from ISS + 1. -/
theorem sentNew_le_max_sub_iss {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l0 : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {i : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l0 nm r i) (hf : HasFourTuple r.state)
    (hum : r.send.una.val ≤ r.send.max.val) :
    sentNew i.agreed (entries i.log) ≤ r.send.max.val - (r.send.iss.val + 1) := by
  have w := hrm.written_eq hf
  have b := (hrm.send_buf_bytes hf).1
  unfold TcpProtoSpec.written at w
  simp only [textStart] at w b
  have start : max r.send.max.val (max r.send.una.val (r.send.iss.val + 1)) =
      max r.send.max.val (r.send.iss.val + 1) := by omega
  rw [start] at w
  generalize (sendStream (entries i.log)).length = L at w b
  generalize (match r.send.fin with
    | .Sent at' => if at'.val < r.send.una.val then 1 else 0
    | _ => 0) = fa at b
  omega

theorem sentNew_le_max {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l0 : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {i : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l0 nm r i) (hf : HasFourTuple r.state)
    (hum : r.send.una.val ≤ r.send.max.val) :
    sentNew i.agreed (entries i.log) ≤ r.send.max.val :=
  (sentNew_le_max_sub_iss hrm hf hum).trans (Nat.sub_le ..)

private theorem length_filter_le_sum {α : Type} (L : List α) (p : α → Bool) (f : α → Nat)
    (h : ∀ q, p q = true → 1 ≤ f q) : (L.filter p).length ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    by_cases hp : p x = true
    · rw [List.filter_cons_of_pos hp, List.length_cons]
      have := h x hp
      omega
    · rw [List.filter_cons_of_neg hp]
      omega

/-- Each counted send carries a new octet, so the count is at most the new octets sent. -/
theorem iwSends_le_sentNew (a : Agreed) (tr : List (Entry Msg)) :
    TcpLayerTopRowIwCount.iwSends a tr ≤ sentNew a tr := by
  unfold TcpLayerTopRowIwCount.iwSends sentNew
  apply length_filter_le_sum
  intro q hq
  rcases q with ⟨pre, e⟩
  cases e with
  | sent t m =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  | _ => exact absurd hq (by simp)

/-- A persist send with SND.MAX = SND.UNA = ISS + 1 follows no earlier sends of new text. -/
theorem emit_iw_no_prior_text
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (idle : row.send.max = row.send.una) (initial : row.send.una.val = row.send.iss.val + 1) :
    TcpLayerTopRowIwCount.iwSends inc.agreed (entries inc.log) = 0 := by
  have octets := sentNew_le_max_sub_iss C.hrm0 C.hfour (by rw [idle])
  have sends := iwSends_le_sentNew inc.agreed (entries inc.log)
  rw [idle, initial, Nat.sub_self] at octets
  omega

private theorem u32_sub_toNat {x y : Nat} (hle : y ≤ x) (hlt : x - y < 2 ^ 32) :
    (UInt32.ofNat x - UInt32.ofNat y).toNat = x - y := by
  rw [UInt32.toNat_sub]
  simp only [UInt32.toNat_ofNat']
  omega

/-- **A segment with text at SND.MAX past cwnd is Limited Transmit**, whatever resend is owed
(`plan_text_at_max`: a resend owed plans below SND.MAX or falls back to `plan_new`): it was
planned (`PreparedRowReady.plan_source`) on this row before the restart after idle, whose cwnd is
no larger, and of the planner's sources (`PlanKind`) only Limited Transmit sends new text at
SND.MAX with the flight at or above cwnd and data outstanding: the SYN carries no text, sendable
text ends within cwnd of SND.UNA, a FIN alone has none, and a persist probe needs SND.MAX = SND.UNA.
Limited Transmit spends credit and is planned only with a cold bit set (`plan_new_cold`). -/
theorem emit_limited_credit (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (htext : 0 < s'.built.plan.text.val) (hseqMax : s'.built.plan.seq = row.incarnation.send.max)
    (hcw : row.incarnation.congestion.cwnd.val ≤
      row.incarnation.send.max.val - row.incarnation.send.una.val)
    (hfl : row.incarnation.send.una.val < row.incarnation.send.max.val) :
    row.incarnation.send_cold.limited_credit ≠ 0#u8 ∧
      (row.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) ≠ 0#u8 := by
  obtain ⟨src, srcEq, srcLe, srcPlan⟩ := C.ready.plan_source (Or.inl htext)
  have esend : src.incarnation.send = row.incarnation.send :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send) srcEq; exact e
  have eresend : src.incarnation.resend = row.incarnation.resend :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.resend) srcEq; exact e
  have ecold : src.incarnation.send_cold = row.incarnation.send_cold :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send_cold) srcEq; exact e
  have emask : src.incarnation.cold_mask = row.incarnation.cold_mask :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.cold_mask) srcEq; exact e
  have esack : src.sacked = row.sacked :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.sacked) srcEq; exact e
  have estate : src.incarnation.state = row.incarnation.state :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.state) srcEq; exact e
  have issUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := C.ready.iss_una
  have issNext : row.incarnation.send.iss.val ≤ row.incarnation.send.next.val := C.ready.iss_next
  have nextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := C.ready.next_max
  have unaMax : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
  have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 C.hfour
  obtain ⟨_, _, unaNext, _, _, _, _⟩ := hwf
  have lost := TcpLayerTopInv.hlost_of_rowsInv C.hRowsP.1 C.hslot
  obtain ⟨atNext, kind⟩ := TcpLayerTopTimersBurstSent.plan_text_at_max _ _ _ _ src s'.built.plan
    (fun _ => by rw [esend]; exact issUna) (fun _ => by rw [esend]; exact issNext)
    (fun _ _ => by rw [esend]; exact unaNext) (fun _ => by rw [esend]; exact nextMax)
    (fun _ => by rw [esend]; exact unaMax)
    (fun _ _ hl => by
      rw [eresend] at hl
      rw [esack, esend]
      exact lost hl) srcPlan htext (by rw [esend]; exact hseqMax)
  have nextIsMax : row.incarnation.send.next.val = row.incarnation.send.max.val := by
    have e := congrArg UScalar.val (atNext.symm.trans hseqMax)
    rw [esend] at e
    exact e
  rcases kind with syn | ⟨_, bound⟩ | ⟨ht0, _, _⟩ | ⟨_, atUna⟩ | ⟨limited, cold⟩
  · exfalso
    rw [TcpLayerTopTimersRowEmitActive.synMask_testBit] at syn
    obtain ⟨_, _, noSyn⟩ := C.hspan htext
    rw [noSyn] at syn
    cases syn
  · exfalso
    rw [esend] at bound
    have hm := Nat.min_le_right row.incarnation.send.window.val src.incarnation.congestion.cwnd.val
    omega
  · exfalso
    rw [ht0] at htext
    exact Nat.lt_irrefl 0 htext
  · exfalso
    rw [esend] at atUna
    have e := congrArg UScalar.val atUna
    omega
  · refine ⟨?_, ?_⟩
    · rw [← ecold]; exact limited.2.1
    · rw [← emask]; exact cold

/-- **`RowRecovery.limited_sync` across the emit**, from the one fact it reads that no invariant
carries yet: with nothing outstanding and a duplicate ACK counted, cwnd is not zero (`idle`). A
segment with text at SND.MAX past cwnd with data outstanding is Limited Transmit
(`emit_limited_credit`). -/
theorem emit_limited_sync_of (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc)
    (idle : row.incarnation.send.una = row.incarnation.send.max →
      1 ≤ dupAcks inc.agreed (entries inc.log) → 0 < row.incarnation.congestion.cwnd.val)
 :
    HasFourTuple row'.state →
    established (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (Inc.appendOwn inc [.entry (.sent tx more)]).proto = true →
    (lossEpisode (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log)).1 = none →
    dupAcks (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) < 3 →
    limitedSent (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) ≤
        row'.send_cold.limited_sent.val := by
  intro _ hest hep hdup
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have hag : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  change established inc.agreed (proj (entries (Inc.appendOwn inc
    [.entry (.sent tx more)]).log)) = true at hest
  rw [hent, TcpLayerTopRowRecovery.proj_snoc_sent,
    TcpLayerTopTimersSendRfc.established_snoc_sent] at hest
  rw [hag, hent, TcpLayerTopRowsInvPlusClose.lossEpisode_fst_snoc_sent] at hep
  rw [hag, hent, TcpLayerTopRowsInvPlusClose.dupAcks_snoc_sent] at hdup
  have old := h.limited_sync C.hfour hest hep hdup
  change limitedSent inc.agreed (entries inc.log) ≤ row.incarnation.send_cold.limited_sent.val at old
  obtain ⟨mono, spend⟩ := sent_limited _ _ _ _ s'.clock row row' s'.built C.hsent
  rw [hag, hent, limitedSent_snoc_sent]
  split_ifs with hcond
  · by_cases hz : newOctets inc.agreed (proj (entries inc.log)) tx.seg = 0
    · rw [hz]
      change limitedSent inc.agreed (entries inc.log) + 0 ≤
        row'.incarnation.send_cold.limited_sent.val
      omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hallow, hcw⟩, hseqn⟩ := hcond
      have hdup1 : 1 ≤ dupAcks inc.agreed (entries inc.log) := by
        unfold limitedTransmitAllowed at hallow
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hallow
        exact hallow.1.1.1
      have htx := C.htx
      have hdl : tx.seg.data.length = s'.built.plan.text.val := by rw [htx]; exact C.hdlen
      have hnew := newOctets_le_length inc.agreed (proj (entries inc.log)) tx.seg
      have htext : 0 < s'.built.plan.text.val := by omega
      have issUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := C.ready.iss_una
      have unaMax : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
      have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 C.hfour
      have hflight : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826 :=
        (span_of_room hwf.2.2.2.2.2.1)
      obtain ⟨_, _, una_next, next_max, _, _, _⟩ := hwf
      have hissMax : row.incarnation.send.iss.val < row.incarnation.send.max.val := by
        by_contra hge
        have hmi : row.send.max.val = row.send.iss.val := by
          change row.incarnation.send.max.val = row.incarnation.send.iss.val
          omega
        obtain ⟨hnil, _⟩ := C.hrm0.unsent_syn_no_syns C.hfour hmi
        have hsa := sndState_synAcked_of_ourSyns_nil inc.agreed (proj (entries inc.log)) hnil
        unfold established at hest
        rw [hsa] at hest
        simp at hest
      obtain ⟨hsi, hsu, hsn, _⟩ := C.hrm0.snd_sync C.hfour hissMax
      have seqLe : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
        C.ready.plan_facts.seq_le_max
      have seqGe : row.incarnation.send.una.val ≤ s'.built.plan.seq.val :=
        C.hplan.2.2.1 (runsLaw laws) issUna una_next next_max (Or.inl htext)
      have hseqMax : s'.built.plan.seq = row.incarnation.send.max := by
        apply UScalar.eq_of_val_eq
        have e : UInt32.ofNat s'.built.plan.seq.val =
            UInt32.ofNat row.incarnation.send.max.val := by
          rw [← C.hseq]
          have e1 : (sndState inc.agreed (proj (entries inc.log))).nxt =
              UInt32.ofNat row.incarnation.send.max.val := hsn
          rw [← e1, ← hseqn, htx]
        have e2 := congrArg UInt32.toNat e
        simp only [UInt32.toNat_ofNat'] at e2
        omega
      have hfs : flightSize inc.agreed (proj (entries inc.log)) =
          row.incarnation.send.max.val - row.incarnation.send.una.val := by
        unfold flightSize
        have hsi' : (sndState inc.agreed (proj (entries inc.log))).iss =
            some (UInt32.ofNat row.incarnation.send.iss.val) := hsi
        have hsu' : (sndState inc.agreed (proj (entries inc.log))).una =
            UInt32.ofNat row.incarnation.send.una.val := hsu
        have hsn' : (sndState inc.agreed (proj (entries inc.log))).nxt =
            UInt32.ofNat row.incarnation.send.max.val := hsn
        simp only [hsi', Option.isSome_some, ↓reduceIte, hsu', hsn']
        exact u32_sub_toNat unaMax (by omega)
      obtain ⟨⟨c, hc, hcwnd, _, _⟩, _⟩ := C.hrm0.cong_sync C.hfour hest
      have hcw' : row.incarnation.congestion.cwnd.val ≤
          row.incarnation.send.max.val - row.incarnation.send.una.val := by
        rw [hc] at hcw
        simp only [Option.any_some, decide_eq_true_eq] at hcw
        rw [hfs] at hcw
        change c.cwnd = row.incarnation.congestion.cwnd.val at hcwnd
        omega
      have hfl : row.incarnation.send.una.val < row.incarnation.send.max.val := by
        by_contra hno
        have he : row.incarnation.send.una = row.incarnation.send.max :=
          UScalar.eq_of_val_eq (by omega)
        have := idle he hdup1
        omega
      obtain ⟨hcr, hm⟩ : row.incarnation.send_cold.limited_credit ≠ 0#u8 ∧
          (row.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) ≠
            0#u8 := by
        exact emit_limited_credit C htext hseqMax hcw' hfl
      have sp := spend hcr htext hseqMax hcw' hm
      -- the Limited Transmit octets are new octets, at most SND.MAX
      have hsn_le : sentNew inc.agreed (entries inc.log) ≤ row.incarnation.send.max.val :=
        sentNew_le_max C.hrm0 C.hfour unaMax
      have hle := limitedSent_le_sentNew inc.agreed (entries inc.log)
      have hend := C.hcur.end_val
      have hendB : end1.val ≤ U64.max := by scalar_tac
      have hendGe : s'.built.plan.seq.val + s'.built.plan.text.val ≤ end1.val := by
        rw [hend]; split <;> split <;> omega
      have hsq : s'.built.plan.seq.val = row.incarnation.send.max.val := by rw [hseqMax]
      change limitedSent inc.agreed (entries inc.log) +
          newOctets inc.agreed (proj (entries inc.log)) tx.seg ≤
        row'.incarnation.send_cold.limited_sent.val
      omega
  · exact Nat.le_trans old mono

/-- **`RowRecovery.dup_idle` across the emit.** A send is no receipt and no timeout, so the
count is kept; SND.UNA is kept and SND.MAX does not shrink, so nothing outstanding after the
send means nothing outstanding before it. -/
theorem emit_dup_idle (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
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

/-- **`RowRecovery.limited_sync` across the emit.** `emit_limited_sync_of` with its `idle` input
from the old row's `dup_idle`: with nothing outstanding no duplicate ACK is counted. -/
theorem emit_limited_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state →
    established (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (Inc.appendOwn inc [.entry (.sent tx more)]).proto = true →
    (lossEpisode (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log)).1 = none →
    dupAcks (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) < 3 →
    limitedSent (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
      (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) ≤
        row'.send_cold.limited_sent.val :=
  emit_limited_sync_of C h (fun hi hd => by
    have z := h.dup_idle C.hfour hi
    omega)

end Emit

#print axioms emit_newreno_sync
#print axioms emit_flight_cover
#print axioms emit_limited_sync_of
#print axioms emit_dup_idle
#print axioms emit_limited_sync

end TcpLayerTopRowEmitRecords
