import RttProofs
import TcpLayer.Effect.Congestion.CubicDuplicateAck
import TcpLayer.Effect.Congestion.Covers
import TcpLayer.Effect.Congestion.CubicW
import TcpLayer.Effect.Congestion.CubicIdleRestart
import TcpLayer.Effect.Congestion.CubicKMs
import TcpLayer.Effect.Congestion.CubicNewAck
import TcpLayer.Effect.Congestion.CubicOnEce
import TcpLayer.Effect.Congestion.CubicOnLoss
import TcpLayer.Effect.Congestion.CubicSsthresh
import TcpLayer.Effect.Congestion.CubicTarget
import TcpLayer.Effect.Congestion.CubicTimeout
import TcpLayer.Effect.Congestion.CubicUpdateEst
import TcpLayer.Effect.Congestion.CubicWMaxUpdate
import TcpLayer.Effect.Congestion.DuplicateAck
import TcpLayer.Effect.Congestion.LossThreshold
import TcpLayer.Effect.Congestion.NewAck
import TcpLayer.Effect.Congestion.New
import TcpLayer.Effect.Congestion.OpenAck
import TcpLayer.Effect.Congestion.Opened
import TcpLayer.Effect.Congestion.RecoveryAck
import TcpLayer.Effect.Congestion.SackWindow
import TcpLayer.Effect.Congestion.Timeout
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Output.Outgoing
import TcpLayer.Effect.Arrive.ArriveOpenWith
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Arrive.PawsRejects
import TcpLayer.Effect.Arrive.RetryPassiveSyn
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.User.SynAckUnsent
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.NewReno.CubicTimeoutNewrenoRfc
import TcpLayer.Lemmas.Arrive.PawsRejectsFieldsTotal
import TcpLayer.Effect.Conn.SendingDataEnd
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpWireSpec
import TcpProtoSpec
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.SendColdEmpty
import RfcAcceptance
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Acceptance.SliceFixtures
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpSegmentCheck
import LayerTcpAcceptance.Segments
import TcpSegmentRfc.Constants

/-! # Examples: congestion control, SACK and ECN

The examples of the checks in `LayerTcpAcceptanceCongestion`: CUBIC
(RFC 9438), NewReno, SACK and ECN, the SACK scoreboard and loss recovery. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck

namespace TcpLayerAcceptance

/-! ## RFC 9438 fixed-point CUBIC congestion control (`TcpLayerCubic`) -/


theorem sat_add_u64_eq (a b c : U64) (h : min 18446744073709551615 (a.val + b.val) = c.val) :
    core.num.U64.saturating_add a b = c := by
  apply UScalar.eq_of_val_eq
  rw [core.num.U64.saturating_add_val_eq, UScalar.max_def]
  simpa [UScalarTy.numBits] using h


theorem sat_sub_u64_eq (a b c : U64) (h : a.val - b.val = c.val) :
    core.num.U64.saturating_sub a b = c := by
  apply UScalar.eq_of_val_eq
  rw [RttProofs.saturating_sub_u64_val]; exact h


/-- `seq.sub0` on numbers. -/
theorem sub0_lit {a b prev : U64} (h : a.val - b.val = prev.val) : seq.sub0 a b = ok prev := by
  simp only [TcpEffect.sub0_eq]
  rw [sat_sub_u64_eq a b prev h]


def testCubicCong : congestion.Congestion where
  cwnd := 146000#u64
  ssthresh := 102200#u64
  mss := 1460#u64
  duplicate_acks := 0#u64
  recovery := .None
  round_end := 0#u64
  recover := 0#u64
  repair := .Partial
  hystart := congestion.HyStart.INITIAL


def testCubic : congestion.Cubic where
  w_max := 146000#u64
  cwnd_prior := 146000#u64
  cwnd_epoch := 102200#u64
  w_est := 102200#u64
  k_ms := 4217#u64
  t_epoch := 1000#u64
  limited_since := seq.FAR
  epoch_active := true
  fast_convergence := true
  cwnd_cnt := 0#u64
  est_rem := 0#u64


theorem cubic_k_ms_zero_wit :
    congestion.cubic_k_ms 1000#u64 1000#u64 1460#u64 = ok 0#u64 :=
  (TcpEffect.Congestion.cubic_k_ms_effect _ _ _ _).mpr (.zero (.inl (by decide)))


theorem cubic_w_at_zero_wit :
    congestion.cubic_w 14600#u64 0#u64 1460#u64 0#u64 = ok 14600#u64 :=
  (TcpEffect.Congestion.cubic_w_effect _ _ _ _ _).mpr
    (.atOrAfterK (d := 0#u64) (by decide) (min64_lit (by rw [TcpEffect.Congestion.timeDiff_val]; decide))
      (by decide) (by decide)
      (by
        rw [sat_add_u64_eq 14600#u64 _ 14600#u64 (by rw [TcpEffect.Congestion.cubicOffsetBytes_val]; decide)]
        exact min64_lit (by decide)))


theorem cubic_target_zero_wit :
    congestion.cubic_target 14600#u64 14600#u64 0#u64 1460#u64 0#u64 0#u64 = ok 14600#u64 :=
  (TcpEffect.Congestion.cubic_target_effect _ _ _ _ _ _ _).mpr
    (.within (upper := 21900#u64)
      (by rw [sat_add_u64_eq 0#u64 0#u64 0#u64 (by decide)]; exact cubic_w_at_zero_wit)
      (min64_lit (by rw [TcpEffect.Congestion.targetCeilingRaw_val, U64.max_eq]; decide)) (by decide) (by decide))


theorem cubic_w_max_update_wit :
    congestion.cubic_w_max_update 146000#u64 146000#u64 false = ok 146000#u64 := by
  rw [TcpEffect.Congestion.cubic_w_max_update_eq]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [TcpEffect.Congestion.wMaxUpdated_val]; decide))


/-- `W_max` with fast convergence when `cwnd` is at `W_max`: unchanged. -/
theorem cubic_w_max_update_fast_wit :
    congestion.cubic_w_max_update 146000#u64 146000#u64 true = ok 146000#u64 := by
  rw [TcpEffect.Congestion.cubic_w_max_update_eq]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [TcpEffect.Congestion.wMaxUpdated_val]; decide))


theorem cubic_ssthresh_wit :
    congestion.cubic_ssthresh 146000#u64 1460#u64 = ok 102200#u64 :=
  (TcpEffect.Congestion.cubic_ssthresh_effect _ _ _).mpr
    ⟨2920#u64, by decide, max64_lit (by rw [TcpEffect.Congestion.scaledBeta_val]; decide)⟩


theorem loss_threshold_146000 :
    congestion.loss_threshold 146000#u64 1460#u64 = ok 73000#u64 :=
  (TcpEffect.Congestion.loss_threshold_effect _ _ _).mpr
    ⟨2920#u64, by decide, max64_lit (by rw [TcpEffect.Congestion.halfFlight_val]; decide)⟩


def cubicLossAfter : congestion.Cubic :=
  { testCubic with
    w_max := 146000#u64, cwnd_prior := 146000#u64, epoch_active := false,
    cwnd_cnt := 0#u64, est_rem := 0#u64 }


def cubicTimeoutAfter : congestion.Cubic :=
  { testCubic with
    w_max := 0#u64, k_ms := 0#u64, epoch_active := false,
    cwnd_cnt := 0#u64, est_rem := 0#u64 }


theorem cubic_on_loss_wit :
    congestion.cubic_on_loss testCubicCong testCubic 146000#u64 =
      ok ({ testCubicCong with cwnd := 102200#u64, ssthresh := 102200#u64 }, cubicLossAfter) :=
  (TcpEffect.Congestion.cubic_on_loss_effect _ _ _ _).mpr
    ⟨146000#u64, 102200#u64, cubic_w_max_update_fast_wit, cubic_ssthresh_wit, rfl⟩


theorem cubic_on_ece_wit :
    congestion.cubic_on_ece testCubicCong testCubic 146000#u64 =
      ok ({ testCubicCong with cwnd := 102200#u64, ssthresh := 102200#u64 }, cubicLossAfter) :=
  (TcpEffect.Congestion.cubic_on_ece_effect _ _ _ _).mpr
    (.run (twoMss := 2920#u64) cubic_w_max_update_fast_wit (by decide)
      (max64_lit (by rw [TcpEffect.Congestion.scaledBeta_val]; decide))
      (max64_lit (by rw [TcpEffect.Congestion.scaledBeta_val]; decide)))


theorem cubic_timeout_wit :
    congestion.cubic_timeout { testCubicCong with recovery := .Timeout } testCubic 146000#u64 1#u64 true =
      ok ({ testCubicCong with cwnd := 1460#u64, duplicate_acks := 0#u64, recovery := .Timeout },
          cubicTimeoutAfter) :=
  (TcpEffect.Congestion.cubic_timeout_effect _ _ _ _ _ _).mpr (.alreadyResent rfl (sub0_lit (by decide)))


theorem cubic_idle_restart_wit :
    congestion.cubic_idle_restart testCubicCong testCubic 500#u64 1000#u64 =
      ok (testCubicCong, testCubic) :=
  (TcpEffect.Congestion.cubic_idle_restart_effect _ _ _ _ _).mpr (.kept (by decide))


theorem cubic_update_est_wit :
    congestion.cubic_update_est testCubic 0#u64 1460#u64 1460#u64 = ok testCubic :=
  (TcpEffect.Congestion.cubic_update_est_effect _ _ _ _ _).mpr (.zeroCwnd rfl)


theorem cubic_new_ack_wit :
    congestion.cubic_new_ack testCubicCong testCubic 0#u64 0#u64 50#u64 2000#u64 false =
      ok ({ testCubicCong with duplicate_acks := 0#u64, recovery := .None }, testCubic) :=
  (TcpEffect.Congestion.cubic_new_ack_effect testCubicCong testCubic 0#u64 0#u64 50#u64 2000#u64 false
    _).mpr (.nothing (by decide) rfl)


theorem cubic_duplicate_ack_wit :
    congestion.cubic_duplicate_ack testCubicCong testCubic 146000#u64 0#u64 0#u64 =
      ok ({ testCubicCong with duplicate_acks := 1#u64 }, testCubic, .No) := by
  have one : TcpEffect.Congestion.cubicNextDupCount testCubicCong = 1#u64 :=
    sat_add_u64_eq 0#u64 1#u64 1#u64 (by decide)
  have run := TcpEffect.Congestion.CubicDuplicateAckRun.countOnly (cb := testCubic) (flight := 146000#u64)
    (una := 0#u64) (next := 0#u64) (c := testCubicCong) nofun (by rw [one]; decide)
  rw [one] at run
  exact (TcpEffect.Congestion.cubic_duplicate_ack_effect _ _ _ _ _ _).mpr run


/-! ## NewReno and equation (2) (`TcpLayerNewReno`) -/


/-- Fast recovery entered with `recover` at 100. -/
def nrFast : congestion.Congestion := { testCong with recovery := .Fast, recover := 100#u64 }


/-- The third duplicate ACK is next, with `recover` at 100. -/
def nrDup : congestion.Congestion := { testCong with duplicate_acks := 2#u64, recover := 100#u64 }


theorem opened_wit : ∃ c, congestion.Congestion.opened 1460#u64 7#u64 .Partial = ok c :=
  ⟨_, (TcpEffect.Congestion.opened_effect _ _ _ _).mpr ⟨_, TcpEffect.Congestion.new_of_iw iw_1460, rfl⟩⟩


theorem recovery_ack_full_wit :
    congestion.recovery_ack nrFast 0#u64 200#u64 =
      ok { nrFast with cwnd := 65535#u64, duplicate_acks := 0#u64, recovery := .None } :=
  (TcpEffect.Congestion.recovery_ack_effect _ _ _ _).mpr (.full (by decide))


theorem new_ack_wit : congestion.new_ack testCong 0#u64 0#u64 0#u64 0#u64 = ok testCong :=
  (TcpEffect.Congestion.new_ack_effect _ _ _ _ _ _).mpr
    (.openAck nofun (by simp [testCong, TcpEffect.Congestion.open_ack_eq, TcpEffect.Congestion.openAcked]))


def nrRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with incarnation := { row.incarnation with congestion := nrFast } }


theorem conn_recovery_ack_wit :
    ∃ d, arrive.Conn.recovery_ack asRef asMut asRefRuns asMutRuns nrRow 0#u64 200#u64 = ok d := by
  unfold arrive.Conn.recovery_ack
  have hep : arrive.Conn.ep_round_ack asRef asMut asRefRuns asMutRuns nrRow 200#u64 = ok nrRow := by
    unfold arrive.Conn.ep_round_ack arrive.Conn.ep_round_check
    simp only [nrRow, row, defSendCold, conn.SendCold.EMPTY_eq, nrFast, testCong, bind_ok, uncurry_apply_pair]
    split <;> rfl
  rw [hep, bind_ok]
  have hcong : nrRow.incarnation.congestion = nrFast := rfl
  rw [hcong, recovery_ack_full_wit, bind_ok]
  unfold arrive.Conn.recovery_acked arrive.Conn.finish_fast_recovery
  simp only [nrFast, nrRow, row, defSendCold, conn.SendCold.EMPTY_eq, TcpEffect.max64_eq, TcpEffect.greater, lift, bind_ok, uncurry_apply_pair,
    Bool.false_eq_true, ↓reduceIte,
    show (200#u64 : U64) > 100#u64 from by decide,
    show (200#u64 : U64) < 4294967296#u64 from by decide,
    show (0#u64 : U64) < 1#u64 from by decide]
  rw [sat_add_u64_eq 200#u64 1#u64 201#u64 (by decide)]
  simp only [show (201#u64 : U64) < 4294967296#u64 from by decide, ↓reduceIte]
  obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_eq asRef asMut asRefRuns asMutRuns _
  exact ⟨_, hm⟩


theorem new_ack_full_wit :
    congestion.new_ack nrFast 0#u64 0#u64 200#u64 0#u64 =
      ok { nrFast with cwnd := 65535#u64, duplicate_acks := 0#u64, recovery := .None } := by
  rw [TcpLayerNewReno.new_ack_fast nrFast 0#u64 0#u64 200#u64 0#u64 rfl]
  exact recovery_ack_full_wit


theorem sack_window_wit : congestion.sack_window testCong 1000#u64 0#u64 = ok testCong :=
  (TcpEffect.Congestion.sack_window_effect _ _ _ _).mpr
    ⟨1000#u64, testCong.cwnd, sub0_lit (by decide),
      by
        rw [sat_add_u64_eq testCong.ssthresh 1000#u64 66535#u64 (by decide)]
        exact min64_lit (by decide),
      rfl⟩


theorem duplicate_ack_held_wit :
    congestion.duplicate_ack nrDup 10000#u64 50#u64 60#u64 =
      ok ({ nrDup with duplicate_acks := 3#u64 }, .No) :=
  (TcpEffect.Congestion.duplicate_ack_effect _ _ _ _ _).mpr
    (.thirdUncovered nofun (sat_add_u64_eq 2#u64 1#u64 3#u64 (by decide))
      ((TcpEffect.Congestion.covers_effect _ _ _).mpr (.no (sub0_lit (prev := 49#u64) (by decide)) (by decide))))


theorem timeout_newreno_wit :
    congestion.timeout { testCong with recovery := .Timeout } 0#u64 1#u64 true =
      ok { testCong with cwnd := 1460#u64, recovery := .Timeout } :=
  (TcpEffect.Congestion.timeout_effect _ _ _ _ _).mpr (.alreadyResent rfl (sub0_lit (by decide)))


def nrCubicDup : congestion.Congestion :=
  { testCubicCong with duplicate_acks := 2#u64, recover := 100#u64 }


theorem cubic_duplicate_ack_held_wit :
    congestion.cubic_duplicate_ack nrCubicDup testCubic 146000#u64 50#u64 60#u64 =
      ok ({ nrCubicDup with duplicate_acks := 3#u64 }, testCubic, .No) :=
  (TcpEffect.Congestion.cubic_duplicate_ack_effect _ _ _ _ _ _).mpr
    (.thirdUncovered nofun (sat_add_u64_eq 2#u64 1#u64 3#u64 (by decide))
      ((TcpEffect.Congestion.covers_effect _ _ _).mpr (.no (sub0_lit (prev := 49#u64) (by decide)) (by decide))))


def nrCubicFast : congestion.Congestion :=
  { testCubicCong with recovery := .Fast, recover := 100#u64 }


theorem cubic_new_ack_full_wit :
    congestion.cubic_new_ack nrCubicFast testCubic 0#u64 200#u64 50#u64 2000#u64 false =
      ok ({ nrCubicFast with cwnd := 102200#u64, duplicate_acks := 0#u64, recovery := .None },
          { testCubic with epoch_active := false }) :=
  (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mpr
    (.fast rfl ((TcpEffect.Congestion.recovery_ack_effect _ _ _ _).mpr (.full (by decide))))


/-! ## SACK (RFC 2018 / RFC 6675) and ECN (RFC 3168 / RFC 9438) (`TcpLayerSackEcn`) -/


def eceGuardedRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        send := { row.incarnation.send with una := 100#u64, «max» := 300#u64 },
        congestion := testCubicCong,
        ecn := { row.incarnation.ecn with reduced_until := 200#u64 } } }


theorem handle_ece_guarded_wit :
    arrive.Conn.handle_ece asRef asMut asRefRuns asMutRuns eceGuardedRow = ok eceGuardedRow := by
  unfold arrive.Conn.handle_ece
  simp only [TcpLayerTier1.eceDataEnd_read, bind_ok]
  simp [eceGuardedRow, row,
    show (100#u64 < 200#u64) from by decide]


theorem options_row_ack_wit :
    output.Conn.options asRef asMut asRefRuns asMutRuns row 16#u8 false = ok emptySummary := by
  have h := options_ok asRef asMut asRefRuns asMutRuns row 16#u8 false
    (by simp [row]) (by simp [row]) (by rewrite [arrive.SYN_eq]; decide)
  have hsum : fictionet_proto_tcp.segment.Summary.absent = ok emptySummary := by
    unfold emptySummary zeroSack; rewrite [fictionet_proto_tcp.segment.Summary.absent_eq]
    rfl
  exact h.trans hsum


theorem refresh_cold_mask_ok {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) :
    ∃ m, conn.Conn.refresh_cold_mask iR iM eR eM c = ok { c with incarnation := { c.incarnation with cold_mask := m } } :=
  TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM c


theorem outgoing_row_reports_wit (rep : conn.Reports) :
    ∃ out, output.Conn.outgoing asRef asMut asRefRuns asMutRuns { row with reports := rep } ackPlan 0#u16 = ok out := by
  let c : conn.Conn (Slice U8) (Slice assemble.Run) := { row with reports := rep }
  have hack_flag : (ackPlan.flags &&& arrive.ACK != 0#u8) = true := by
    simp only [ackPlan, arrive.ACK_eq]; decide
  have hwire_ack : seq.wire c.incarnation.recv.next = ok 1#u32 := by
    rewrite [TcpEffect.wire_eq]; simp only [c, row]
    exact congrArg ok (by decide)
  have hack_run : TcpEffect.OutgoingAck c ackPlan 1#u32 := .ack hack_flag hwire_ack
  have hurg_run : TcpEffect.OutgoingUrgent c ackPlan
      (TcpEffect.outgoingBaseFlags c ackPlan) (TcpEffect.outgoingBaseFlags c ackPlan) 0#u16 :=
    .off (by simp [TcpEffect.outgoingUrgentCond, c, row, defSendCold, conn.SendCold.EMPTY_eq])
  have hseq_ok : seq.wire ackPlan.seq = ok 1#u32 := by
    rewrite [TcpEffect.wire_eq]; simp only [ackPlan]
    exact congrArg ok (by decide)
  have hopts : output.Conn.options asRef asMut asRefRuns asMutRuns c ackPlan.flags
      (ackPlan.text > 0#u64) = ok emptySummary := by
    have h := options_ok asRef asMut asRefRuns asMutRuns c ackPlan.flags (ackPlan.text > 0#u64)
      (by simp [c, row]) (by simp [c, row]) (by simp only [ackPlan, arrive.SYN_eq]; decide)
    have hsum : fictionet_proto_tcp.segment.Summary.absent = ok emptySummary := by
      unfold emptySummary zeroSack; rewrite [fictionet_proto_tcp.segment.Summary.absent_eq]
      rfl
    exact h.trans hsum
  exact ⟨_, (TcpEffect.outgoing_effect asRef asMut asRefRuns asMutRuns c ackPlan 0#u16 _).mpr
    (.mk hack_run hurg_run hseq_ok hopts)⟩


theorem outgoing_row_ack_wit :
    ∃ out, output.Conn.outgoing asRef asMut asRefRuns asMutRuns row ackPlan 0#u16 = ok out :=
  outgoing_row_reports_wit defReports


def ecnAgreedRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        recv := { row.incarnation.recv with «next» := 4294967296#u64, edge := 4294967396#u64 },
        agreed := { row.incarnation.agreed with ecn := .On } } }


def noAckSegR : arrive.Seg := { ackSegR with flags := 0#u8 }


theorem witness_arrive_open_with :
    ∃ (reply : arrive.Reply) (c' : conn.Conn (Slice U8) (Slice assemble.Run)),
      (TcpProtoSpec.Flags.ofNat noAckSegR.flags.val).rst = false ∧
      (TcpProtoSpec.Flags.ofNat noAckSegR.flags.val).syn = false ∧
      arrive.Conn.paws_rejects asRef asMut asRefRuns asMutRuns ecnAgreedRow noAckSegR = ok false ∧
      (∃ len win, arrive.segment_length noAckSegR = ok len ∧
        conn.Conn.receive_window asRef asMut asRefRuns asMutRuns ecnAgreedRow = ok win ∧
        arrive.acceptable ecnAgreedRow.incarnation.recv.next win noAckSegR.seq len = ok true) ∧
      ((TcpProtoSpec.Flags.ofNat noAckSegR.flags.val).ack = true →
        ∃ c2, arrive.Conn.arrive_ack_with asRef asMut asRefRuns asMutRuns ecnAgreedRow noAckSegR
          dummyDecoded.options.sack dummyDecoded.options.sack_len = ok (.Go, c2) ∧
          c2.incarnation.agreed.ecn = .On) ∧
      arrive.Conn.arrive_open_with asRef asMut asRefRuns asMutRuns ecnAgreedRow dummyDecoded noAckSegR (sl [])
        true true = ok (reply, c') ∧
      c'.incarnation.agreed.ecn = .On := by
  have htwf : arrive.Conn.time_wait_syn_freshness asRef asMut asRefRuns asMutRuns ecnAgreedRow noAckSegR true =
      ok none := by
    rw [TcpLayerTier1.time_wait_syn_freshness_rfc]
    simp [TcpLayerTier1.timeWaitSynScope, ecnAgreedRow, row]
  have hpaws : arrive.Conn.paws_rejects asRef asMut asRefRuns asMutRuns ecnAgreedRow noAckSegR = ok false := by
    rw [TcpEffect.paws_rejects_eq]
    exact TcpLayerPaws.paws_rejects_fields_off asRef asMut asRefRuns asMutRuns _ _ _ rfl
  obtain ⟨L, hL, hLv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerArrive.segment_length_spec noAckSegR (by simp [noAckSegR, ackSegR]))
  have hL0 : L = 0#u64 := UScalar.eq_of_val_eq (by rw [hLv]; decide)
  rw [hL0] at hL
  obtain ⟨W, hW, hWv⟩ := TcpLayerArrive.receive_window_eq asRef asMut asRefRuns asMutRuns ecnAgreedRow
  have hW100 : W = 100#u64 := UScalar.eq_of_val_eq (by rw [hWv]; decide)
  rw [hW100] at hW
  have hacc : arrive.acceptable ecnAgreedRow.incarnation.recv.next 100#u64 noAckSegR.seq 0#u64 = ok true := by
    have h1 := TcpLayerAcceptable.acceptable_rfc ecnAgreedRow.incarnation.recv.next 100#u64 noAckSegR.seq 0#u64 ackSeg
      (by decide) (by decide) (by decide) (by decide) (by rfl) (by decide)
    have ht : TcpProtoSpec.acceptableWith true true (UInt32.ofNat ecnAgreedRow.incarnation.recv.next.val) 100 ackSeg = true := by
      decide +kernel
    simpa [ht] using h1
  have hrst : (TcpProtoSpec.Flags.ofNat noAckSegR.flags.val).rst = false := by decide
  have hsyn : (TcpProtoSpec.Flags.ofNat noAckSegR.flags.val).syn = false := by decide
  have hack : (TcpProtoSpec.Flags.ofNat noAckSegR.flags.val).ack = false := by decide
  have hhow : ∃ c'',
      arrive.Conn.arrive_open_with asRef asMut asRefRuns asMutRuns ecnAgreedRow dummyDecoded noAckSegR (sl [])
        true true = ok (.None, c'') ∧ c''.incarnation.agreed.ecn = .On := by
    have hca : arrive.Conn.crossing_awaited asRef asMut asRefRuns asMutRuns ecnAgreedRow = ok false := by
      unfold arrive.Conn.crossing_awaited; simp [ecnAgreedRow, row, defSendCold, conn.SendCold.EMPTY_eq]
    rw [TcpEffect.arrive_open_with_open_eq asRef asMut asRefRuns asMutRuns ecnAgreedRow dummyDecoded
      noAckSegR (sl []) true true htwf (by decide) hca]
    have hpick : TcpEffect.withOptions ecnAgreedRow dummyDecoded noAckSegR true = true := rfl
    simp only [hpick, Bool.false_eq_true, ↓reduceIte]
    have hgw : ∃ c'', arrive.Conn.arrive_open_general_with asRef asMut asRefRuns asMutRuns ecnAgreedRow
        noAckSegR (sl []) dummyDecoded.options.sack dummyDecoded.options.sack_len true = ok (.None, c'') ∧
        c''.incarnation.agreed.ecn = .On := by
      have huns : user.Conn.syn_ack_unsent asRef asMut asRefRuns asMutRuns ecnAgreedRow = ok false := by
        simp [TcpEffect.syn_ack_unsent_eq, TcpEffect.synAckUnsent, ecnAgreedRow, row]
      obtain ⟨li, hli, -⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec ecnAgreedRow.incarnation.recv.next noAckSegR.seq (by decide))
      have hurg : (TcpProtoSpec.Flags.ofNat noAckSegR.flags.val).urg = false := by decide
      have checks : TcpEffect.OpenChecks asRef asMut asRefRuns asMutRuns ecnAgreedRow noAckSegR
          ⟨false, 0#u64, false, 100#u64, true, li, false, false, false⟩ :=
        ⟨(by rw [TcpLayerArrive.has_rst, hrst]), huns,
          hL, hpaws, hW, hacc, hli, (by rw [TcpLayerArrive.has_syn, hsyn]),
          (by rw [TcpLayerArrive.has_ack, hack]), (by rw [TcpLayerArrive.has_urg, hurg])⟩
      exact ⟨_, (TcpEffect.arrive_open_general_with_effect asRef asMut asRefRuns asMutRuns _ _ _ _ _ _
        _ _).mpr (.noAck checks rfl rfl (TcpEffect.retry_passive_syn_of_no_syn asRef asMut asRefRuns
          asMutRuns _ _ _ _ _ (by rw [TcpLayerArrive.has_syn, hsyn])) rfl), rfl⟩
    obtain ⟨c'', hgw_eq, hc_ecn'⟩ := hgw
    refine ⟨c'', ?_, hc_ecn'⟩
    rw [hgw_eq]
    simp
  obtain ⟨c'', h'', hc_ecn⟩ := hhow
  exact ⟨.None, c'', hrst, hsyn, hpaws,
    ⟨0#u64, 100#u64, hL, hW, hacc⟩, fun h => absurd h (by decide), h'', hc_ecn⟩


/-! ## The SACK scoreboard and loss recovery (RFC 6675, `TcpLayerScoreboard`, `TcpLayerSackRecovery`)

The example of both files: one SACKed run `[12, 20)` with `una = 10`,
`max = 24`, SMSS 2 and nothing sent again (`rxt = 10`). The octets 10 and
11 are lost, the edge is 12, pipe is 4, and the first lost hole is
`[10, 12)`. The connection rows are `TcpLayerSackRecovery.exConn` over
`rowA`.

No row: `TcpLayerSackRecovery.plan_owed_rfc` and
`TcpLayerScoreboard.runs_lost_edge_eq`, `runs_pipe_eq` and
`runs_first_hole_eq` say which translated function a translated function
is; their statements name no constant of the RFC spec, which the
acceptance check refuses (check 2). -/


section SackRecovery


open TcpProtoSpec.SackRecovery

open TcpLayerScoreboard (exRows witness_board witness_apart witness_within witness_lost_edge
  witness_lost_edge_rfc witness_pipe witness_pipe_rfc witness_first_hole witness_max64)

open TcpLayerSackRecovery (bufRef bufMut runsRef runsMut runsLawful exConn ex_apart ex_within
  ex_buffer ex_send_mss_pos ex_send_mss_le ex_mss_pos ex_una_le_max witness_plan_lost
  witness_plan_lost_none witness_sack_recovery witness_resent witness_plan_first)


/-- Octet 10 of the example is not SACKed. -/
theorem ex_unsacked_10 :
    sacked (List.map (fun r : assemble.Run => (r.start.val, r.end.val))
      (List.take (1#usize : Usize).val exRows.val)) 10 = false := by
  rw [witness_board]; decide


/-- Octet 10 of the example meets `NextSeg` rule (1). -/
theorem ex_rule1_10 :
    Rule1 (List.map (fun r : assemble.Run => (r.start.val, r.end.val))
      (List.take (1#usize : Usize).val exRows.val)) 2 10 24 10 10 := by
  rw [witness_board]; decide


/-- The example connection with lost segments owed and cwnd 8. -/
local notation "exLost" => exConn rowA conn.Resend.Lost 8#u64


end SackRecovery


end TcpLayerAcceptance
