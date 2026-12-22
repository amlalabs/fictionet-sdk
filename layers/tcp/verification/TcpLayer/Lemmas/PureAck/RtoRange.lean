import TcpLayer.Lemmas.PureAck.Steps
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Data.General.Go.Host.Rto.AdvancingAckSentBefore
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Scoreboard
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Frames
import TcpLayer.Lemmas.Data.General.Predicted.Window
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Effect.Arrive.AckOfSyn
import TcpLayer.Effect.Arrive.AdvanceUna
import TcpLayer.Effect.Arrive.AdvanceUnaInner
import TcpLayer.Effect.Arrive.AdvanceUnaCold
import TcpLayer.Effect.Arrive.AdvanceUnaCubic
import TcpLayer.Effect.Arrive.LeftHandshakeEdge
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.SetRetransmit
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Conn.RtoMs

/-! # The RTO stays within 1 s and 60 s after a predicted pure ACK (RFC 6298 2.4, 2.5)

With the default RTT configuration, every call of the steps either keeps the RTT state, begins
data (`begin_data`: 3 s or as it was) or takes one RTT sample, which the configuration clamps
to [1000, 60000] ms. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Library (bind_ok_inv ok_inj)
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false

namespace TcpLayerPureAck.RtoRange

/-! ## What the RTO range reads, and the calls that keep it -/

section Calls
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What the steps keep of the RTT state: `P` of the configuration and the estimator holds
after `begin_data` and after an ACK's RTT observation when it held before. -/
structure Keep (P : fictionet_core.rtt.TcpConfig → fictionet_core.rtt.Tcp → Prop) : Prop where
  begins : ∀ (cfg : fictionet_core.rtt.TcpConfig) (t t' : fictionet_core.rtt.Tcp), P cfg t →
    fictionet_core.rtt.Tcp.begin_data t = ok t' → P cfg t'
  observes : ∀ (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (t' : fictionet_core.rtt.Tcp) (valid : (RttProofs.config c.incarnation.rtt_config).Valid),
    TcpLayerTopCloseArriveAckSpec.AckRttObservation iR iM eR eM c stamps ack t' valid →
    P c.incarnation.rtt_config c.incarnation.rtt → P c.incarnation.rtt_config t'

omit iR iM eR eM in
/-- A valid RTT configuration, a bounded estimator, room for SND.ISS + 1, and `P`. -/
structure Fit (P : fictionet_core.rtt.TcpConfig → fictionet_core.rtt.Tcp → Prop)
    (x : conn.Conn B E) : Prop where
  valid : (RttProofs.config x.incarnation.rtt_config).Valid
  bounded : (RttProofs.tcp x.incarnation.rtt).Bounded
  iss : x.incarnation.send.iss.val + 1 ≤ U64.max
  holds : P x.incarnation.rtt_config x.incarnation.rtt

omit iR iM eR eM in
/-- The frame of `Fit`: a row with the same RTT state, configuration and SND.ISS. -/
theorem Fit.of {P : fictionet_core.rtt.TcpConfig → fictionet_core.rtt.Tcp → Prop}
    {x d : conn.Conn B E} (h : Fit P x) (rtt : d.incarnation.rtt = x.incarnation.rtt)
    (config : d.incarnation.rtt_config = x.incarnation.rtt_config)
    (iss : d.incarnation.send.iss = x.incarnation.send.iss) : Fit P d where
  valid := by rw [config]; exact h.valid
  bounded := by rw [rtt]; exact h.bounded
  iss := by rw [iss]; exact h.iss
  holds := by rw [config, rtt]; exact h.holds

variable {P : fictionet_core.rtt.TcpConfig → fictionet_core.rtt.Tcp → Prop}

theorem fit_sample (keep : Keep iR iM eR eM P) {x d : conn.Conn B E}
    {stamps : Option (U32 × U32)} {ack : U64} (h : Fit P x)
    (run : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) : Fit P d := by
  obtain ⟨rtt', m, kact, pass, r, again, -, bounded, -, -, observation⟩ :=
    TcpLayerTopCloseArriveAckSpec.sample_from_ack_observation_spec iR iM eR eM x stamps ack
      h.valid h.bounded h.iss
  rw [again] at run
  obtain rfl := ok_inj run
  exact ⟨h.valid, bounded, h.iss, keep.observes x stamps ack rtt' h.valid observation h.holds⟩

theorem fit_edge (keep : Keep iR iM eR eM P) {x d : conn.Conn B E} {una ack : U64} (h : Fit P x)
    (run : arrive.Conn.left_handshake_edge iR iM eR eM x una ack = ok d) : Fit P d := by
  cases (TcpEffect.left_handshake_edge_effect iR iM eR eM x una ack d).mp run with
  | begin_data _ _ began _ =>
    obtain ⟨t, again, bounded⟩ :=
      TcpLayerTopCloseArriveUnaSpec.begin_data_total x.incarnation.rtt h.bounded
    obtain rfl := ok_inj (again.symm.trans began)
    exact ⟨h.valid, bounded, h.iss, keep.begins _ _ _ h.holds began⟩
  | keep_rtt _ _ => exact h.of rfl rfl rfl

theorem fit_clear {x d : conn.Conn B E} (h : Fit P x)
    (run : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) : Fit P d := by
  rewrite [conn.Conn.clear_limited_transmit_eq] at run
  simp only [lift, bind_ok] at run
  split at run <;> (rw [← ok_inj run]; exact h.of rfl rfl rfl)

theorem fit_set {x d : conn.Conn B E} {t : U64} (h : Fit P x)
    (run : conn.Conn.set_retransmit iR iM eR eM x t = ok d) : Fit P d := by
  rw [conn.Conn.set_retransmit_eq, TcpEffect.settle_eq, bind_ok] at run
  obtain rfl := ok_inj run
  exact h.of rfl rfl rfl

theorem fit_refresh {x d : conn.Conn B E} (h : Fit P x)
    (run : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : Fit P d := by
  obtain ⟨_, rfl⟩ := TcpLayerArrive.refresh_cold_mask_only_mask iR iM eR eM _ _ run
  exact h.of rfl rfl rfl

theorem fit_round {x d : conn.Conn B E} {ack : U64} (h : Fit P x)
    (run : arrive.Conn.ep_round_ack iR iM eR eM x ack = ok d) : Fit P d := by
  obtain ⟨_, rfl⟩ := TcpLayerArrive.ep_round_ack_result iR iM eR eM _ _ _ run
  exact h.of rfl rfl rfl

theorem fit_finish {x d : conn.Conn B E} {ack : U64} (h : Fit P x)
    (run : arrive.Conn.finish_fast_recovery iR iM eR eM x ack = ok d) : Fit P d := by
  obtain ⟨_, rfl, _⟩ := TcpLayerArrive.finish_fast_recovery_result iR iM eR eM _ _ _ run
  exact h.of rfl rfl rfl

theorem fit_recovery_acked {x d : conn.Conn B E} (h : Fit P x)
    (run : arrive.Conn.recovery_acked iR iM eR eM x = ok d) : Fit P d := by
  obtain ⟨slow, once, sack⟩ := TcpLayerArrive.recovery_acked_cases iR iM eR eM x d run
  by_cases fast : x.incarnation.congestion.recovery = .Fast
  · cases mode : x.incarnation.congestion.repair with
    | Partial => rw [once fast mode]; exact h.of rfl rfl rfl
    | Sack =>
      obtain ⟨_, _, _, rfl, _⟩ :=
        TcpLayerArrive.sack_recovery_changes iR iM eR eM x d (sack fast mode)
      exact h.of rfl rfl rfl
  · rw [slow fast]; exact h.of rfl rfl rfl

theorem fit_recovery_ack {x d : conn.Conn B E} {acked ack : U64} (h : Fit P x)
    (run : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) : Fit P d := by
  unfold arrive.Conn.recovery_ack at run
  obtain ⟨_, rounded, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨_, recovered, run⟩ := bind_ok_inv run
  have f := fit_recovery_acked iR iM eR eM
    (by exact (fit_round iR iM eR eM h rounded).of rfl rfl rfl) recovered
  split at run
  · obtain ⟨_, finish, refresh⟩ := bind_ok_inv run
    exact fit_refresh iR iM eR eM (fit_finish iR iM eR eM f finish) refresh
  · rw [← ok_inj run]; exact f

theorem fit_plain {x d : conn.Conn B E} {una ack acked : U64} (h : Fit P x)
    (step : TcpEffect.AdvanceUnaColdPlainCc iR iM eR eM x una ack acked d) : Fit P d := by
  cases step with
  | reno _ _ => exact h.of rfl rfl rfl
  | cubic _ run =>
    cases (TcpEffect.advance_una_cubic_effect iR iM eR eM _ _ _ _ _).mp run <;>
      exact h.of rfl rfl rfl

theorem fit_cold (keep : Keep iR iM eR eM P) {x d : conn.Conn B E} {una ack acked : U64}
    {stamps : Option (U32 × U32)} (h : Fit P x)
    (run : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps false = ok d) :
    Fit P d := by
  cases (TcpEffect.advance_una_cold_effect iR iM eR eM _ _ _ _ _ _ _).mp run with
  | ece_fast_exit _ _ _ ece | ece_fast_stay _ _ _ ece | ece_not_fast _ _ _ ece => cases ece
  | plain_fast clear _ sample _ _ round step acked tail refresh =>
    have f2 := fit_sample iR iM eR eM keep
      (by exact (fit_clear iR iM eR eM h clear).of rfl rfl rfl) sample
    have f4 := fit_recovery_acked iR iM eR eM
      (fit_plain iR iM eR eM (fit_round iR iM eR eM f2 round) step) acked
    refine fit_refresh iR iM eR eM ?_ refresh
    cases tail with
    | finish _ finish => exact fit_finish iR iM eR eM f4 finish
    | stay _ => exact f4
  | plain_not_fast clear _ sample _ _ step refresh =>
    have f4 := fit_plain iR iM eR eM (fit_sample iR iM eR eM keep
      (by exact (fit_clear iR iM eR eM h clear).of rfl rfl rfl) sample) step
    refine fit_refresh iR iM eR eM ?_ refresh
    unfold TcpEffect.advanceUnaColdClearPrevLoss
    split <;> exact f4.of rfl rfl rfl

theorem fit_congestion (keep : Keep iR iM eR eM P) {x y d : conn.Conn B E} {ack acked : U64}
    {stamps : Option (U32 × U32)} (h : Fit P y)
    (step : TcpEffect.AdvanceUnaCongestion iR iM eR eM x y ack acked stamps false d) : Fit P d := by
  cases step with
  | cold _ run => exact fit_cold iR iM eR eM keep h run
  | fast _ _ sample _ run =>
    exact fit_recovery_ack iR iM eR eM (fit_sample iR iM eR eM keep h sample) run
  | open_ack _ _ sample _ _ => exact (fit_sample iR iM eR eM keep h sample).of rfl rfl rfl

theorem fit_inner (keep : Keep iR iM eR eM P) {x d : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)} (h : Fit P x)
    (run : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps false = ok d) : Fit P d := by
  have edged {issNext : U64} {r : ring.Ring B} {tracked : Bool × flight.Flight E}
      {y : conn.Conn B E}
      (edge : TcpEffect.AdvanceUnaHandshake iR iM eR eM (TcpEffect.advanceUnaFlight x tracked)
        issNext ack r y) : Fit P y := by
    cases edge with
    | left_edge _ edge => exact fit_edge iR iM eR eM keep (by exact h.of rfl rfl rfl) edge
    | past_edge _ => exact h.of rfl rfl rfl
  cases TcpEffect.advance_una_inner_to_run iR iM eR eM run with
  | all_acked _ _ _ _ _ _ edge cong _ timer =>
    have f := fit_congestion iR iM eR eM keep (edged edge) cong
    cases timer with
    | disarm _ set =>
      exact (fit_set iR iM eR eM (by exact f.of rfl rfl rfl) set).of rfl rfl rfl
    | hold_rearm _ _ _ _ set =>
      exact (fit_set iR iM eR eM (by exact f.of rfl rfl rfl) set).of rfl rfl rfl
    | hold_keep _ _ _ _ => exact f.of rfl rfl rfl
  | in_flight _ _ _ _ _ _ edge cong _ _ timer idle =>
    have f := fit_congestion iR iM eR eM keep (edged edge) cong
    cases timer with
    | rearm _ set =>
      have g := fit_set iR iM eR eM (by exact f.of rfl rfl rfl) set
      cases idle <;> exact g.of rfl rfl rfl
    | hold_keep _ _ _ => cases idle <;> exact f.of rfl rfl rfl

/-- `take_window` keeps the RTT state. -/
theorem take_window_rtt {x y : conn.Conn B E} {p u a w : U64}
    (run : arrive.Conn.take_window iR iM eR eM x p u a w = ok y) :
    y.incarnation.rtt = x.incarnation.rtt := by
  unfold arrive.Conn.take_window at run
  obtain ⟨y1, hy1, run⟩ := bind_ok_inv run
  have h1 : y1.incarnation.rtt = x.incarnation.rtt := by
    rcases TcpLayerTopDataGeneralPredictedWindow.update_window_scaled_cases iR iM eR eM x y1 p a w hy1
      with ⟨_, e⟩ | e <;> subst e <;> rfl
  split at run
  · obtain ⟨_, -, run⟩ := bind_ok_inv run
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    split at run
    · obtain ⟨_, again, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM _
      rw [again] at run
      rw [← ok_inj run, fields]
      exact h1
    · rw [← ok_inj run]; exact h1
  · rw [← ok_inj run]; exact h1

/-! ## The two properties kept -/

/-- The default configuration and an RTO within [1000, 60000] ms. -/
def InRange (cfg : fictionet_core.rtt.TcpConfig) (t : fictionet_core.rtt.Tcp) : Prop :=
  cfg = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } ∧
    1000 ≤ t.rto.val ∧ t.rto.val ≤ 60000

theorem keep_in_range : Keep iR iM eR eM InRange where
  begins _ _ _ h run := ⟨h.1, TcpLayerTopCloseArriveUnaSpec.begin_data_rto_range run h.2.1 h.2.2⟩
  observes c stamps _ t' _ observation h :=
    ⟨h.1, TcpLayerTopDataGeneralGoHost.rto_range_of_ack_observation
      (sg := ⟨0#u32, 0#u32, 0#u8, 0#u16, 0#u16, 0#usize, 0#usize, stamps⟩)
      (row := { c with incarnation.rtt := t' }) observation h.1 h.2.1 h.2.2⟩

/-- A positive RTO, under any valid configuration. -/
def Positive (_ : fictionet_core.rtt.TcpConfig) (t : fictionet_core.rtt.Tcp) : Prop :=
  0 < t.rto.val

omit iR iM eR eM in
/-- A sample's RTO is at least the configured minimum, so positive. -/
theorem timeout_positive (cfg : RttSpec.Tcp.Config.Checked) (e : RttSpec.Precision.Estimate) :
    0 < min RttSpec.clockLimit (RttSpec.Precision.timeout cfg e) := by
  have floor := cfg.2.2.1
  have caps := cfg.2.2.2.2
  have limit : 0 < RttSpec.clockLimit := Nat.two_pow_pos 64
  unfold RttSpec.Precision.timeout
  cases most : cfg.val.maximum with
  | none => dsimp only; omega
  | some cap => have := (caps cap most).1; dsimp only; omega

theorem keep_positive : Keep iR iM eR eM Positive where
  begins _ t _ h run := by
    unfold fictionet_core.rtt.Tcp.begin_data at run
    split at run
    · obtain rfl := ok_inj run.symm
      show 0 < (3000#u128 : U128).val
      decide
    · obtain rfl := ok_inj run.symm
      exact h
  observes c stamps ack t' valid observation h := by
    obtain ⟨tv, native, _⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
    have sample := observation tv native
    cases chosen : TcpLayerTopCloseArriveAckSpec.ackRttSample c stamps ack tv with
    | none =>
      simp only [chosen] at sample
      rw [sample]
      exact h
    | some observed =>
      simp only [chosen] at sample
      have timeout := congrArg (fun state : RttSpec.FiniteTcp.State => state.rto) sample
      change t'.rto.val = _ at timeout
      unfold Positive
      by_cases eligible : (RttProofs.sample observed).Eligible
      · simp only [RttSpec.FiniteTcp.observe, eligible, ↓reduceIte, RttSpec.FiniteTcp.measure]
          at timeout
        rw [timeout]
        exact timeout_positive _ _
      · simp only [RttSpec.FiniteTcp.observe, eligible, ↓reduceIte] at timeout
        rw [timeout]
        exact h

end Calls

/-! ## The steps -/

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "bR" => mem.coreconvertAsRefSelf_BufferSliceU8Inst
local notation "bM" => mem.coreconvertAsMutSelf_BufferSliceU8Inst
local notation "eR" => mem.coreconvertAsRefSelf_RunsSliceRunInst
local notation "eM" => mem.coreconvertAsMutSelf_RunsSliceRunInst

variable {P : fictionet_core.rtt.TcpConfig → fictionet_core.rtt.Tcp → Prop}

theorem fit_opened {x row1 : conn.Conn Bf Rn} {seqWire : U32} {window : U16} {ack : U64}
    (h : Fit P x) (opened : TcpEffect.PredictedOpened mem x seqWire window ack row1) :
    Fit P row1 := by
  cases opened with
  | kept _ => exact h
  | ackOfSyn _ run =>
    cases (TcpEffect.ack_of_syn_effect bR bM eR eM _ _ _ _ _).mp run with
    | established _ _ _ _ refresh | finWait1 _ _ _ _ refresh | other _ _ _ refresh =>
      exact fit_refresh bR bM eR eM (by exact h.of rfl rfl rfl) refresh

/-- What the steps keep of the RTT state, from a well formed row. -/
theorem steps_keep (laws : TcpStorageLaws mem) (keep : Keep bR bM eR eM P) {b a : conn.Conn Bf Rn}
    {seqWire : U32} {window : U16} {ack clock : U64} (sound : TcpLayerPureAck.WellFormedRow laws b)
    (steps : TcpLayerPureAck.Steps mem b seqWire window ack clock a)
    (holds : P b.incarnation.rtt_config b.incarnation.rtt) :
    ∃ cfg, P cfg a.incarnation.rtt := by
  have fit : Fit P b := {
    valid := sound.rttConfig
    bounded := sound.rtt
    iss := by
      have issUna : b.incarnation.send.iss.val ≤ b.incarnation.send.una.val := sound.issUna
      have unaMax : b.incarnation.send.una.val ≤ b.incarnation.send.max.val := sound.unaMax
      have maxLimit : b.incarnation.send.max.val < seq.LIMIT.val := sound.maxLimit
      have := seq.LIMIT_val
      scalar_tac
    holds := holds }
  have final {row1 row2 row3 row4 : conn.Conn Bf Rn} {offered : U64} {step : arrive.Step}
      (opened : TcpEffect.PredictedOpened mem { b with now := TcpLayerPureAck.rowTime b clock }
        seqWire window ack row1)
      (advanced : arrive.Conn.advance_una bR bM eR eM (TcpLayerPureAck.noted row1 window offered)
        ack none = ok row2)
      (windowed : arrive.Conn.take_window bR bM eR eM row2 row2.incarnation.recv.next
        row1.incarnation.send.una ack offered = ok row3)
      (after : arrive.Conn.after_ack bR bM eR eM row3 = ok (step, row4)) :
      ∃ cfg, P cfg row4.incarnation.rtt := by
    have f1 := fit_opened (by exact fit.of rfl rfl rfl) opened
    rw [TcpEffect.advance_una_eq] at advanced
    have f2 := fit_inner bR bM eR eM keep (by exact f1.of rfl rfl rfl) advanced
    rw [TcpLayerTopCloseArriveAckSyncSpec.after_ack_rtt bR bM eR eM row3 after,
      take_window_rtt bR bM eR eM windowed]
    exact ⟨_, f2.holds⟩
  cases steps with
  | go opened _ advanced windowed after _ =>
    obtain ⟨cfg, r⟩ := final opened advanced windowed after
    refine ⟨cfg, ?_⟩
    unfold TcpLayerTopDataGeneralPredictedAckState.owedAfter
    split <;> exact r
  | other opened _ advanced windowed after _ =>
    obtain ⟨cfg, r⟩ := final opened advanced windowed after
    exact ⟨cfg, r⟩

end TcpLayerPureAck.RtoRange

namespace TcpLayerPureAck

open RtoRange

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- RFC 6298 2.4, 2.5: with the default RTT configuration, the RTO stays within
[1000, 60000] ms after a predicted pure ACK. -/
theorem rto_range_after (laws : TcpStorageLaws mem) {b a : conn.Conn Bf Rn} {seqWire : U32}
    {window : U16} {ack clock : U64}
    (sound : WellFormedRow laws b) (_ready : ReadyForAck b clock)
    (steps : Steps mem b seqWire window ack clock a)
    (default : b.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (range : 1000 ≤ b.rtt.rto.val ∧ b.rtt.rto.val ≤ 60000) :
    1000 ≤ a.rtt.rto.val ∧ a.rtt.rto.val ≤ 60000 := by
  have config : b.incarnation.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } := by
    change b.rtt_config = _
    rw [default]
    unfold fictionet_core.rtt.TcpConfig.DEFAULT
    rfl
  obtain ⟨_, _, floor, cap⟩ := steps_keep laws (keep_in_range _ _ _ _) sound steps ⟨config, range⟩
  exact ⟨floor, cap⟩

/-- RFC 6298 2.4, 2.5: under any valid RTT configuration, the RTO stays positive after a
predicted pure ACK. -/
theorem rto_positive_after (laws : TcpStorageLaws mem) {b a : conn.Conn Bf Rn} {seqWire : U32}
    {window : U16} {ack clock : U64}
    (sound : WellFormedRow laws b) (_ready : ReadyForAck b clock)
    (steps : Steps mem b seqWire window ack clock a)
    (positive : 0 < (TcpEffect.rtoMs b).val) :
    0 < (TcpEffect.rtoMs a).val := by
  rw [TcpEffect.rtoMs_val] at positive ⊢
  have far : 0 < seq.FAR.val := by rw [seq.FAR_val]; decide
  obtain ⟨_, after⟩ := steps_keep laws (keep_positive _ _ _ _) sound steps (Nat.lt_min.mp positive).1
  exact Nat.lt_min.mpr ⟨after, far⟩

end TcpLayerPureAck

#print axioms TcpLayerPureAck.rto_range_after
#print axioms TcpLayerPureAck.rto_positive_after
