import TcpLayer.Lemmas.PureAck.PlainRow
import TcpLayer.Effect.Arrive.AckOfSyn
import TcpLayer.Effect.Arrive.AdvanceUnaCold
import TcpLayer.Effect.Arrive.AdvanceUnaCubic
import TcpLayer.Effect.Arrive.AdvanceUnaInner
import TcpLayer.Effect.Arrive.SampleFromAck
import TcpLayer.Effect.Congestion.CubicNewAck
import TcpLayer.Effect.Congestion.CubicUpdateEst
import TcpLayer.Effect.Congestion.NewAck
import TcpLayer.Effect.Congestion.OpenAck
import TcpLayer.Effect.Congestion.RecoveryAck
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Lemmas.AckStage.Gate.AdvanceUnaInnerGate
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec

/-! # Parts of `row_steps`: what `advance_una` keeps of the congestion state and the timer, and the
row the opening leaves -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopCloseSpec
open Library (bind_ok_inv ok_inj)

set_option autoImplicit false

namespace TcpLayerPureAck.RowStepsParts

/-! ## What `advance_una` leaves besides `advance_una_inner_total_with_timer` -/

section Frames
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What the calls on the congestion state keep: the segments counted in the initial window,
and cwnd and ssthresh within the largest window. The row after comes first. -/
structure Keeps (sent : U64) (c : congestion.Congestion) (sent0 : U64)
    (c0 : congestion.Congestion) : Prop where
  sent : sent = sent0
  cap : c0.cwnd.val ≤ 1073725440 ∧ c0.ssthresh.val ≤ 1073725440 ∧ c0.mss.val ≤ 65535 →
    c.cwnd.val ≤ 1073725440 ∧ c.ssthresh.val ≤ 1073725440 ∧ c.mss.val ≤ 65535

/-- `Keeps` on two rows, the row after first. -/
abbrev RowKeeps (d x : conn.Conn B E) : Prop :=
  Keeps d.incarnation.send_cold.iw_sent d.incarnation.congestion
    x.incarnation.send_cold.iw_sent x.incarnation.congestion

theorem Keeps.trans {s1 s2 s3 : U64} {c1 c2 c3 : congestion.Congestion}
    (last : Keeps s1 c1 s2 c2) (first : Keeps s2 c2 s3 c3) : Keeps s1 c1 s3 c3 :=
  ⟨last.sent.trans first.sent, fun h => last.cap (first.cap h)⟩

theorem refresh_keeps {x d : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : RowKeeps d x := by
  obtain ⟨_, rfl, _⟩ := TcpLayerTopAckStageGate.refresh_gate iR iM eR eM x d run
  exact ⟨rfl, id⟩

theorem clear_keeps {x d : conn.Conn B E}
    (run : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) : RowKeeps d x := by
  rewrite [conn.Conn.clear_limited_transmit_eq] at run
  simp only [lift, bind_ok] at run
  split at run <;> (rw [← ok_inj run]; exact ⟨rfl, id⟩)

theorem acked_keeps {x d : conn.Conn B E}
    (run : arrive.Conn.recovery_acked iR iM eR eM x = ok d) : RowKeeps d x := by
  obtain ⟨slow, once, sack⟩ := TcpLayerArrive.recovery_acked_cases iR iM eR eM x d run
  by_cases fast : x.incarnation.congestion.recovery = .Fast
  · cases mode : x.incarnation.congestion.repair with
    | Partial => rw [once fast mode]; exact ⟨rfl, id⟩
    | Sack =>
      obtain ⟨_, _, _, rfl, less⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM x d (sack fast mode)
      exact ⟨rfl, fun h => ⟨less.trans h.1, h.2⟩⟩
  · rw [slow fast]; exact ⟨rfl, id⟩

theorem finish_keeps {x d : conn.Conn B E} {ack : U64}
    (run : arrive.Conn.finish_fast_recovery iR iM eR eM x ack = ok d) : RowKeeps d x := by
  obtain ⟨_, rfl, _⟩ := TcpLayerArrive.finish_fast_recovery_result iR iM eR eM x d ack run
  exact ⟨rfl, id⟩

theorem sample_keeps {x d : conn.Conn B E} {stamps : Option (U32 × U32)} {ack : U64}
    (run : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) : RowKeeps d x := by
  refine ⟨congrArg conn.SendCold.iw_sent
    (TcpLayerTopAckStageGate.sample_from_ack_keeps iR iM eR eM x d stamps ack run).cold, fun h => ?_⟩
  obtain ⟨p, r, same⟩ := TcpEffect.sample_from_ack_congestion iR iM eR eM x d stamps ack run
  obtain ⟨frame, slow⟩ :=
    TcpEffect.hyAcked_frame x.incarnation.congestion ack x.incarnation.send.max p r
  rw [same, frame]
  refine ⟨h.1, ?_, h.2.2⟩
  rcases slow with slow | ⟨slow, _⟩ <;> dsimp only <;> rw [slow]
  · exact h.2.1
  · exact h.1

theorem round_keeps {x d : conn.Conn B E} {ack : U64}
    (run : arrive.Conn.ep_round_ack iR iM eR eM x ack = ok d) : RowKeeps d x := by
  obtain ⟨_, rfl, _⟩ := TcpLayerTopAckStageGate.ep_round_ack_gate iR iM eR eM x d ack run
  exact ⟨rfl, id⟩

theorem recovery_ack_keeps {c d : congestion.Congestion} {bytes ack : U64} (sent : U64)
    (run : congestion.recovery_ack c bytes ack = ok d) : Keeps sent d sent c := by
  refine ⟨rfl, fun h => ?_⟩
  cases (TcpEffect.Congestion.recovery_ack_effect _ _ _ _).mp run with
  | full _ => exact ⟨h.2.1, h.2⟩
  | partialSack _ _ capped =>
    refine ⟨?_, h.2⟩
    rw [TcpEffect.min64_val capped]
    exact Nat.min_le_right _ _
  | @partialNewReno deflated _ _ deflate =>
    refine ⟨?_, h.2⟩
    change (core.num.U64.saturating_add deflated (TcpEffect.Congestion.partialBack bytes c.mss)).val ≤ _
    have less := TcpEffect.sub0_val deflate
    rw [Library.u64_saturating_add_val]
    unfold TcpEffect.Congestion.partialBack
    have none_ : (0#u64).val = 0 := rfl
    split <;> omega

theorem grown_le (c : congestion.Congestion) (step : U64) :
    (TcpEffect.Congestion.grown c step).val ≤ 1073725440 := by
  rw [TcpEffect.Congestion.grown_val]
  exact Nat.min_le_right _ _

theorem open_ack_keeps {c d : congestion.Congestion} {bytes una next : U64} (sent : U64)
    (run : congestion.open_ack c bytes una next = ok d) : Keeps sent d sent c := by
  refine ⟨rfl, fun h => ?_⟩
  rw [TcpEffect.Congestion.open_ack_eq] at run
  rw [← ok_inj run]
  unfold TcpEffect.Congestion.openAcked
  split
  · exact h
  split
  · exact ⟨grown_le _ _, h.2⟩
  split
  · exact h
  · exact ⟨grown_le _ _, h.2⟩

theorem cubic_keeps {c d : congestion.Congestion} {cb cb' : congestion.Cubic}
    {acked ack rtt now : U64} {app : Bool} (sent : U64)
    (run : congestion.cubic_new_ack c cb acked ack rtt now app = ok (d, cb')) : Keeps sent d sent c := by
  cases (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mp run with
  | fast _ recovery => exact recovery_ack_keeps sent recovery
  | nothing | appLimited | flat => exact ⟨rfl, id⟩
  | slow | concave => exact ⟨rfl, fun h => ⟨grown_le _ _, h.2⟩⟩
  | friendly _ _ _ avoid _ _ est _ _ =>
    refine ⟨rfl, fun h => ⟨?_, h.2⟩⟩
    change (TcpEffect.greater _ _).val ≤ _
    rw [TcpEffect.greater_val]
    cases (TcpEffect.Congestion.cubic_update_est_effect _ _ _ _ _).mp est with
    | zeroCwnd zero =>
      have avoid : c.ssthresh.val < c.cwnd.val := avoid
      rw [zero] at avoid
      exact absurd avoid (Nat.not_lt_zero _)
    | updated _ _ capped =>
      have less := TcpEffect.min64_val capped
      have := h.1
      have most : (1073725440#u64).val = 1073725440 := rfl
      change max c.cwnd.val (UScalar.val _) ≤ _
      rw [less]
      omega

theorem plainCc_keeps {x d : conn.Conn B E} {una ack acked : U64}
    (step : TcpEffect.AdvanceUnaColdPlainCc iR iM eR eM x una ack acked d) : RowKeeps d x := by
  cases step with
  | reno _ run =>
    cases (TcpEffect.Congestion.new_ack_effect _ _ _ _ _ _).mp run with
    | fast _ call => exact recovery_ack_keeps _ call
    | openAck _ call => exact open_ack_keeps _ call
  | cubic _ run =>
    cases (TcpEffect.advance_una_cubic_effect iR iM eR eM _ _ _ _ _).mp run with
    | rto _ _ _ _ call | smoothed _ _ _ call => exact cubic_keeps _ call

theorem clearLoss_keeps (x : conn.Conn B E) (ack : U64) :
    RowKeeps (TcpEffect.advanceUnaColdClearPrevLoss x ack) x := by
  unfold TcpEffect.advanceUnaColdClearPrevLoss
  split <;> exact ⟨rfl, id⟩

theorem cold_keeps {x d : conn.Conn B E} {una ack acked : U64}
    {stamps : Option (U32 × U32)}
    (run : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps false = ok d) :
    RowKeeps d x := by
  cases (TcpEffect.advance_una_cold_effect iR iM eR eM _ _ _ _ _ _ _).mp run with
  | ece_fast_exit _ _ _ ece | ece_fast_stay _ _ _ ece | ece_not_fast _ _ _ ece => cases ece
  | plain_fast clear _ sample _ _ round step acked tail refresh =>
    have before := (acked_keeps iR iM eR eM acked :).trans
      ((plainCc_keeps iR iM eR eM step :).trans ((round_keeps iR iM eR eM round :).trans
        ((sample_keeps iR iM eR eM sample :).trans (clear_keeps iR iM eR eM clear :))))
    refine (refresh_keeps iR iM eR eM refresh :).trans ?_
    cases tail with
    | finish _ finish => exact (finish_keeps iR iM eR eM finish :).trans before
    | stay _ => exact before
  | plain_not_fast clear _ sample _ _ step refresh =>
    exact (refresh_keeps iR iM eR eM refresh :).trans ((clearLoss_keeps _ _ :).trans
      ((plainCc_keeps iR iM eR eM step :).trans ((sample_keeps iR iM eR eM sample :).trans
        (clear_keeps iR iM eR eM clear :))))

theorem congestion_keeps {x y d : conn.Conn B E} {ack acked : U64}
    {stamps : Option (U32 × U32)}
    (step : TcpEffect.AdvanceUnaCongestion iR iM eR eM x y ack acked stamps false d) :
    RowKeeps d y := by
  cases step with
  | cold _ run => exact cold_keeps iR iM eR eM run
  | fast _ _ sample _ run =>
    obtain ⟨_, rounded, run⟩ := bind_ok_inv (by unfold arrive.Conn.recovery_ack at run; exact run)
    obtain ⟨_, recovered, run⟩ := bind_ok_inv run
    obtain ⟨_, acked, run⟩ := bind_ok_inv run
    have before := (acked_keeps iR iM eR eM acked :).trans ((recovery_ack_keeps _ recovered :).trans
      ((round_keeps iR iM eR eM rounded :).trans (sample_keeps iR iM eR eM sample :)))
    split at run
    · obtain ⟨_, finish, refresh⟩ := bind_ok_inv run
      exact (refresh_keeps iR iM eR eM refresh :).trans
        ((finish_keeps iR iM eR eM finish :).trans before)
    · rw [← ok_inj run]; exact before
  | open_ack _ _ sample _ call =>
    exact (open_ack_keeps _ call :).trans (sample_keeps iR iM eR eM sample :)

/-- The congestion state, the resend owed and the retransmission timer after `advance_una_inner`, with
no ECN hold on the timer. -/
theorem advance_tail {x d : conn.Conn B E} {ack : U64}
    (run : arrive.Conn.advance_una_inner iR iM eR eM x ack none false = ok d)
    (ecn : d.incarnation.ecn = x.incarnation.ecn)
    (max : d.incarnation.send.max = x.incarnation.send.max)
    (within : ack.val ≤ x.incarnation.send.max.val) :
    RowKeeps d x ∧ (ack = x.incarnation.send.max → d.incarnation.resend = .No) ∧
      (x.incarnation.ecn.timer_hold = false →
        d.incarnation.timers.retransmit = (if ack = x.incarnation.send.max then seq.FAR
          else core.num.U64.saturating_add d.now (TcpEffect.rtoMs d)) ∧
        d.incarnation.timers.wake = TcpEffect.wakeOf d.incarnation.timers) := by
  have edgeKept {issNext : U64} {ring : ring.Ring B} {tracked : Bool × flight.Flight E}
      {y : conn.Conn B E} (edge : TcpEffect.AdvanceUnaHandshake iR iM eR eM
        (TcpEffect.advanceUnaFlight x tracked) issNext ack ring y) : RowKeeps y x := by
    cases edge with
    | left_edge _ edge =>
      have kept := TcpLayerTopAckStageGate.left_handshake_gate iR iM eR eM _ _ _ _ edge
      exact ⟨congrArg conn.SendCold.iw_sent kept.2.2.1, fun h => by
        rw [show y.incarnation.congestion = x.incarnation.congestion from kept.2.2.2.1]; exact h⟩
    | past_edge _ => exact ⟨rfl, id⟩
  cases TcpEffect.advance_una_inner_to_run iR iM eR eM run with
  | all_acked _ _ _ _ _ _ edge cong reached timer =>
    have kept := (congestion_keeps iR iM eR eM cong).trans (edgeKept edge)
    cases timer with
    | disarm _ set =>
      rw [conn.Conn.set_retransmit_eq, TcpEffect.settle_eq, bind_ok] at set
      obtain rfl := ok_inj set
      have full : ack = x.incarnation.send.max := by
        apply UScalar.eq_of_val_eq
        have := congrArg UScalar.val max
        have low := UScalar.le_equiv _ _ |>.mp reached
        change _ = _ at this
        dsimp only [TcpEffect.advanceUnaAllAcked] at this
        omega
      exact ⟨kept, fun _ => rfl, fun _ => ⟨by rw [ite_eq_left full], rfl⟩⟩
    | hold_rearm _ hold _ _ set =>
      rw [conn.Conn.set_retransmit_eq, TcpEffect.settle_eq, bind_ok] at set
      obtain rfl := ok_inj set
      refine ⟨kept, fun _ => rfl, fun off => ?_⟩
      rw [← ecn] at off
      exact absurd (hold.symm.trans off) (by decide)
    | hold_keep _ hold _ _ =>
      refine ⟨kept, fun _ => rfl, fun off => ?_⟩
      rw [← ecn] at off
      exact absurd (hold.symm.trans off) (by decide)
  | in_flight _ _ _ _ _ _ edge cong below rto timer idle =>
    have kept := (congestion_keeps iR iM eR eM cong).trans (edgeKept edge)
    rw [TcpEffect.rto_ms_eq] at rto
    obtain rfl := ok_inj rto
    cases timer with
    | rearm _ set =>
      rw [conn.Conn.set_retransmit_eq, TcpEffect.settle_eq, bind_ok] at set
      obtain rfl := ok_inj set
      cases idle <;>
      · have less : ack ≠ x.incarnation.send.max := fun full => by
          rw [full, ← max] at below
          exact Nat.lt_irrefl _ below
        exact ⟨kept, fun full => absurd full less, fun _ => ⟨by rw [ite_eq_right less]; rfl, rfl⟩⟩
    | hold_keep _ hold _ =>
      cases idle <;>
      · have less : ack ≠ x.incarnation.send.max := fun full => by
          rw [full, ← max] at below
          exact Nat.lt_irrefl _ below
        refine ⟨kept, fun full => absurd full less, fun off => ?_⟩
        rw [← ecn] at off
        exact absurd (hold.symm.trans off) (by decide)

end Frames

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "bR" => mem.coreconvertAsRefSelf_BufferSliceU8Inst
local notation "bM" => mem.coreconvertAsMutSelf_BufferSliceU8Inst
local notation "eR" => mem.coreconvertAsRefSelf_RunsSliceRunInst
local notation "eM" => mem.coreconvertAsMutSelf_RunsSliceRunInst

/-- The window `window` scaled by the peer's shift. -/
theorem scaled_exists (window : U16) (shift : U8) (small : shift.val ≤ 14) :
    ∃ scaled : U64, core.convert.num.FromU64U16.from window <<< shift = ok scaled ∧
      scaled.val = window.val * 2 ^ shift.val := by
  have value : (core.convert.num.FromU64U16.from window).val = window.val := by
    simp
  have bound : window.val < 65536 := window.hBounds
  have power : 2 ^ shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) small
  have size : UScalar.size .U64 = 18446744073709551616 := by scalar_tac
  obtain ⟨scaled, run, val, _⟩ := Library.ok_of_spec
    (UScalar.ShiftLeft_spec (core.convert.num.FromU64U16.from window) shift
      (UScalar.size .U64) (by simp; omega) rfl)
  refine ⟨scaled, run, ?_⟩
  rw [val, value, Nat.shiftLeft_eq, size, Nat.mod_eq_of_lt]
  nlinarith

/-! ## The row after the opening -/

/-- Our SYN is acknowledged by this ACK. -/
abbrev SynDue (b : conn.Conn Bf Rn) : Prop := b.state = .SynReceived ∨ b.send.una = b.send.iss

/-- The row `ack_of_syn` left, or the row as it was. -/
structure Opened (b : conn.Conn Bf Rn) (ack clock scaled : U64) (x : conn.Conn Bf Rn) :
    Prop where
  shape : ∃ st sent mask changed, x = { b with
    now := rowTime b clock, changed := changed, incarnation.state := st,
    incarnation.send := sent, incarnation.cold_mask := mask }
  state : x.state = openedState b
  una : x.send.una = b.send.una
  iss : x.send.iss = b.send.iss
  next : x.send.next = b.send.next
  max : x.send.max = b.send.max
  fin : x.send.fin = b.send.fin
  mask : ColdMaskSound x
  due : SynDue b → x.send.window = scaled ∧ x.send.wl1 = b.recv.next ∧ x.send.wl2 = ack
  kept : ¬ SynDue b → x.send.window = b.send.window ∧ x.send.wl1 = b.send.wl1 ∧
    x.send.wl2 = b.send.wl2
  maxWindow : (if scaled > x.incarnation.send.max_window then scaled
    else x.incarnation.send.max_window).val = Nat.max b.send.max_window.val scaled.val

theorem lift_next {next : U64} {wire : U32} (low : next.val < seq.LIMIT.val)
    (at_ : seq.wire next = ok wire) : seq.lift_seq next wire = ok next := by
  obtain ⟨v, run, value⟩ := Library.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec next wire (by rw [seq.LIMIT_val] at low; omega))
  rw [run]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  have wired := TcpEffect.wire_val at_
  rw [value]
  rcases TcpLayerAcceptable.lifted_cases next.val wire.val with ⟨near, eq⟩ | ⟨far, eq⟩ <;>
    unfold TcpLayerAcceptable.dist at * <;> omega

theorem raised_val (a b : U64) : (if a > b then a else b).val = Nat.max b.val a.val := by
  split
  · rename_i more
    have : b.val < a.val := more
    exact (Nat.max_eq_right this.le).symm
  · rename_i less
    have : ¬ b.val < a.val := less
    exact (Nat.max_eq_left (Nat.le_of_not_lt this)).symm

theorem opening {b : conn.Conn Bf Rn} {seqWire : U32} {window : U16} {ack scaled : U64}
    (clock : U64) (mask : ColdMaskSound b) (low : b.recv.next.val < seq.LIMIT.val)
    (at_ : seq.wire b.recv.next = ok seqWire)
    (shifted : core.convert.num.FromU64U16.from window <<< b.agreed.send_shift = ok scaled) :
    ∃ x, TcpEffect.PredictedOpened mem { b with now := rowTime b clock } seqWire window ack x ∧
      Opened b ack clock scaled x := by
  by_cases due : SynDue b
  · have lifted := lift_next low at_
    have again : (if scaled > (if scaled > b.send.max_window then scaled else b.send.max_window)
        then scaled else (if scaled > b.send.max_window then scaled else b.send.max_window)).val =
        Nat.max b.send.max_window.val scaled.val := by
      rw [raised_val, raised_val]
      exact Nat.max_eq_left (Nat.le_max_right _ _)
    by_cases received : b.state = .SynReceived
    · by_cases open_ : b.send.fin = .None
      · obtain ⟨m, refresh⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM
          { b with
            now := rowTime b clock
            incarnation.state := .Established
            incarnation.send := TcpEffect.ackOfSynSend b.incarnation.send scaled b.recv.next ack
            changed := true }
        refine ⟨_, .ackOfSyn due ((TcpEffect.ack_of_syn_effect bR bM eR eM _ _ _ _ _).mpr
          (.established received open_ shifted lifted refresh)), ⟨⟨_, _, _, _, rfl⟩, ?_, rfl, rfl,
          rfl, rfl, rfl, TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_sound _ _ _ _ _ _ refresh,
          fun _ => ⟨rfl, rfl, rfl⟩, fun no => absurd due no, again⟩⟩
        simp only [openedState, received, open_]
      · obtain ⟨m, refresh⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM
          { b with
            now := rowTime b clock
            incarnation.state := .FinWait1
            incarnation.send := TcpEffect.ackOfSynSend b.incarnation.send scaled b.recv.next ack
            changed := true }
        refine ⟨_, .ackOfSyn due ((TcpEffect.ack_of_syn_effect bR bM eR eM _ _ _ _ _).mpr
          (.finWait1 received open_ shifted lifted refresh)), ⟨⟨_, _, _, _, rfl⟩, ?_, rfl, rfl,
          rfl, rfl, rfl, TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_sound _ _ _ _ _ _ refresh,
          fun _ => ⟨rfl, rfl, rfl⟩, fun no => absurd due no, again⟩⟩
        cases fin : b.send.fin with
        | None => exact absurd fin open_
        | Queued | Sent _ => simp only [openedState, received, fin]
    · obtain ⟨m, refresh⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM
        { b with
          now := rowTime b clock
          incarnation.send := TcpEffect.ackOfSynSend b.incarnation.send scaled b.recv.next ack }
      refine ⟨_, .ackOfSyn due ((TcpEffect.ack_of_syn_effect bR bM eR eM _ _ _ _ _).mpr
        (.other received shifted lifted refresh)), ⟨⟨_, _, _, _, rfl⟩, ?_, rfl, rfl,
        rfl, rfl, rfl, TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_sound _ _ _ _ _ _ refresh,
        fun _ => ⟨rfl, rfl, rfl⟩, fun no => absurd due no, again⟩⟩
      change b.state = _
      unfold openedState
      split
      · exact absurd ‹_› received
      · rfl
  · refine ⟨_, .kept due, ⟨⟨_, _, _, _, rfl⟩, ?_, rfl, rfl, rfl, rfl, rfl, mask,
      fun yes => absurd yes due, fun _ => ⟨rfl, rfl, rfl⟩, raised_val _ _⟩⟩
    change b.state = _
    unfold openedState
    split
    · exact absurd (Or.inl ‹_›) due
    · rfl

end TcpLayerPureAck.RowStepsParts

#print axioms TcpLayerPureAck.RowStepsParts.advance_tail
#print axioms TcpLayerPureAck.RowStepsParts.congestion_keeps
#print axioms TcpLayerPureAck.RowStepsParts.opening
