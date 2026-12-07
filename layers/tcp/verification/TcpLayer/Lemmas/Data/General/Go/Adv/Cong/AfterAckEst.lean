import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.Cong.EpisodeSpanOfSavedFlight
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Arrive.ObserveRtt
import TcpLayer.Effect.Arrive.SampleFromAck
import TcpLayer.Effect.Congestion.OpenAck
import TcpLayer.Effect.Congestion.NewAck
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Congestion.HystartOn
import TcpLayer.Lemmas.Congestion.HyStartOnly

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvCong

open TcpLayerArrive (ok_inj bind_ok_inv)

/-! # The congestion state an advancing ACK leaves (`TcpLayerTopDataGeneralGoAdvCong`)

The ACK check of the advancing slice (`arrive_ack_with`, SND.UNA < `ack` ≤
SND.MAX) moves the congestion state through `advance_una_inner`. Outside fast
recovery, with Reno, with ECN off and no previous loss window, both of its
paths (the hot one through `congestion.open_ack`, and the cold one through
`advance_una_cold` and `congestion.new_ack`, which is `open_ack` outside fast
recovery) leave the congestion state `congestion.open_ack` gives
(RFC 5681 section 3.1), and the cold send state as it was.

* `OpenAck`, `open_ack_step`: what `congestion.open_ack` leaves: the
  duplicate count cleared, recovery off, ssthresh, SMSS and `recover` kept,
  cwnd grown by at most SMSS and not below the smaller of cwnd and the largest
  window, and `round_end` kept (cwnd kept too in
  congestion avoidance) or moved to SND.NXT once SND.UNA passed it.
* `advance_una_inner_open`: the readback of `advance_una_inner` on that
  slice.
* `adv_open_congestion`: the readback through `arrive_ack_with`.
-/

/-! ## `congestion.open_ack` -/

/-- What `congestion.open_ack` leaves of the congestion state `od` for an ACK
that moves SND.UNA from `una`, with SND.NXT at `next`. -/
def OpenAck (od nw : congestion.Congestion) (una next : Nat) : Prop :=
  nw = { od with
    cwnd := nw.cwnd
    ssthresh := nw.ssthresh
    duplicate_acks := 0#u64
    recovery := .None
    round_end := nw.round_end
    hystart := nw.hystart } ∧
  nw.ssthresh.val ≤ od.ssthresh.val ∧
  min od.cwnd.val 1073725440 ≤ nw.cwnd.val ∧ nw.cwnd.val ≤ od.cwnd.val + od.mss.val ∧
  ((nw.round_end = od.round_end ∧ (od.ssthresh.val ≤ od.cwnd.val → nw.cwnd = od.cwnd)) ∨
    (nw.round_end.val = next ∧ od.round_end.val ≤ una))

/-- The shape of the congestion record an advancing ACK outside fast recovery leaves of the row's
state `od`: SMSS kept, ssthresh not raised, cwnd at most one SMSS above the old, and either
`round_end` kept with no growth in congestion avoidance, `round_end` moved to SND.NXT with cwnd
not raised (the ECN-Echo cut of `handle_ece`, RFC 3168 section 6.1.2, before
`advance_una_inner`), or `round_end` moved to SND.NXT past SND.UNA (`congestion.open_ack`). -/
def AdvShape (od nw : congestion.Congestion) (una next : Nat) : Prop :=
  nw.mss = od.mss ∧ nw.ssthresh.val ≤ od.ssthresh.val ∧ nw.cwnd.val ≤ od.cwnd.val + od.mss.val ∧
  ((nw.round_end = od.round_end ∧ (od.ssthresh.val ≤ od.cwnd.val → nw.cwnd.val ≤ od.cwnd.val)) ∨
    (nw.round_end.val = next ∧ nw.cwnd.val ≤ od.cwnd.val) ∨
    (nw.round_end.val = next ∧ od.round_end.val ≤ una))

theorem OpenAck.toShape {od nw : congestion.Congestion} {una next : Nat}
    (h : OpenAck od nw una next) : AdvShape od nw una next := by
  obtain ⟨heq, hss, -, hgrow, hround⟩ := h
  refine ⟨by rw [heq], hss, hgrow, ?_⟩
  rcases hround with ⟨hre, hca⟩ | hmv
  · exact Or.inl ⟨hre, fun h => Nat.le_of_eq (congrArg UScalar.val (hca h))⟩
  · exact Or.inr (Or.inr hmv)

theorem open_ack_step {c c' : congestion.Congestion} {bytes una next : U64}
    (h : congestion.open_ack c bytes una next = ok c') : OpenAck c c' una.val next.val := by
  rw [TcpEffect.Congestion.open_ack_eq] at h
  obtain rfl := ok_inj h
  have grownVal := TcpEffect.Congestion.grown_val c
  have stepLe := TcpEffect.Congestion.slowStartStep_le c bytes
  have lesserVal := TcpEffect.lesser_val bytes c.mss
  have fr := TcpEffect.Congestion.openAcked_frame c bytes una next
  have hss : (TcpEffect.Congestion.openAcked c bytes una next).ssthresh = c.ssthresh := by rw [fr]
  have hhy : (TcpEffect.Congestion.openAcked c bytes una next).hystart = c.hystart := by rw [fr]
  refine ⟨by rw [hss, hhy]; exact fr, by rw [hss], ?_⟩
  unfold TcpEffect.Congestion.openAcked
  split
  · exact ⟨Nat.min_le_left _ _, Nat.le_add_right _ _, Or.inl ⟨rfl, fun _ => rfl⟩⟩
  · split
    · rename_i hss
      have hss' : c.cwnd.val < c.ssthresh.val := hss
      dsimp only
      rw [grownVal]
      exact ⟨by omega, by omega, Or.inl ⟨rfl, fun h => absurd h (by omega)⟩⟩
    · split
      · exact ⟨Nat.min_le_left _ _, Nat.le_add_right _ _, Or.inl ⟨rfl, fun _ => rfl⟩⟩
      · rename_i hrd
        have hrd' : ¬ una.val < c.round_end.val := hrd
        dsimp only
        rw [grownVal, lesserVal]
        exact ⟨by omega, by omega, Or.inr ⟨rfl, by omega⟩⟩

#print axioms open_ack_step

section Inner

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

/-! ## `advance_una_inner` outside fast recovery, with Reno -/

/-- The congestion state, the cold send state, the ECN state and the pre-entry congestion
record (`recovery_exit`) and the settings of `d` are those of `x`. -/
def CcKeep (x d : conn.Conn B E) : Prop :=
  d.congestion = x.congestion ∧ d.send_cold = x.send_cold ∧ d.ecn = x.ecn ∧
    d.recovery_exit = x.recovery_exit ∧ d.settings = x.settings

theorem CcKeep.refl (x : conn.Conn B E) : CcKeep x x := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem CcKeep.trans {x y z : conn.Conn B E} (h1 : CcKeep x y) (h2 : CcKeep y z) : CcKeep x z :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem set_retransmit_cc {x d : conn.Conn B E} {t : U64}
    (h : conn.Conn.set_retransmit iR iM eR eM x t = ok d) : CcKeep x d := by
  obtain ⟨tm, hrun, -⟩ := TcpLayerTopDataArriveAck.conn_set_retransmit_spec iR iM eR eM x t
  rw [hrun] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem refresh_cold_mask_cc {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : CcKeep x d := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sample_from_ack_cc {x d : conn.Conn B E} {stamps : Option (U32 × U32)} {ack : U64}
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) :
    (∃ r, d.congestion = TcpEffect.hyAcked x.congestion ack x.send.max r) ∧
      d.send_cold = x.send_cold ∧ d.ecn = x.ecn ∧ d.recovery_exit = x.recovery_exit ∧
      d.settings = x.settings ∧ d.send = x.send := by
  obtain ⟨r, hr⟩ := TcpEffect.sample_from_ack_congestion iR iM eR eM x d stamps ack h
  obtain ⟨_, _, _, hd⟩ := TcpEffect.sample_from_ack_changes iR iM eR eM x d stamps ack h
  refine ⟨⟨r, hr⟩, ?_⟩
  rw [hd]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### What HyStart++ keeps of the congestion state an ACK's sample leaves -/

theorem hyAcked_cwnd (c : congestion.Congestion) (ack next : U64) (r : Option U64) :
    (TcpEffect.hyAcked c ack next r).cwnd = c.cwnd := by
  rw [TcpLayerCongestionHyStartOnly.hyAcked c ack next r]

theorem hyAcked_mss (c : congestion.Congestion) (ack next : U64) (r : Option U64) :
    (TcpEffect.hyAcked c ack next r).mss = c.mss := by
  rw [TcpLayerCongestionHyStartOnly.hyAcked c ack next r]

theorem hyAcked_recovery (c : congestion.Congestion) (ack next : U64) (r : Option U64) :
    (TcpEffect.hyAcked c ack next r).recovery = c.recovery := by
  rw [TcpLayerCongestionHyStartOnly.hyAcked c ack next r]

theorem hyAcked_round_end (c : congestion.Congestion) (ack next : U64) (r : Option U64) :
    (TcpEffect.hyAcked c ack next r).round_end = c.round_end := by
  rw [TcpLayerCongestionHyStartOnly.hyAcked c ack next r]

/-- HyStart++ never raises ssthresh. -/
theorem hyAcked_ssthresh_le (c : congestion.Congestion) (ack next : U64) (r : Option U64) :
    (TcpEffect.hyAcked c ack next r).ssthresh.val ≤ c.ssthresh.val := by
  rcases (TcpEffect.hyAcked_frame c ack next r).2 with same | ⟨lowered, on⟩
  · rw [same]
  · rw [lowered]
    exact Nat.le_of_lt ((TcpEffect.Congestion.hyStartOn_true c).mp on).2.2

/-- Outside slow start (`ssthresh ≤ cwnd`), HyStart++ is off and `hyAcked` changes nothing. -/
theorem hyAcked_of_le (c : congestion.Congestion) (ack next : U64) (r : Option U64)
    (hle : c.ssthresh.val ≤ c.cwnd.val) :
    TcpEffect.hyAcked c ack next r = c := by
  have off : TcpEffect.Congestion.hyStartOn c = false := by
    cases h : TcpEffect.Congestion.hyStartOn c
    · rfl
    · have hlt := ((TcpEffect.Congestion.hyStartOn_true c).mp h).2.2
      omega
  exact TcpEffect.hyAcked_of_off c ack next r off

/-- `open_ack` after `sample_from_ack`'s HyStart++ step still satisfies `OpenAck`
against the pre-sample congestion state. -/
theorem open_ack_hyAcked_step {c c' : congestion.Congestion} {ack bytes una next : U64}
    {r : Option U64}
    (h : congestion.open_ack (TcpEffect.hyAcked c ack next r) bytes una next = ok c') :
    OpenAck c c' una.val next.val := by
  obtain ⟨heq, hss, hcwge, hgrow, hround⟩ := open_ack_step h
  have hfr := (TcpEffect.hyAcked_frame c ack next r).1
  have hle := hyAcked_ssthresh_le c ack next r
  have hcw := hyAcked_cwnd c ack next r
  have hms := hyAcked_mss c ack next r
  have hre := hyAcked_round_end c ack next r
  refine ⟨?_, hss.trans hle, by rwa [← hcw], by rwa [← hcw, ← hms], ?_⟩
  · calc c' = { TcpEffect.hyAcked c ack next r with
            cwnd := c'.cwnd, ssthresh := c'.ssthresh, duplicate_acks := 0#u64,
            recovery := .None, round_end := c'.round_end, hystart := c'.hystart } := heq
      _ = { c with
            cwnd := c'.cwnd, ssthresh := c'.ssthresh, duplicate_acks := 0#u64,
            recovery := .None, round_end := c'.round_end, hystart := c'.hystart } := by
          conv_lhs => rw [hfr]
  · rcases hround with ⟨hr, hca⟩ | ⟨hr, hle'⟩
    · left
      refine ⟨hr.trans hre, fun hge => ?_⟩
      have hge' : (TcpEffect.hyAcked c ack next r).ssthresh.val ≤
          (TcpEffect.hyAcked c ack next r).cwnd.val := by rw [hcw]; exact hle.trans hge
      exact (hca hge').trans hcw
    · right
      exact ⟨hr, by rwa [← hre]⟩

/-- `advance_una_cold` without ECN-Echo, outside fast recovery, with Reno and
no previous loss window: the congestion state `congestion.new_ack` gives
(`open_ack` outside fast recovery), and the cold send state's loss fields
kept. -/
theorem advance_una_cold_open {x d : conn.Conn B E} {una ack acked : U64}
    {stamps : Option (U32 × U32)}
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps false = ok d)
    (hreno : x.settings.algorithm = .Reno) (hnf : x.congestion.recovery ≠ .Fast)
    (hprev : x.send_cold.prev_loss_end = 0#u64) :
    ∃ r cg, congestion.open_ack (TcpEffect.hyAcked x.congestion ack x.send.max r) acked una
        x.send.max = ok cg ∧
      d.congestion = cg ∧ ColdKeep x d ∧ d.ecn = x.ecn := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have clearFrame : cleared.congestion = x.congestion ∧ cleared.send = x.send ∧
      cleared.settings = x.settings ∧ ColdKeep x cleared ∧ cleared.ecn = x.ecn := by
    rewrite [conn.Conn.clear_limited_transmit_eq] at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun] <;>
      exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨clearCong, clearSend, clearSettings, clearCold, clearEcn⟩ := clearFrame
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨tws, b1⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  obtain ⟨⟨sampled, sampledCong⟩, sampledCold, sampledEcn, -, sampledSettings, sampledSend⟩ :=
    sample_from_ack_cc hx1
  have cong : x1.congestion = TcpEffect.hyAcked x.congestion ack x.send.max sampled := by
    rw [sampledCong]
    show TcpEffect.hyAcked cleared.congestion ack cleared.send.max sampled = _
    rw [clearCong, clearSend]
  have send : x1.send = x.send := sampledSend.trans clearSend
  have settings : x1.settings = x.settings := sampledSettings.trans clearSettings
  have ecn : x1.ecn = x.ecn := sampledEcn.trans clearEcn
  have cold : ColdKeep x x1 := by
    unfold ColdKeep
    rw [sampledCold]
    exact clearCold
  have hrecH := hyAcked_recovery x.congestion ack x.send.max sampled
  have hrec1 : x1.congestion.recovery = x.congestion.recovery :=
    (congrArg congestion.Congestion.recovery cong).trans hrecH
  obtain ⟨⟨r1, wf⟩, hr1, h⟩ := bind_ok_inv h
  have hwf : wf = false ∧ r1 = x1.congestion.recovery := by
    revert hr1
    cases hk : x1.congestion.recovery <;> intro hr1
    · exact ⟨(Prod.mk.inj (ok_inj hr1)).2.symm, (Prod.mk.inj (ok_inj hr1)).1.symm⟩
    · rw [hrec1] at hk; exact absurd hk hnf
    · exact ⟨(Prod.mk.inj (ok_inj hr1)).2.symm, (Prod.mk.inj (ok_inj hr1)).1.symm⟩
  obtain ⟨rfl, rfl⟩ := hwf
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨x3, hx3, h⟩ := bind_ok_inv h
  have hcc1 : x1.settings.algorithm = .Reno := by rw [settings]; exact hreno
  rw [hcc1] at hx3
  simp only at hx3
  obtain ⟨y3, hy3, hx3⟩ := bind_ok_inv hx3
  have hx3e : x3 = y3 := (ok_inj hx3).symm
  obtain ⟨cg, hcg, hy3⟩ := bind_ok_inv hy3
  rw [hx3e, ← ok_inj hy3] at h
  -- the previous loss window stays empty
  have hpl : x1.send_cold.prev_loss_end = 0#u64 := cold.2.2.2.2.2.trans hprev
  simp only [hpl, bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok] at h
  have hd := refresh_cold_mask_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
  refine ⟨sampled, cg, ?_, ?_, ?_, hd.2.2.1.trans ecn⟩
  · change congestion.new_ack x1.congestion acked una ack x1.send.max = ok cg at hcg
    rw [cong, send] at hcg
    rw [TcpEffect.Congestion.new_ack_open_eq _ _ _ _ _ (by rw [hrecH]; exact hnf)] at hcg
    exact hcg
  · rw [hd.1]
  · unfold ColdKeep
    rw [hd.2.1]
    simp only
    obtain ⟨flight, budget, last, lastAt, start, _⟩ := cold
    exact ⟨flight, budget, last, lastAt, start, hprev.symm⟩

#print axioms advance_una_cold_open

/-! ## The ACK check of the advancing slice -/

theorem update_window_scaled_cc {x d : conn.Conn B E} {p a w : U64}
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) : CcKeep x d := by
  unfold arrive.Conn.update_window_scaled at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-! ### CUBIC's state kept (`CcKeep` leaves out `cc`) -/

theorem set_retransmit_cubic {x d : conn.Conn B E} {t : U64}
    (h : conn.Conn.set_retransmit iR iM eR eM x t = ok d) : d.cc = x.cc := by
  obtain ⟨tm, hrun, -⟩ := TcpLayerTopDataArriveAck.conn_set_retransmit_spec iR iM eR eM x t
  rw [hrun] at h
  rw [← ok_inj h]

theorem refresh_cold_mask_cubic {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : d.cc = x.cc := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  rfl

theorem sample_from_ack_cubic {x d : conn.Conn B E} {stamps : Option (U32 × U32)} {ack : U64}
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) : d.cc = x.cc := by
  obtain ⟨_, _, _, hd⟩ := TcpEffect.sample_from_ack_changes iR iM eR eM x d stamps ack h
  rw [hd]

theorem update_window_scaled_cubic {x d : conn.Conn B E} {p a w : U64}
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) : d.cc = x.cc := by
  unfold arrive.Conn.update_window_scaled at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  split at h <;> (rw [← ok_inj h])

theorem after_ack_est {x d : conn.Conn B E} {st : arrive.Step}
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (st, d)) (hst : x.state = .Established) :
    d = x := by
  obtain ⟨st', d', hrun, hnot, hfa⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [hrun] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  by_cases hf : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨-, -, -, other⟩ := hfa hf
    exact (other (by change x.state ≠ _; rw [hst]; intro h; cases h)
      (by change x.state ≠ _; rw [hst]; intro h; cases h)
      (by change x.state ≠ _; rw [hst]; intro h; cases h)).2
  · exact (hnot hf).2

end Inner

section Record

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataProcBurst (optEntry)

/-! ## The congestion record of an advancing ACK outside fast recovery -/

/-- The receive's own entries before its congestion record: an RTT sample and
an urgent report. -/
def headEs {M : Type} (t : Nat) (optRtt optUrg : Option Nat) : List (Entry M) :=
  optEntry optRtt (Entry.rtt t) ++ optEntry optUrg (fun n => Entry.report t (.urgent n))

theorem headEs_react {M : Type} (t : Nat) (optRtt optUrg : Option Nat) :
    ∀ e ∈ (headEs t optRtt optUrg : List (Entry M)), e.isReaction = true := by
  intro e he
  simp only [headEs, List.mem_append] at he
  rcases he with he | he
  · cases optRtt with
    | none => simp [optEntry] at he
    | some r => simp only [optEntry, List.mem_singleton] at he; rw [he]; rfl
  · cases optUrg with
    | none => simp [optEntry] at he
    | some n => simp only [optEntry, List.mem_singleton] at he; rw [he]; rfl

theorem headEs_noCong {M : Type} (t : Nat) (optRtt optUrg : Option Nat) :
    (headEs t optRtt optUrg : List (Entry M)).any Entry.isCongestion = false := by
  simp only [headEs, List.any_append]
  cases optRtt <;> cases optUrg <;> rfl

theorem congestionNow_append_noCong {M : Type} (tr es : List (Entry M))
    (hes : ∀ e ∈ es, ∀ t c, e ≠ .congestion t c)
    (hesr : ∀ e ∈ es, ∀ t c, e ≠ .idleRestart t c) :
    congestionNow (tr ++ es) = congestionNow tr := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton es e ih =>
    rw [← List.append_assoc, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
      (hes e (List.mem_append_right _ (List.mem_singleton_self e)))
      (hesr e (List.mem_append_right _ (List.mem_singleton_self e)))]
    exact ih (fun e' he' => hes e' (List.mem_append_left _ he'))
      (fun e' he' => hesr e' (List.mem_append_left _ he'))

theorem congestionNow_head {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) (t : Nat)
    (optRtt optUrg : Option Nat) :
    congestionNow (tr ++ Entry.received x m :: headEs t optRtt optUrg) = congestionNow tr := by
  rw [show tr ++ Entry.received x m :: headEs t optRtt optUrg =
    (tr ++ [Entry.received x m]) ++ headEs t optRtt optUrg by simp,
    congestionNow_append_noCong, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong]
  all_goals first
    | (intro t c h; cases h; done)
    | (intro e he t' c h
       subst h
       have := headEs_noCong (M := M) t optRtt optUrg
       rw [List.any_eq_false] at this
       exact absurd rfl (this _ he))
    | (intro e he t' c h
       subst h
       simp only [headEs, List.mem_append] at he
       rcases he with he | he
       · cases optRtt <;> simp [optEntry] at he
       · cases optUrg <;> simp [optEntry] at he)

end Record

section CaAcked

open TcpProtoSpec

/-! ## The congestion-avoidance budget of the segments an advancing ACK acknowledges -/

theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- A sum over the entries after send `i` grows when each term does; the
two filters agree below the log's length. -/
theorem sum_filter_le (L i : Nat) (F G : Nat → Nat) (h : ∀ k, F k ≤ G k) :
    (((List.range L).filter (fun k => decide (i < k))).map F).sum ≤
      (((List.range L).filter (fun k => decide (i < k ∧ k ≤ L - 1))).map G).sum := by
  have hfil : (List.range L).filter (fun k => decide (i < k)) =
      (List.range L).filter (fun k => decide (i < k ∧ k ≤ L - 1)) := by
    apply List.filter_congr
    intro k hk
    rw [List.mem_range] at hk
    simp only [decide_eq_decide]
    omega
  rw [hfil]
  exact sum_map_le _ F G (fun k _ => h k)

end CaAcked

section CongSync

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep sum_range_add foldl_max_range_add
  get_at_arrival get_after_arrival take_after_arrival index_split)

/-! ## `cong_sync` after an advancing ACK outside fast recovery -/

/-- The entries a receive makes beside its records: an RTT sample, a report, a
congestion record, `cwndReduced`. -/
def Neutral {M : Type} (e : Entry M) : Prop :=
  (∃ t r, e = .rtt t r) ∨ (∃ t c, e = .congestion t c) ∨
    (∃ t rep, e = .report t rep) ∨ (∃ t, e = .wire (.cwndReduced t))

theorem dupAcks_append_neutral {M : Type} (a : Agreed) (tr rs : List (Entry M))
    (hrs : ∀ e ∈ rs, Neutral e) : dupAcks a (tr ++ rs) = dupAcks a tr := by
  induction rs generalizing tr with
  | nil => rw [List.append_nil]
  | cons e rs ih =>
    rw [show tr ++ e :: rs = (tr ++ [e]) ++ rs by simp,
      ih (tr ++ [e]) (fun e' he' => hrs e' (List.mem_cons_of_mem _ he'))]
    exact TcpLayerTopCloseArriveOpenFinRfc.dupAcks_snoc_reaction a tr e (hrs e List.mem_cons_self)

theorem lossEpisode_append_neutral {M : Type} (a : Agreed) (tr rs : List (Entry M))
    (hrs : ∀ e ∈ rs, Neutral e) : lossEpisode a (tr ++ rs) = lossEpisode a tr := by
  induction rs generalizing tr with
  | nil => rw [List.append_nil]
  | cons e rs ih =>
    rw [show tr ++ e :: rs = (tr ++ [e]) ++ rs by simp,
      ih (tr ++ [e]) (fun e' he' => hrs e' (List.mem_cons_of_mem _ he'))]
    exact TcpLayerTopCloseArriveOpenFinRfc.lossEpisode_snoc_reaction a tr e
      (hrs e List.mem_cons_self)

theorem rtoRecoveryPoint_append_neutral {M : Type} (a : Agreed) (tr rs : List (Entry M))
    (hrs : ∀ e ∈ rs, Neutral e) : rtoRecoveryPoint a (tr ++ rs) = rtoRecoveryPoint a tr := by
  induction rs generalizing tr with
  | nil => rw [List.append_nil]
  | cons e rs ih =>
    rw [show tr ++ e :: rs = (tr ++ [e]) ++ rs by simp,
      ih (tr ++ [e]) (fun e' he' => hrs e' (List.mem_cons_of_mem _ he'))]
    unfold rtoRecoveryPoint
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases hrs e List.mem_cons_self with ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, rfl⟩ <;>
      rfl

/-- Entries a receive makes before its congestion record (an RTT sample, a
report) and the record itself. -/
def Quiet3 {M : Type} (e : Entry M) : Prop :=
  (∃ t r, e = .rtt t r) ∨ (∃ t rep, e = .report t rep) ∨ (∃ t c, e = .congestion t c)

theorem Quiet3.neutral {M : Type} {e : Entry M} (h : Quiet3 e) : Neutral e := by
  rcases h with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩
  · exact Or.inl ⟨t, r, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨t, rep, rfl⟩))
  · exact Or.inr (Or.inl ⟨t, c, rfl⟩)

theorem headEs_quiet3 {M : Type} (t : Nat) (optRtt optUrg : Option Nat) :
    ∀ e ∈ (headEs t optRtt optUrg : List (Entry M)), Quiet3 e ∧ ∀ t c, e ≠ .congestion t c := by
  intro e he
  simp only [headEs, List.mem_append] at he
  rcases he with he | he
  · cases optRtt with
    | none => simp [optEntry] at he
    | some r =>
      simp only [optEntry, List.mem_singleton] at he
      subst he; exact ⟨Or.inl ⟨t, r, rfl⟩, fun _ _ h => by cases h⟩
  · cases optUrg with
    | none => simp [optEntry] at he
    | some n =>
      simp only [optEntry, List.mem_singleton] at he
      subst he; exact ⟨Or.inr (Or.inl ⟨t, _, rfl⟩), fun _ _ h => by cases h⟩

/-- An RTT sample and a report keep fast recovery as it was. -/
theorem inRecovery_append_headEs {M : Type} (a : Agreed) (tr rs : List (Entry M))
    (hrs : ∀ e ∈ rs, Quiet3 e ∧ ∀ t c, e ≠ .congestion t c) :
    inRecovery a (tr ++ rs) = inRecovery a tr := by
  induction rs generalizing tr with
  | nil => rw [List.append_nil]
  | cons e rs ih =>
    rw [show tr ++ e :: rs = (tr ++ [e]) ++ rs by simp,
      ih (tr ++ [e]) (fun e' he' => hrs e' (List.mem_cons_of_mem _ he'))]
    obtain ⟨hq, hnc⟩ := hrs e List.mem_cons_self
    rcases hq with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩
    · exact TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_nonCong_reaction a tr _
        (Or.inl ⟨t, r, rfl⟩)
    · exact TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_nonCong_reaction a tr _
        (Or.inr (Or.inl ⟨t, rep, rfl⟩))
    · exact absurd rfl (hnc t c)

theorem lastCall_append_noUser {M α : Type} (tr es : List (Entry M)) (f : UserCall → Option α)
    (hes : ∀ e ∈ es, ∀ t c, e ≠ .user t c) : lastCall (tr ++ es) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append, List.filterMap_eq_nil_iff.mpr ?_,
    List.nil_append]
  intro e he
  have hne := hes e (List.mem_reverse.mp he)
  cases e <;> first | rfl | exact absurd rfl (hne _ _)

theorem foldl_max_ge_mem (l : List Nat) (a v : Nat) (h : v ∈ l) : v ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases h
  | cons y l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have : ∀ (l : List Nat) (b : Nat), b ≤ l.foldl max b := by
        intro l; induction l with
        | nil => intro b; exact Nat.le_refl _
        | cons z l ih' => intro b; exact Nat.le_trans (Nat.le_max_left b z) (ih' (max b z))
      exact Nat.le_trans (Nat.le_max_right a v) (this l (max a v))
    · exact ih (max a y) h

/-- `rowAvoidanceHistory` for one segment across a receive, its reactions and a
final congestion record at index `L0`: the sum over the new log is the old sum
(the entries before `n` are the old log's, those from `n` to `L0` add nothing)
plus the record's term. Either `round_end` is kept and the record adds nothing,
or the old sum was already zero (the segment is past the old `round_end`) and
the record's term is at most the new largest SMSS. -/
theorem avoid_tail (n L0 L i y re re' Mx Mx' : Nat) (F G : Nat → Nat) (hL : L = L0 + 1)
    (hi : i < n) (hn : n ≤ L0)
    (hFG : ∀ k < n, F k = G k) (hz : ∀ k, n ≤ k → k < L0 → F k = 0)
    (old : (re ≤ y → (((List.range n).filter (fun k => decide (i < k ∧ k ≤ n - 1))).map G).sum = 0) ∧
      (y < re → (((List.range n).filter (fun k => decide (i < k ∧ k ≤ n - 1))).map G).sum ≤ Mx))
    (hM : Mx ≤ Mx')
    (hcase : (re' = re ∧ F L0 = 0) ∨ (re ≤ y ∧ y < re' ∧ F L0 ≤ Mx') ∨ (y < re' ∧ F L0 = 0)) :
    (re' ≤ y → (((List.range L).filter (fun k => decide (i < k ∧ k ≤ L - 1))).map F).sum = 0) ∧
      (y < re' → (((List.range L).filter (fun k => decide (i < k ∧ k ≤ L - 1))).map F).sum ≤
        Mx') := by
  subst hL
  obtain ⟨m, rfl⟩ : ∃ m, L0 = n + m := ⟨L0 - n, by omega⟩
  have hsplit : (((List.range (n + m + 1)).filter
      (fun k => decide (i < k ∧ k ≤ n + m + 1 - 1))).map F).sum =
      (((List.range n).filter (fun k => decide (i < k ∧ k ≤ n - 1))).map G).sum + F (n + m) := by
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
    have hlast : ([n + m].filter (fun k => decide (i < k ∧ k ≤ n + m + 1 - 1))) = [n + m] := by
      rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega), List.filter_nil]
    rw [hlast, List.map_singleton, List.sum_singleton]
    congr 1
    exact sum_range_add n m _ _ F G (fun k hk => by simp only [decide_eq_decide]; omega) hFG
      (fun k h1 h2 => hz k h1 h2)
  rw [hsplit]
  obtain ⟨o1, o2⟩ := old
  rcases hcase with ⟨hre, hF⟩ | ⟨h1, h2, hF⟩ | ⟨h1, hF⟩
  · rw [hF, Nat.add_zero, hre]
    refine ⟨o1, fun h => Nat.le_trans (o2 h) hM⟩
  · rw [o1 h1, Nat.zero_add]
    exact ⟨fun h => absurd h (by omega), fun _ => hF⟩
  · rw [hF, Nat.add_zero]
    refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
    by_cases hr : re ≤ y
    · rw [o1 hr]; exact Nat.zero_le _
    · exact Nat.le_trans (o2 (by omega)) hM

theorem maxSmss_append_le {M : Type} (tr es : List (Entry M)) (i : Nat) :
    maxSmssInRange tr i (tr.length - 1) ≤ maxSmssInRange (tr ++ es) i ((tr ++ es).length - 1) := by
  unfold maxSmssInRange
  rw [List.length_append]
  exact foldl_max_range_add tr.length es.length _ _ _ _
    (fun k hk => by simp only [decide_eq_decide]; omega)
    (fun k hk => by rw [List.getElem?_append_left hk])

theorem smss_le_maxSmss_last {M : Type} (tr : List (Entry M)) (t : Nat) (cv : CongestionVars)
    (i : Nat) (hi : i < tr.length) :
    cv.smss ≤ maxSmssInRange (tr ++ [Entry.congestion t cv]) i
      ((tr ++ [Entry.congestion t cv]).length - 1) := by
  unfold maxSmssInRange
  apply foldl_max_ge_mem
  rw [List.mem_filterMap]
  refine ⟨tr.length, ?_, ?_⟩
  · rw [List.mem_filter, List.mem_range]
    simp only [List.length_append, List.length_singleton, decide_eq_true_eq]
    omega
  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

theorem takeWhile_length_le {α : Type} (p : α → Bool) (l : List α) (k : Nat) (e : α)
    (h : l[k]? = some e) (hp : p e = false) : (l.takeWhile p).length ≤ k := by
  induction l generalizing k with
  | nil => cases h
  | cons a l ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [List.takeWhile_cons, hp]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      rw [List.takeWhile_cons]
      split
      · simp only [List.length_cons]; exact Nat.succ_le_succ (ih k h)
      · simp

/-- A receive before the last one in `tr ++ .received x m :: rs` ends its
reaction burst at or before the last receive. -/
theorem reactionEnd_le_last {M : Type} (tr rs : List (Entry M)) (x : Rx) (m : RecvMore)
    (j : Nat) (hj : j < tr.length) :
    reactionEnd (tr ++ Entry.received x m :: rs) j ≤ tr.length := by
  unfold reactionEnd
  dsimp only
  have hget : ((tr ++ Entry.received x m :: rs).drop (j + 1))[tr.length - (j + 1)]? =
      some (Entry.received x m) := by
    rw [List.getElem?_drop, show j + 1 + (tr.length - (j + 1)) = tr.length by omega,
      TcpLayerTopDataGeneralGoSameAckCong.get_at_arrival]
  have := takeWhile_length_le Entry.isReaction _ _ _ hget rfl
  omega

end CongSync

/-! ## `ecn_sync` on the advancing slice with ECN off, from the run -/

theorem bool_cases' {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

section ReactionOk

open TcpProtoSpec
open TcpLayerTopDataProcBurst (optEntry ReceiveRttWitness)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem le_of_round_cases {a b S M : Nat} (h : (b ≤ a → S = 0) ∧ (a < b → S ≤ M)) : S ≤ M := by
  by_cases hr : b ≤ a
  · rw [h.1 hr]; exact Nat.zero_le _
  · exact h.2 (by omega)

end ReactionOk
end TcpLayerTopDataGeneralGoAdvCong
