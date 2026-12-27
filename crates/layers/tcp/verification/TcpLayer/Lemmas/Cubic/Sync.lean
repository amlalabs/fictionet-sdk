import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Cubic.CubicDuplicateAckRfc
import TcpLayer.Lemmas.Cubic.CubicNewAckCaBounds
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Congestion.CubicNewAck

/-! # CUBIC's avoidance state against the log (`TcpLayerTopCubicSync`)

RFC 9438 sections 4.2-4.5: on each new ACK in congestion avoidance, CUBIC
raises cwnd by `(target - cwnd) / cwnd` with `target <= 1.5 * cwnd`, or, in the
Reno-friendly region, sets cwnd to `W_est`. The log bounds both through
`cubicCaBounds` (`TcpProtoSpec.Endpoint`). The native avoidance arm of
`congestion::cubic_new_ack` carries `W_est`, its remainder `est_rem` and the
increment remainder `cwnd_cnt` from ACK to ACK; `rowCubicSync`
(`TcpLayerTopInv`) ties them to the log while an epoch is active.

* The native call: `TcpLayerCubic.cubic_new_ack_ca_bounds` (the avoidance arm,
  from `rowCubicSync`'s bounds; its arithmetic is `TcpLayerCubic.ca_inc_le_half`
  and `TcpLayerCubic.est_inc_le_ceil`), `TcpLayerCubic.cubic_new_ack_other_arms`
  (no ACKed octets, application-limited, slow start), `cubic_new_ack_fast_epoch`.
* The log: `cubicCaBounds_snoc_quiet`, `cubicCaBounds_append_quiet`,
  `cubicCaBounds_snoc_received_ca`, `cubicCaBounds_snoc_received_other`,
  `cubicCaBounds_snoc_congestion_ge`, `cubicCaBounds_ack_ge`.
* The bound an avoidance ACK needs: `cubic_hcw_bound`.
* The clause across steps: `rowCubicSync_of_epoch_false`, `rowCubicSync_keep`,
  `rowCubicSync_ca_ack`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopCubicSync

open TcpLayerArrive (ok_inj bind_ok_inv)

/-! ## The native call

`TcpLayerCubic.cubic_new_ack_ca_bounds` (the avoidance arm, from `rowCubicSync`'s
bounds) and `TcpLayerCubic.cubic_new_ack_other_arms` (no ACKed octets,
application-limited, slow start) carry the native arithmetic. -/

/-- In fast recovery `congestion::cubic_new_ack` ends the epoch. -/
theorem cubic_new_ack_fast_epoch (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app : Bool)
    (run : congestion.cubic_new_ack c cb acked ack rtt_ms now app = ok (c', cb'))
    (fast : c.recovery = .Fast) : cb'.epoch_active = false := by
  cases (TcpEffect.Congestion.cubic_new_ack_effect c cb acked ack rtt_ms now app (c', cb')).mp
      run with
  | fast => rfl
  | nothing notFast => exact absurd fast notFast
  | appLimited notFast => exact absurd fast notFast
  | slow notFast => exact absurd fast notFast
  | friendly notFast => exact absurd fast notFast
  | concave notFast => exact absurd fast notFast
  | flat notFast => exact absurd fast notFast

/-! ## The log -/

/-- `cubicCaBounds_snoc_quiet` for a list. -/
theorem cubicCaBounds_append_quiet {M : Type} (a : Agreed) (tr es : List (Entry M))
    (hes : ∀ e ∈ es, (∀ x m, e ≠ .received x m) ∧ (∀ k c, e ≠ .congestion k c) ∧
      (∀ t, e ≠ .timerExpired t)) :
    cubicCaBounds a (tr ++ es) = cubicCaBounds a tr := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton es e ih =>
    have he := hes e (List.mem_append_right _ (List.mem_singleton_self e))
    rw [← List.append_assoc, cubicCaBounds_snoc_quiet a _ e he.1 he.2.1 he.2.2]
    exact ih (fun e' h' => hes e' (List.mem_append_left _ h'))

set_option linter.unusedSimpArgs false in
/-- A received segment that ACKs new data in CUBIC congestion avoidance (outside
recovery and loss episodes, `ssthresh < cwnd`) takes both bounds one step. -/
theorem cubicCaBounds_snoc_received_ca {M : Type} (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore) (pc : CongestionVars)
    (hpc : congestionNow tr = some pc) (hcub : cubicOn tr = true)
    (hnew : acksNew a (proj tr) x = true) (hnorec : inRecovery a tr = false)
    (hnoep : (lossEpisode a tr).1 = none) (hss : pc.ssthresh < pc.cwnd) :
    cubicCaBounds a (tr ++ [.received x m]) =
      (max (max (cubicCaBounds a tr).1 pc.cwnd + (pc.smss + 1) / 2)
          (max (cubicCaBounds a tr).2 pc.cwnd +
            (3 * ((sndState a (proj tr ++ [.received x])).una - (sndState a (proj tr)).una).toNat *
              pc.smss + pc.cwnd - 1) / pc.cwnd),
        max (cubicCaBounds a tr).2 pc.cwnd +
          (3 * ((sndState a (proj tr ++ [.received x])).una - (sndState a (proj tr)).una).toNat *
            pc.smss + pc.cwnd - 1) / pc.cwnd) := by
  unfold cubicCaBounds
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, hpc, hcub, hnew, hnorec, hnoep,
    Option.isNone_none, Bool.not_false, Bool.and_self, Bool.true_and, Bool.and_true,
    decide_eq_true hss, ↓reduceIte]

/-- A received segment outside that case leaves both bounds. -/
theorem cubicCaBounds_snoc_received_other {M : Type} (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore)
    (hnot : ∀ pc, congestionNow tr = some pc →
      (cubicOn tr && acksNew a (proj tr) x && !inRecovery a tr &&
        (lossEpisode a tr).1.isNone && decide (pc.ssthresh < pc.cwnd)) = false) :
    cubicCaBounds a (tr ++ [.received x m]) = cubicCaBounds a tr := by
  unfold cubicCaBounds
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  cases hc : congestionNow tr with
  | none => rfl
  | some pc => simp only [hnot pc hc, Bool.false_eq_true, ↓reduceIte]

/-- A receive never lowers the recorded estimate bound. -/
theorem cubicCaBounds_snoc_received_mono {M : Type} (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore) :
    (cubicCaBounds a tr).2 ≤ (cubicCaBounds a (tr ++ [.received x m])).2 := by
  conv_rhs =>
    unfold cubicCaBounds
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  cases hpc : congestionNow tr with
  | none => exact Nat.le_refl _
  | some pc =>
    cases step : (cubicOn tr && acksNew a (proj tr) x && !inRecovery a tr &&
        (lossEpisode a tr).1.isNone && decide (pc.ssthresh < pc.cwnd))
    · simp only [step, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_refl _
    · simp only [step, ↓reduceIte]
      exact (le_max_left _ _).trans (Nat.le_add_right _ _)

/-- A congestion record that does not lower cwnd leaves both bounds. -/
theorem cubicCaBounds_snoc_congestion_ge {M : Type} (a : Agreed) (tr : List (Entry M))
    (k : Nat) (cv pc : CongestionVars) (hpc : congestionNow tr = some pc)
    (hge : pc.cwnd ≤ cv.cwnd) :
    cubicCaBounds a (tr ++ [.congestion k cv]) = cubicCaBounds a tr := by
  unfold cubicCaBounds
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
  have hn : ¬ cv.cwnd < pc.cwnd := Nat.not_lt.mpr hge
  simp only [List.foldl_cons, List.foldl_nil, hpc, hn, ↓reduceIte]

/-- **The log's bounds after an avoidance ACK** `.received x m` followed by quiet entries
`es`: the `W_est` bound reaches the native bound for any ACKed count `acked` at most the
log's, the cwnd bound reaches `max b.1 cwnd + (SMSS + 1) / 2`, and the `W_est` bound
is at most the cwnd bound. -/
theorem cubicCaBounds_ack_ge (a : Agreed) (tr es : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (pc : CongestionVars) (acked : Nat)
    (hpc : congestionNow tr = some pc) (hcub : cubicOn tr = true)
    (hnew : acksNew a (proj tr) x = true) (hnorec : inRecovery a tr = false)
    (hnoep : (lossEpisode a tr).1 = none) (hss : pc.ssthresh < pc.cwnd)
    (hes : ∀ e ∈ es, (∀ x m, e ≠ .received x m) ∧ (∀ k c, e ≠ .congestion k c) ∧
      (∀ t, e ≠ .timerExpired t))
    (hacked : acked ≤ ((sndState a (proj tr ++ [.received x])).una -
      (sndState a (proj tr)).una).toNat) :
    max (cubicCaBounds a tr).1 pc.cwnd + (pc.smss + 1) / 2 ≤
      (cubicCaBounds a (tr ++ Entry.received x m :: es)).1 ∧
    max (cubicCaBounds a tr).2 pc.cwnd + (3 * acked * pc.smss + pc.cwnd - 1) / pc.cwnd ≤
      (cubicCaBounds a (tr ++ Entry.received x m :: es)).2 ∧
    (cubicCaBounds a (tr ++ Entry.received x m :: es)).2 ≤
      (cubicCaBounds a (tr ++ Entry.received x m :: es)).1 := by
  have hdiv : (3 * acked * pc.smss + pc.cwnd - 1) / pc.cwnd ≤
      (3 * ((sndState a (proj tr ++ [.received x])).una - (sndState a (proj tr)).una).toNat *
        pc.smss + pc.cwnd - 1) / pc.cwnd := by
    apply Nat.div_le_div_right
    have := Nat.mul_le_mul_right pc.smss (Nat.mul_le_mul_left 3 hacked)
    omega
  rw [show tr ++ Entry.received x m :: es = (tr ++ [Entry.received x m]) ++ es by simp,
    cubicCaBounds_append_quiet a _ es hes,
    cubicCaBounds_snoc_received_ca a tr x m pc hpc hcub hnew hnorec hnoep hss]
  dsimp only
  omega

/-! ## The bound an avoidance ACK needs -/

/-- **The cwnd bound of `CongestionStepOk`'s CUBIC branch** (`hcw_bound` of
`TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any`) for the congestion state `cg` and CUBIC
state `cb'` that `congestion::cubic_new_ack` leaves of the row `c` on a new ACK
outside fast recovery, read against the log `tr ++ .received x m :: es` with `es`
quiet entries: `rowCubicSync` gives the native bounds, `cong_sync` the log's
congestion record, and the native ACKed count is at most the log's. -/
theorem cubic_hcw_bound {Bf Rn : Type} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} {cg : congestion.Congestion}
    {cb' : congestion.Cubic} {acked ack rtt_ms now : U64} {app : Bool} {pc : CongestionVars}
    (hcs : rowCubicSync c inc) (hft : HasFourTuple c.state) (hntw : c.state ≠ .TimeWait)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hpc : congestionNow (entries inc.log) = some pc) (hpcw : pc.cwnd = c.congestion.cwnd.val)
    (hpss : pc.ssthresh = c.congestion.ssthresh.val) (hpsm : pc.smss = c.congestion.mss.val)
    (hcub : cubicOn (entries inc.log) = true)
    (hnew : acksNew inc.agreed (proj (entries inc.log)) x = true)
    (hnorec : inRecovery inc.agreed (entries inc.log) = false)
    (hnoep : (lossEpisode inc.agreed (entries inc.log)).1 = none)
    (hes : ∀ e ∈ es, (∀ x m, e ≠ .received x m) ∧ (∀ k c, e ≠ .congestion k c) ∧
      (∀ t, e ≠ .timerExpired t))
    (run : congestion.cubic_new_ack c.congestion c.cc.cubic acked ack rtt_ms now app = ok (cg, cb'))
    (hacked : acked.val ≤ ((sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una -
      (sndState inc.agreed (proj (entries inc.log))).una).toNat) :
    c.congestion.cwnd.val < cg.cwnd.val →
      (cg.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∨
        (c.congestion.ssthresh.val < c.congestion.cwnd.val ∧
          cg.cwnd.val ≤ (cubicCaBounds inc.agreed (entries inc.log ++ Entry.received x m :: es)).2)) ∧
      (c.congestion.ssthresh.val < c.congestion.cwnd.val →
        cg.cwnd.val ≤ (cubicCaBounds inc.agreed (entries inc.log ++ Entry.received x m :: es)).1) := by
  intro hgrow
  obtain ⟨h0, happ, hslow, -, -, -⟩ :=
    TcpLayerCubic.cubic_new_ack_other_arms _ _ _ _ _ _ _ _ _ run hnf
  by_cases hz : acked.val = 0
  · rw [(h0 hz).1] at hgrow
    exact absurd hgrow (Nat.lt_irrefl _)
  have hpos : 0 < acked.val := Nat.pos_of_ne_zero hz
  by_cases hss : c.congestion.cwnd.val ≤ c.congestion.ssthresh.val
  · obtain ⟨hle, -⟩ := hslow hpos hss
    exact ⟨Or.inl hle, fun hlt => absurd hss (by omega)⟩
  have hss' : c.congestion.ssthresh < c.congestion.cwnd := by
    show c.congestion.ssthresh.val < c.congestion.cwnd.val
    omega
  cases app with
  | true =>
    rw [(happ hpos rfl).1] at hgrow
    exact absurd hgrow (Nat.lt_irrefl _)
  | false =>
    obtain ⟨-, hgr, -, -, -, -⟩ := TcpLayerCubic.cubic_new_ack_ca_bounds _ _ _ _ _ _ _ _ run hnf
      hss' hpos (cubicCaBounds inc.agreed (entries inc.log)).2
      (fun hep => by
        obtain ⟨-, -, -, -, h1, h2, h3⟩ := hcs hft hntw hep
        exact ⟨h1, h2, h3⟩)
    obtain ⟨hb1, hb2, hb12⟩ := cubicCaBounds_ack_ge inc.agreed (entries inc.log) es x m pc
      acked.val hpc hcub hnew hnorec hnoep (by omega) hes hacked
    rw [← hpcw, ← hpsm] at hgr
    refine ⟨?_, fun _ => ?_⟩
    · rcases hgr with h1 | h1
      · left
        omega
      · right
        exact ⟨by omega, by omega⟩
    · rcases hgr with h1 | h1
      · omega
      · omega

/-! ## The clause across steps -/

/-- A row with no active epoch meets `rowCubicSync`. -/
theorem rowCubicSync_of_epoch_false {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.cc.cubic.epoch_active = false) : rowCubicSync row inc := by
  intro _ _ hep
  rw [h] at hep
  cases hep

/-- **The keep producer**: a step that keeps CUBIC's epoch, does not lower cwnd, keeps
the controller, ISS and synchronization, does not lower SND.UNA, does not enter fast
recovery while an epoch is active, and does not lower the log's `W_est` bound keeps
`rowCubicSync`. -/
theorem rowCubicSync_keep {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : rowCubicSync row inc) (hcub : TcpLayerCubic.EpochKept row.cc.cubic row'.cc.cubic)
    (hft : HasFourTuple row'.state → HasFourTuple row.state)
    (hntw : row'.state ≠ .TimeWait → row.state ≠ .TimeWait)
    (hkeep : HasFourTuple row.state → row.cc.cubic.epoch_active = true →
      established inc'.agreed inc'.proto = true ∧
      row'.settings.algorithm = row.settings.algorithm ∧
      row'.congestion.recovery ≠ .Fast ∧ row'.send.iss = row.send.iss ∧
      row.send.una.val ≤ row'.send.una.val ∧
      row.congestion.cwnd.val ≤ row'.congestion.cwnd.val ∧
      (cubicCaBounds inc.agreed (entries inc.log)).2 ≤
        (cubicCaBounds inc'.agreed (entries inc'.log)).2) :
    rowCubicSync row' inc' := by
  intro hft' hntw' hep'
  have hft0 := hft hft'
  rw [hcub.epoch_active] at hep'
  rw [hcub.w_est, hcub.est_rem, hcub.cwnd_cnt]
  obtain ⟨_, halg, _, hiss, hw, hr, hn⟩ := h hft0 (hntw hntw') hep'
  obtain ⟨hest', halg', hnf', hiss', huna, hcw, hb⟩ := hkeep hft0 hep'
  refine ⟨hest', halg'.trans halg, hnf', ?_, ?_, ?_, ?_⟩
  · rw [hiss']; omega
  · exact le_trans hw (max_le_max hb hcw)
  · omega
  · omega

/-- **The avoidance-ACK producer** (`arrive.rs` `cubic_new_ack`, avoidance arm): after
the new ACK the row `c'` with `congestion::cubic_new_ack`'s state meets `rowCubicSync`
against a log `inc'` whose `W_est` bound is at least that of `tr ++ .received x m :: es`
(no lowering congestion record, no timer expiry after it). -/
theorem rowCubicSync_ca_ack {Bf Rn : Type} {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {acked ack rtt_ms now : U64} {app : Bool} {pc : CongestionVars}
    (hcs : rowCubicSync c inc) (hft : HasFourTuple c.state) (hntw : c.state ≠ .TimeWait)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hpc : congestionNow (entries inc.log) = some pc) (hpcw : pc.cwnd = c.congestion.cwnd.val)
    (hpss : pc.ssthresh = c.congestion.ssthresh.val) (hpsm : pc.smss = c.congestion.mss.val)
    (hcub : cubicOn (entries inc.log) = true) (halg : c.settings.algorithm = .Cubic)
    (hnew : acksNew inc.agreed (proj (entries inc.log)) x = true)
    (hnorec : inRecovery inc.agreed (entries inc.log) = false)
    (hnoep : (lossEpisode inc.agreed (entries inc.log)).1 = none)
    (hes : ∀ e ∈ es, (∀ x m, e ≠ .received x m) ∧ (∀ k c, e ≠ .congestion k c) ∧
      (∀ t, e ≠ .timerExpired t))
    (run : congestion.cubic_new_ack c.congestion c.cc.cubic acked ack rtt_ms now app =
      ok (c'.congestion, c'.cc.cubic))
    (hacked : acked.val ≤ ((sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una -
      (sndState inc.agreed (proj (entries inc.log))).una).toNat)
    (hagreed : inc'.agreed = inc.agreed)
    (htail : (cubicCaBounds inc.agreed (entries inc.log ++ Entry.received x m :: es)).2 ≤
      (cubicCaBounds inc.agreed (entries inc'.log)).2)
    (hest' : established inc'.agreed inc'.proto = true)
    (halg' : c'.settings.algorithm = c.settings.algorithm)
    (hiss : c'.send.iss = c.send.iss) (huna : c.send.iss.val + 1 < c'.send.una.val) :
    rowCubicSync c' inc' := by
  intro _ _ hep'
  obtain ⟨h0, happ, hslow, -, -, hrec'⟩ :=
    TcpLayerCubic.cubic_new_ack_other_arms _ _ _ _ _ _ _ _ _ run hnf
  have hrecF : c'.congestion.recovery ≠ .Fast := by
    rw [hrec']
    intro h
    cases h
  have hissU : c'.send.iss.val + 1 < c'.send.una.val := by
    rw [hiss]
    exact huna
  have hB1 : (cubicCaBounds inc.agreed (entries inc.log)).2 ≤
      (cubicCaBounds inc.agreed (entries inc.log ++ Entry.received x m :: es)).2 := by
    rw [show entries inc.log ++ Entry.received x m :: es =
        (entries inc.log ++ [Entry.received x m]) ++ es by simp,
      cubicCaBounds_append_quiet _ _ es hes]
    exact cubicCaBounds_snoc_received_mono _ _ _ _
  have htail' : (cubicCaBounds inc.agreed (entries inc.log ++ Entry.received x m :: es)).2 ≤
      (cubicCaBounds inc'.agreed (entries inc'.log)).2 := by
    rw [hagreed]
    exact htail
  have hB' := le_trans hB1 htail'
  by_cases hz : acked.val = 0
  · obtain ⟨hcw, hcb⟩ := h0 hz
    rw [hcb] at hep' ⊢
    rw [hcw]
    obtain ⟨-, -, -, -, hw, hr, hn⟩ := hcs hft hntw hep'
    refine ⟨hest', halg'.trans halg, hrecF, hissU, ?_, hr, hn⟩
    omega
  have hpos : 0 < acked.val := Nat.pos_of_ne_zero hz
  cases app with
  | true =>
    obtain ⟨hcw, kept⟩ := happ hpos rfl
    rw [kept.epoch_active] at hep'
    rw [kept.w_est, kept.est_rem, kept.cwnd_cnt, hcw]
    obtain ⟨-, -, -, -, hw, hr, hn⟩ := hcs hft hntw hep'
    refine ⟨hest', halg'.trans halg, hrecF, hissU, ?_, hr, hn⟩
    omega
  | false =>
    by_cases hss : c.congestion.cwnd.val ≤ c.congestion.ssthresh.val
    · rw [(hslow hpos hss).2 rfl] at hep'
      cases hep'
    have hss' : c.congestion.ssthresh < c.congestion.cwnd := by
      show c.congestion.ssthresh.val < c.congestion.cwnd.val
      omega
    obtain ⟨hge, -, -, hwe, hrem, hcnt⟩ := TcpLayerCubic.cubic_new_ack_ca_bounds _ _ _ _ _ _ _ _
      run hnf hss' hpos (cubicCaBounds inc.agreed (entries inc.log)).2
      (fun hep => by
        obtain ⟨-, -, -, -, h1, h2, h3⟩ := hcs hft hntw hep
        exact ⟨h1, h2, h3⟩)
    obtain ⟨-, hb2, -⟩ := cubicCaBounds_ack_ge inc.agreed (entries inc.log) es x m pc
      acked.val hpc hcub hnew hnorec hnoep (by omega) hes hacked
    rw [← hpcw, ← hpsm] at hwe
    refine ⟨hest', halg'.trans halg, hrecF, hissU, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega

/-- The congestion record after an advancing ACK carries the new window.
An active epoch can survive the record only when that window did not decrease. -/
theorem rowCubicSync_ack_record {Bf Rn : Type} {c c' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {pc : CongestionVars} {t : Nat}
    (hcs : rowCubicSync c inc) (four : HasFourTuple c.state) (live : c.state ≠ .TimeWait)
    (nonFast : c.congestion.recovery ≠ .Fast) (stillNonFast : c'.congestion.recovery ≠ .Fast)
    (hpc : congestionNow (entries inc.log) = some pc) (hpcw : pc.cwnd = c.congestion.cwnd.val)
    (hpss : pc.ssthresh = c.congestion.ssthresh.val) (hpsm : pc.smss = c.congestion.mss.val)
    (hcubic : c.settings.algorithm = .Cubic → cubicOn (entries inc.log) = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hnorec : inRecovery inc.agreed (entries inc.log) = false)
    (hnoep : (lossEpisode inc.agreed (entries inc.log)).1 = none)
    (quiet : ∀ e ∈ es, (∀ x m, e ≠ .received x m) ∧ (∀ k c, e ≠ .congestion k c) ∧
      (∀ t, e ≠ .timerExpired t))
    (beforeRecord : congestionNow (entries inc.log ++ Entry.received x m :: es) = some pc)
    (hagreed : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = (entries inc.log ++ Entry.received x m :: es) ++
      [.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩])
    (established' : established inc'.agreed inc'.proto = true)
    (algorithm : c'.settings.algorithm = c.settings.algorithm)
    (iss : c'.send.iss = c.send.iss) (una : c.send.una.val ≤ c'.send.una.val)
    (issued : c.send.iss.val + 1 < c'.send.una.val)
    (native : (TcpLayerCubic.EpochKept c.cc.cubic c'.cc.cubic ∧
        c'.congestion.cwnd = c.congestion.cwnd) ∨
      (c.settings.algorithm = .Reno ∧ c'.cc.cubic = c.cc.cubic) ∨
      ∃ (acked ack rtt now : U64) (app : Bool), c.settings.algorithm = .Cubic ∧
        congestion.cubic_new_ack c.congestion c.cc.cubic acked ack rtt now app =
          ok (c'.congestion, c'.cc.cubic) ∧
        acked.val ≤ ((sndState inc.agreed (inc.proto ++ [.received x])).una -
          (sndState inc.agreed inc.proto).una).toNat) :
    rowCubicSync c' inc' := by
  have tail (window : c.congestion.cwnd.val ≤ c'.congestion.cwnd.val) :
      (cubicCaBounds inc.agreed (entries inc.log ++ Entry.received x m :: es)).2 ≤
        (cubicCaBounds inc.agreed (entries inc'.log)).2 := by
    have grows : pc.cwnd ≤ c'.congestion.cwnd.val := by rwa [hpcw]
    rw [hlog, cubicCaBounds_snoc_congestion_ge _ _ t _ pc beforeRecord grows]
  rcases native with ⟨epoch, window⟩ | ⟨reno, epoch⟩ | ⟨acked, ack, rtt, now, app, alg, run, count⟩
  · apply rowCubicSync_keep hcs epoch (fun _ => four) (fun _ => live)
    intro _ _
    have bounds := tail (by rw [window])
    refine ⟨established', algorithm, stillNonFast, iss, una, by rw [window], ?_⟩
    rw [hagreed]
    apply (cubicCaBounds_snoc_received_mono inc.agreed (entries inc.log) x m).trans
    rw [show entries inc.log ++ Entry.received x m :: es =
        (entries inc.log ++ [Entry.received x m]) ++ es by simp,
      cubicCaBounds_append_quiet _ _ es quiet] at bounds
    exact bounds
  · intro _ _ active
    rw [epoch] at active
    have cubic := (hcs four live active).2.1
    rw [reno] at cubic
    cases cubic
  · intro four' live' active
    have retained := tail (TcpLayerCubic.cubic_new_ack_active_window_mono _ _ _ _ _ _ _ _ _
      run nonFast active)
    exact rowCubicSync_ca_ack hcs four live nonFast hpc hpcw hpss hpsm (hcubic alg) alg
      hnew hnorec hnoep quiet run count hagreed retained established' algorithm iss issued
      four' live' active

end TcpLayerTopCubicSync
