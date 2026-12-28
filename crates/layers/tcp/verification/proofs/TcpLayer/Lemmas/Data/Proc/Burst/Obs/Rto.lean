import RttSpec
import TcpProtoSpec.Progress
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
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Timers.Rto.Whole
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # TcpLayerTopDataProcBurstObs: rtoAfter, ackAllowance and keepAlives snoc lemmas on established rows -/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcBurstObs
variable {Message : Type}

/-! ## `rtoAfter`, `ackAllowance`, and `keepAlives` snoc lemmas on established rows -/

theorem rtoAfter_snoc_unchanged_est (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (e : Entry Message)
    (hest : established a (proj tr) = true)
    (hkind : (match e with | .rtt _ _ | .rttCleared _ | .timerExpired _ => False | _ => True)) :
    rtoAfter p a (tr ++ [e]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold rtoStep
  cases e <;> simp at hkind ⊢ <;> simp [hest]

theorem rtoAfter_snoc_rtt_est (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (t r : Nat)
    (hest : established a (proj tr) = true) :
    let st := rtoAfter p a tr
    let v : Rat := r
    let (s, var) := match st.estimate with
      | none => (v, v / 2)
      | some (s0, v0) => ((1 - p.alpha) * s0 + p.alpha * v, (1 - p.beta) * v0 + p.beta * max (s0 - v) (v - s0))
    rtoAfter p a (tr ++ [.rtt t r]) =
      { st with estimate := some (s, var), rto := p.bound (s + max p.granularity (4 * var)), backoffs := 0 } := by
  dsimp only
  conv_lhs => unfold rtoAfter
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change rtoStep p a (rtoAfter p a tr) (tr, .rtt t r) = _
  unfold rtoStep
  simp only [hest, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A real eligible estimator observation preserves the endpoint history's
estimate containment and conservative timeout through one established sample. -/
theorem rtoAfter_snoc_rtt_observe (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (t r : Nat) (cfg : RttSpec.Tcp.Config.Checked)
    (before after : RttSpec.FiniteTcp.State) (observation : RttSpec.Tcp.Sample)
    (established : established a (proj tr) = true)
    (alpha : p.alpha = 1 / 8) (beta : p.beta = 1 / 4)
    (granularity : p.granularity = (cfg.val.granularity : Rat))
    (floor : p.floor = (cfg.val.minimum : Rat))
    (cap : p.cap = cfg.val.maximum.map (fun n => (n : Rat)))
    (contains : RttSpec.Precision.ContainsEstimate before.estimate (rtoAfter p a tr).estimate)
    (short : before.shortSynTimeout = (rtoAfter p a tr).shortSyn)
    (eligible : observation.Eligible)
    (delta : observation.acknowledgedAt - observation.sentAt = r)
    (observed : after = RttSpec.FiniteTcp.observe cfg before observation)
    (horizon : (rtoAfter p a (tr ++ [.rtt t r])).rto ≤ (RttSpec.clockLimit : Rat)) :
    RttSpec.Precision.ContainsEstimate after.estimate (rtoAfter p a (tr ++ [.rtt t r])).estimate ∧
      after.shortSynTimeout = (rtoAfter p a (tr ++ [.rtt t r])).shortSyn ∧
      (rtoAfter p a (tr ++ [.rtt t r])).rto ≤ (after.rto : Rat) ∧
      (after.rto : Rat) ≤ TcpLayerRtoWhole.wholeRto p a (tr ++ [.rtt t r]) := by
  let exactBefore : RttSpec.Tcp.State := { estimate := (rtoAfter p a tr).estimate }
  let exactAfter := RttSpec.Tcp.measure cfg exactBefore r
  have history := rtoAfter_snoc_rtt_est p a tr t r established
  have estimates : (rtoAfter p a (tr ++ [.rtt t r])).estimate = exactAfter.estimate := by
    rw [history]
    dsimp only [exactAfter, exactBefore, RttSpec.Tcp.measure]
    cases h : (rtoAfter p a tr).estimate with
    | none => rfl
    | some pair =>
      rcases pair with ⟨mean, variation⟩
      simp only [alpha, beta]
      congr 2 <;> ring
  have retained := RttSpec.Precision.measure_contains cfg exactBefore before.estimate r contains
  have native : after = RttSpec.FiniteTcp.measure cfg before r := by
    simp only [observed, RttSpec.FiniteTcp.observe, eligible, ↓reduceIte, delta]
  have boundCompatible (duration : Rat) : p.bound duration = RttSpec.Tcp.bound cfg duration := by
    unfold RtoProfile.bound RttSpec.Tcp.bound
    rw [floor, cap]
    cases cfg.val.maximum <;> rfl
  obtain ⟨mean, variation, pair⟩ : ∃ mean variation, exactAfter.estimate = some (mean, variation) := by
    dsimp only [exactAfter, exactBefore, RttSpec.Tcp.measure]
    cases (rtoAfter p a tr).estimate <;> exact ⟨_, _, rfl⟩
  have historyTimeout : (rtoAfter p a (tr ++ [.rtt t r])).rto =
      RttSpec.Tcp.bound cfg (RttSpec.Tcp.rawRto cfg mean variation) := by
    have exactPair := estimates.trans pair
    rw [history] at exactPair ⊢
    cases h : (rtoAfter p a tr).estimate <;>
      simp only [h, Option.some.injEq, Prod.mk.injEq] at exactPair ⊢
    all_goals obtain ⟨rfl, rfl⟩ := exactPair
    all_goals rw [boundCompatible, granularity]
    all_goals rfl
  have contained : (RttSpec.Precision.update before.estimate r).Contains mean variation := by
    change RttSpec.Precision.ContainsEstimate
      (some (RttSpec.Precision.update before.estimate r)) exactAfter.estimate at retained
    rw [pair] at retained
    exact retained.1
  have conservative := RttSpec.Precision.timeout_conservative cfg
    (RttSpec.Precision.update before.estimate r) mean variation contained
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [estimates, native]
    exact retained
  · rw [native, history]
    exact short
  · rw [historyTimeout] at horizon ⊢
    rw [native]
    change RttSpec.Tcp.bound cfg (RttSpec.Tcp.rawRto cfg mean variation) ≤
      ((min RttSpec.clockLimit (RttSpec.Precision.timeout cfg
        (RttSpec.Precision.update before.estimate r)) : Nat) : Rat)
    rw [RttSpec.Precision.cast_min]
    exact le_min horizon conservative
  · rw [native]
    refine le_trans (b := (RttSpec.Precision.timeout cfg (RttSpec.Precision.update before.estimate r) : Rat))
      (Nat.cast_le.mpr (Nat.min_le_right _ _)) ?_
    exact TcpLayerRtoWhole.below_of_sample cfg granularity floor cap (by rw [history])
      (by rw [estimates]; exact retained)

#print axioms rtoAfter_snoc_rtt_observe

theorem rtoAfter_snoc_timerExpired_est (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (t : Nat)
    (hest : established a (proj tr) = true)
    (hno_syn : awaitingSynAck a (proj tr) = false)
    (htimer : (earliestRtoPosition a tr).isSome = true)
    (hno_deferred_syn : (deferredRtoOrigin a tr).any (·.syn) = false) :
    let st := rtoAfter p a tr
    rtoAfter p a (tr ++ [.timerExpired t]) =
      { st with
        rto := (match p.cap with | none => 2 * st.rto | some c => min c (2 * st.rto))
        backoffs := st.backoffs + 1 } := by
  dsimp only
  conv_lhs => unfold rtoAfter
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change rtoStep p a (rtoAfter p a tr) (tr, .timerExpired t) = _
  unfold rtoStep
  simp only [hest, hno_syn, htimer, hno_deferred_syn, Bool.not_true, Bool.and_false,
    Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A processed arrival gives one delayed-ACK credit, unless the pacing withheld
its reply (`Rx.replyWithheld`), and ends the count of unanswered keep-alives
(read on the endpoint log). -/
theorem ackAllowance_and_keepAlives_snoc_received (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action = .process) :
    ackAllowance a (p ++ [.received x]) =
      (if x.replyWithheld then ackAllowance a p
       else if (ackAllowance a p).2 then (1, false) else ((ackAllowance a p).1 + 1, false)) ∧
    ∀ {M : Type} (tr : List (Entry M)) (m : RecvMore),
      keepAlivesUnanswered a (tr ++ [.received x m]) = 0 ∧
      lastKeepAliveTime a (tr ++ [.received x m]) = none := by
  refine ⟨?_, fun tr m => ⟨?_, ?_⟩⟩
  · unfold ackAllowance; rw [withPrefix_snoc, List.foldl_append]; rfl
  · unfold keepAlivesUnanswered; rw [prefixes_snoc, List.foldl_append]; simp [hact]
  · unfold lastKeepAliveTime; rw [prefixes_snoc, List.foldl_append]; simp [hact]

#print axioms rtoAfter_snoc_unchanged_est

#print axioms rtoAfter_snoc_rtt_est

#print axioms rtoAfter_snoc_timerExpired_est

#print axioms ackAllowance_and_keepAlives_snoc_received

end TcpLayerTopDataProcBurstObs
