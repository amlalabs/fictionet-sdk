import TcpProtoSpec.Endpoint
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.SackRecovery
import Pool
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Congestion.LossThreshold
import TcpLayer.Effect.Congestion.RecoveryAck
import TcpLayer.Effect.Congestion.DuplicateAck
import TcpLayer.Effect.Congestion.Timeout
import TcpLayer.Effect.Congestion.IdleRestart
import TcpLayer.Effect.Congestion.OpenAck
import TcpLayer.Effect.Congestion.NewAck

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerCongestion

open TcpLayerArrive (bind_ok_inv ok_inj add_ok)

local notation "cv⟦" c "⟧" =>
  ({ cwnd := (congestion.Congestion.cwnd c).val,
     ssthresh := (congestion.Congestion.ssthresh c).val,
     smss := (congestion.Congestion.mss c).val } : TcpProtoSpec.CongestionVars)

/-- RFC 5681 §3.1 equation (4): `congestion.loss_threshold` equals
`TcpProtoSpec.lossThreshold`. -/
theorem loss_threshold_rfc (flight mss th : U64)
    (h : congestion.loss_threshold flight mss = ok th) :
    th.val = TcpProtoSpec.lossThreshold flight.val mss.val := by
  obtain ⟨twoMss, htwo, hmax⟩ := (TcpEffect.Congestion.loss_threshold_effect _ _ _).mp h
  unfold TcpProtoSpec.lossThreshold
  rw [TcpEffect.max64_val hmax, TcpEffect.Congestion.halfFlight_val, htwo]

private theorem sat_add_le {a b i : U64}
    (h : lift (core.num.U64.saturating_add a b) = ok i) : i.val ≤ a.val + b.val := by
  rw [← ok_inj h, core.num.U64.saturating_add_val_eq]
  exact Nat.min_le_right _ _

/-- RFC 5681 §§3.1, 3.2 and 4.1: every step of `crates/layers/tcp`'s congestion
control (`new_ack`, `duplicate_ack`, `timeout`, `idle_restart`) satisfies
`TcpProtoSpec.CongestionStepOk` and the idle restart window bound.

The ACK clauses link the trace's active loss episode or fast recovery to
`c.recovery`. The partial acknowledgment uses the negotiated repair
algorithm and the number of octets the new ACK acknowledges. In fast
recovery, a loss episode is repaired exactly by a full acknowledgment
(`recover < ack`). Without a loss episode the spec asks cwnd ≤ ssthresh on
every new ACK in fast recovery (RFC 5681 §3.2 step 6), and RFC 6582 §3.2
step 3 keeps a partial acknowledgment in fast recovery ("Do not exit the
fast recovery procedure"), so that case is the full acknowledgment. -/
theorem congestion_step_rfc {Message : Type} (a : TcpProtoSpec.Agreed)
    (c : congestion.Congestion) :
    (∀ (bytes una ack next : U64) (c' : congestion.Congestion)
        (tr : List (TcpProtoSpec.Entry Message)) (x : TcpProtoSpec.Rx) (m : TcpProtoSpec.RecvMore),
      tr.getLast? = some (.received x m) →
      TcpProtoSpec.cubicOn tr.dropLast = false →
      TcpProtoSpec.acksNew a (TcpProtoSpec.proj tr.dropLast) x = true →
      ((TcpProtoSpec.lossEpisode a tr.dropLast).1.isSome ||
          TcpProtoSpec.inRecovery a tr.dropLast) =
        (match c.recovery with | .Fast => true | _ => false) →
      (c.recovery = .Fast → (TcpProtoSpec.lossEpisode a tr.dropLast).1.isSome = true →
        TcpProtoSpec.repairs a tr.dropLast x = decide (c.recover.val < ack.val)) →
      (c.recovery = .Fast → (TcpProtoSpec.lossEpisode a tr.dropLast).1 = none →
        c.recover.val < ack.val) →
      TcpProtoSpec.sackAgreed (TcpProtoSpec.proj tr.dropLast) =
        (match c.repair with | .Partial => false | .Sack => true) →
      bytes.val =
        ((TcpProtoSpec.sndState a (TcpProtoSpec.proj tr.dropLast ++ [.received x])).una -
          (TcpProtoSpec.sndState a (TcpProtoSpec.proj tr.dropLast)).una).toNat →
      congestion.new_ack c bytes una ack next = ok c' →
      TcpProtoSpec.CongestionStepOk a tr (some cv⟦c⟧) cv⟦c'⟧) ∧
    (∀ (flight una next : U64) (c' : congestion.Congestion) (res : conn.Resend)
        (tr : List (TcpProtoSpec.Entry Message)) (x : TcpProtoSpec.Rx) (m : TcpProtoSpec.RecvMore),
      tr.getLast? = some (.received x m) →
      TcpProtoSpec.acksNew a (TcpProtoSpec.proj tr.dropLast) x = false →
      TcpProtoSpec.isDuplicateAck a (TcpProtoSpec.proj tr.dropLast) x = true →
      ((TcpProtoSpec.lossEpisode a tr.dropLast).1.isSome ||
          TcpProtoSpec.inRecovery a tr.dropLast) =
        (match c.recovery with | .Fast => true | _ => false) →
      TcpProtoSpec.dupAcks a tr = c.duplicate_acks.val + 1 →
      flight.val ≤
        TcpProtoSpec.flightSize a (TcpProtoSpec.proj tr.dropLast) -
          TcpProtoSpec.limitedSent a tr.dropLast →
      ((TcpProtoSpec.newRenoRecoveryEnd a tr.dropLast).isNone = true ↔
        c.recover.val < una.val - 1) →
      congestion.duplicate_ack c flight una next = ok (c', res) →
      TcpProtoSpec.CongestionStepOk a tr (some cv⟦c⟧) cv⟦c'⟧) ∧
    (∀ (flight next : U64) (c' : congestion.Congestion) (resent : Bool)
        (tr : List (TcpProtoSpec.Entry Message)) (t : Nat),
      tr.getLast? = some (.timerExpired t) →
      TcpProtoSpec.earliestOutstanding a (TcpProtoSpec.proj tr.dropLast) ≠ none →
      TcpProtoSpec.resentByTimer a tr.dropLast = resent →
      flight.val ≤ TcpProtoSpec.flightSize a (TcpProtoSpec.proj tr.dropLast) →
      congestion.timeout c flight next resent = ok c' →
      TcpProtoSpec.CongestionStepOk a tr (some cv⟦c⟧) cv⟦c'⟧) ∧
    (∀ (idle_ms rto_ms : U64) (c' : congestion.Congestion),
      congestion.idle_restart c idle_ms rto_ms = ok c' →
      (rto_ms.val < idle_ms.val → c'.cwnd.val ≤ TcpProtoSpec.initialWindow c'.mss.val) ∧
      c'.cwnd.val ≤ c.cwnd.val ∧ c'.ssthresh = c.ssthresh ∧ c'.mss = c.mss) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- new_ack
    intro bytes una ack next c' tr x m hlast hreno hacks hloss hrep hfull hsack hbytes h
    unfold TcpProtoSpec.CongestionStepOk
    obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    have hlt : TcpProtoSpec.lastTrigger (pre ++ [TcpProtoSpec.Entry.received x m]) =
        some (pre.length, TcpProtoSpec.Entry.received x m) := by
      simpa using TcpProtoSpec.lastTrigger_of_getLast
        (List.getLast?_concat (l := pre) (a := TcpProtoSpec.Entry.received x m)) rfl
    have hdrop : (pre ++ [TcpProtoSpec.Entry.received x m]).drop (pre.length + 1) = [] := by
      exact List.drop_eq_nil_of_le (by simp)
    simp only [List.dropLast_concat] at hreno hacks hloss hrep hfull hsack hbytes
    simp only [hlt, hdrop, List.any_nil, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, List.take_left', hreno, hacks]
    cases (TcpEffect.Congestion.new_ack_effect _ _ _ _ _ _).mp h with
    | fast hr hrec =>
      simp only [hr] at hloss
      by_cases hsome : (TcpProtoSpec.lossEpisode a pre).1.isSome = true
      · -- a loss episode: the ACK repairs it exactly when it is a full acknowledgment
        have hrp := hrep hr hsome
        simp only [hsome, ↓reduceIte]
        cases (TcpEffect.Congestion.recovery_ack_effect _ _ _ _).mp hrec with
        | full covered =>
          have hrp' : TcpProtoSpec.repairs a pre x = true := by
            rw [hrp]; exact decide_eq_true covered
          refine ⟨Or.inl (Nat.le_refl _), ?_⟩
          simp only [hrp', ↓reduceIte]
          exact Nat.le_refl _
        | @partialSack cwnd' notFull sack capped =>
          have hrp' : TcpProtoSpec.repairs a pre x = false := by
            rw [hrp]; exact decide_eq_false (Nat.not_lt.mpr notFull)
          have agreed : TcpProtoSpec.sackAgreed (TcpProtoSpec.proj pre) = true := by
            simpa only [sack] using hsack
          have hle : cwnd'.val ≤ c.cwnd.val + c.mss.val := by
            have := TcpEffect.min64_val capped
            have := core.num.U64.saturating_add_val_eq c.cwnd c.mss
            omega
          refine ⟨Or.inl (Nat.le_refl _), ?_⟩
          simpa only [hrp', agreed, Bool.false_eq_true, ↓reduceIte] using hle
        | @partialNewReno deflated notFull partialRepair deflate =>
          have hrp' : TcpProtoSpec.repairs a pre x = false := by
            rw [hrp]; exact decide_eq_false (Nat.not_lt.mpr notFull)
          have agreed : TcpProtoSpec.sackAgreed (TcpProtoSpec.proj pre) = false := by
            simpa only [partialRepair] using hsack
          have hb : (TcpEffect.Congestion.partialBack bytes c.mss).val =
              if c.mss.val ≤ bytes.val then c.mss.val else 0 := by
            unfold TcpEffect.Congestion.partialBack
            split_ifs <;> rfl
          have hiv := sub0_val deflate
          have hadd : (core.num.U64.saturating_add deflated (TcpEffect.Congestion.partialBack bytes c.mss)).val ≤
              deflated.val + (TcpEffect.Congestion.partialBack bytes c.mss).val := sat_add_le rfl
          rw [hiv, hb, hbytes] at hadd
          refine ⟨Or.inl (Nat.le_refl _), ?_⟩
          simpa only [hrp', agreed, Bool.false_eq_true, ↓reduceIte] using hadd
      · -- fast recovery with no loss episode: the full acknowledgment
        have hnone : (TcpProtoSpec.lossEpisode a pre).1 = none := by
          simpa using hsome
        have hin : TcpProtoSpec.inRecovery a pre = true := by
          simpa [hnone] using hloss
        have hgt' : c.recover.val < ack.val := hfull hr hnone
        simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hin]
        cases (TcpEffect.Congestion.recovery_ack_effect _ _ _ _).mp hrec with
        | full _ => exact ⟨Or.inl (Nat.le_refl _), Nat.le_refl _⟩
        | partialSack notFull _ _ => exact absurd hgt' (Nat.not_lt.mpr notFull)
        | partialNewReno notFull _ _ => exact absurd hgt' (Nat.not_lt.mpr notFull)
    | openAck hnf hopen =>
      have hnot_fast : (match c.recovery with | .Fast => true | _ => false) = false := by
        cases hr : c.recovery with
        | None | Timeout => rfl
        | Fast => exact absurd hr hnf
      rw [hnot_fast, Bool.or_eq_false_iff] at hloss
      obtain ⟨hnoep, hnr⟩ := hloss
      have hloss : (TcpProtoSpec.lossEpisode a pre).1 = none := by
        simpa using hnoep
      rw [TcpEffect.Congestion.open_ack_eq] at hopen
      obtain rfl := ok_inj hopen
      have grownVal := TcpEffect.Congestion.grown_val c
      have stepLe := TcpEffect.Congestion.slowStartStep_le c bytes
      have lesserVal := TcpEffect.lesser_val bytes c.mss
      simp only [hloss, Option.isSome_none, hnr, Bool.false_eq_true, ↓reduceIte]
      unfold TcpEffect.Congestion.openAcked
      split
      · refine ⟨Or.inl (Nat.le_refl _), ?_⟩
        exact Nat.le_add_right _ _
      · split
        · refine ⟨Or.inl (Nat.le_refl _), ?_⟩
          show (TcpEffect.Congestion.grown c _).val ≤ _
          dsimp only
          rw [grownVal]
          omega
        · split
          · refine ⟨Or.inl (Nat.le_refl _), ?_⟩
            exact Nat.le_add_right _ _
          · refine ⟨Or.inl (Nat.le_refl _), ?_⟩
            show (TcpEffect.Congestion.grown c _).val ≤ _
            dsimp only
            rw [grownVal, lesserVal]
            omega
  · -- duplicate_ack
    intro flight una next c' res tr x m hlast hacks hdup hloss hcnt hfl hcov h
    have run := (TcpEffect.Congestion.duplicate_ack_effect _ _ _ _ _).mp h
    have hiv : (TcpEffect.Congestion.nextDupCount c).val = min (UScalar.max .U64) (c.duplicate_acks.val + 1) := by
      rw [TcpEffect.Congestion.nextDupCount, core.num.U64.saturating_add_val_eq]; rfl
    unfold TcpProtoSpec.CongestionStepOk
    obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    have hlt : TcpProtoSpec.lastTrigger (pre ++ [TcpProtoSpec.Entry.received x m]) =
        some (pre.length, TcpProtoSpec.Entry.received x m) := by
      simpa using TcpProtoSpec.lastTrigger_of_getLast
        (List.getLast?_concat (l := pre) (a := TcpProtoSpec.Entry.received x m)) rfl
    have hdrop : (pre ++ [TcpProtoSpec.Entry.received x m]).drop (pre.length + 1) = [] := by
      exact List.drop_eq_nil_of_le (by simp)
    simp only [List.dropLast_concat] at hacks hdup hloss hfl hcov
    have hpre : TcpProtoSpec.dupAcks a pre = c.duplicate_acks.val := by
      rw [TcpProtoSpec.dupAcks_snoc_received] at hcnt
      simp [hacks, hdup] at hcnt
      omega
    have htake : (pre ++ [TcpProtoSpec.Entry.received x m]).take (pre.length + 1) =
        pre ++ [TcpProtoSpec.Entry.received x m] :=
      List.take_of_length_le (by simp)
    simp only [hlt, hdrop, List.any_nil, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, List.take_left', htake, hacks, hdup, hcnt]
    cases hr : c.recovery with
    | Fast =>
      simp only [hr] at hloss
      have hn : ¬ (TcpProtoSpec.inRecovery a pre = false ∧
          (TcpProtoSpec.lossEpisode a pre).1 = none) := by
        rintro ⟨h1, h2⟩
        simp [h1, h2] at hloss
      have hor : TcpProtoSpec.inRecovery a pre = true ∨
          (TcpProtoSpec.lossEpisode a pre).1.isSome = true := by
        rcases Bool.or_eq_true_iff.mp hloss with h1 | h1
        · exact Or.inr h1
        · exact Or.inl h1
      cases run with
      | @inFast cwnd' _ capped =>
        have hadd := core.num.U64.saturating_add_val_eq c.cwnd c.mss
        have hcap := TcpEffect.min64_val capped
        refine ⟨Or.inl (Nat.le_refl _), ?_⟩
        simp only [hn, hor, and_false, ↓reduceIte]
        exact ⟨by show cwnd'.val ≤ c.cwnd.val + c.mss.val; omega, Nat.le_refl _⟩
      | enterFast notFast => exact absurd hr notFast
      | thirdUncovered notFast => exact absurd hr notFast
      | countOnly notFast => exact absurd hr notFast
    | None | Timeout =>
      simp only [hr, Bool.or_eq_false_iff] at hloss
      obtain ⟨hnoep, hnr⟩ := hloss
      have hloss : (TcpProtoSpec.lossEpisode a pre).1 = none := by
        simpa using hnoep
      simp only [hloss, hnr, Option.isSome_none] 
      have third_val : ∀ {n : U64}, n = 3#u64 → TcpEffect.Congestion.nextDupCount c = n →
          c.duplicate_acks.val + 1 = 3 := by
        intro n hn hi3
        have h4m : (4#u64).val ≤ UScalar.max .U64 := by scalar_tac
        have h4v : (4#u64).val = 4 := rfl
        have hv : (TcpEffect.Congestion.nextDupCount c).val = 3 := by rw [hi3, hn]; rfl
        omega
      have entry : ∀ b1 : Bool, c.duplicate_acks.val + 1 = 3 → congestion.covers una c.recover = ok b1 →
          TcpProtoSpec.entersFastRecovery a pre x = b1 := by
        intro b1 h3 hb1
        have htwo : c.duplicate_acks.val = 2 := by omega
        have hbound : (TcpProtoSpec.newRenoRecoveryEnd a pre).isNone = b1 :=
          Bool.eq_iff_iff.mpr (hcov.trans (covers_val hb1).symm)
        simp [TcpProtoSpec.entersFastRecovery, hdup, hpre, htwo, hloss, hbound]
      cases run with
      | inFast inRecovery => rw [hr] at inRecovery; cases inRecovery
      | thirdUncovered _ third uncovered =>
        -- the third duplicate ACK does not cover recover
        have h3 := third_val rfl third
        have hentry := entry false h3 uncovered
        refine ⟨Or.inl (Nat.le_refl _), ?_⟩
        simp [h3, hentry]
      | @enterFast threshold threeMss rec _ third covered thresholdCall threeVal _ =>
        -- covers recover: fast retransmit
        have h3 := third_val rfl third
        have hentry := entry true h3 covered
        have hthv := loss_threshold_rfc flight c.mss threshold thresholdCall
        have hadd : (core.num.U64.saturating_add threshold threeMss).val ≤ threshold.val + threeMss.val :=
          sat_add_le rfl
        refine ⟨Or.inr ⟨rfl, hentry⟩, ?_⟩
        simp only [h3, hentry, Nat.reduceLeDiff, false_and, true_and, and_self, ↓reduceIte]
        constructor
        · unfold TcpProtoSpec.lossThresholdFor TcpProtoSpec.lossThreshold at hthv ⊢
          split <;> omega
        · show (core.num.U64.saturating_add threshold threeMss).val ≤ threshold.val + 3 * c.mss.val
          omega
      | countOnly _ notThird =>
        have hne3 : c.duplicate_acks.val + 1 ≠ 3 := by
          intro h3
          apply notThird
          apply UScalar.eq_of_val_eq
          have h3m : (3#u64).val ≤ UScalar.max .U64 := by scalar_tac
          have h3v : (3#u64).val = 3 := rfl
          change (TcpEffect.Congestion.nextDupCount c).val = 3
          omega
        have hentry : TcpProtoSpec.entersFastRecovery a pre x = false := by
          have hne : c.duplicate_acks.val ≠ 2 := by omega
          simp [TcpProtoSpec.entersFastRecovery, hpre, hne]
        refine ⟨Or.inl (Nat.le_refl _), ?_⟩
        by_cases hle2 : c.duplicate_acks.val + 1 ≤ 2
        · simp only [hle2, and_self, ↓reduceIte]
          exact Nat.le_refl _
        · simp only [hle2, hentry, false_and, Bool.false_eq_true, or_self, ↓reduceIte]
          exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · -- timeout
    intro flight next c' resent tr t hlast hout hres hfl h
    have run := (TcpEffect.Congestion.timeout_effect _ _ _ _ _).mp h
    unfold TcpProtoSpec.CongestionStepOk
    obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    have hlt : TcpProtoSpec.lastTrigger (pre ++ [TcpProtoSpec.Entry.timerExpired t]) =
        some (pre.length, TcpProtoSpec.Entry.timerExpired t) := by
      simpa using TcpProtoSpec.lastTrigger_of_getLast
        (List.getLast?_concat (l := pre) (a := TcpProtoSpec.Entry.timerExpired t)) rfl
    have hdrop : (pre ++ [TcpProtoSpec.Entry.timerExpired t]).drop (pre.length + 1) = [] := by
      exact List.drop_eq_nil_of_le (by simp)
    simp only [List.dropLast_concat] at hout hres hfl
    simp only [hlt, hdrop, List.any_nil, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, List.take_left', hout, hres]
    cases run with
    | alreadyResent resent _ =>
      subst resent
      exact ⟨Or.inr ⟨rfl, hout⟩, Nat.le_refl _, rfl⟩
    | @fresh th _ notResent hth _ =>
      subst notResent
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hthv := loss_threshold_rfc flight c.mss th hth
      refine ⟨Or.inr ⟨rfl, hout⟩, Nat.le_refl _, ?_⟩
      unfold TcpProtoSpec.lossThresholdFor TcpProtoSpec.lossThreshold at hthv ⊢
      split <;> omega
  · -- idle_restart
    intro idle_ms rto_ms c' h
    cases (TcpEffect.Congestion.idle_restart_effect _ _ _ _).mp h with
    | @restarted i i1 _ hi hi1 =>
      have hiw := initial_window_rfc c.mss i hi
      have hmin := TcpEffect.min64_val hi1
      refine ⟨fun _ => ?_, ?_, rfl, rfl⟩
      · show i1.val ≤ TcpProtoSpec.initialWindow c.mss.val; omega
      · show i1.val ≤ c.cwnd.val; omega
    | kept active =>
      exact ⟨fun hlt => absurd hlt (Nat.not_lt.mpr active), Nat.le_refl _, rfl, rfl⟩

#print axioms loss_threshold_rfc
#print axioms congestion_step_rfc

end TcpLayerCongestion
