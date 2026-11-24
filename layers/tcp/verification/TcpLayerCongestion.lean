import TcpLayerArrive
import TcpProtoSpec.Endpoint

/-! # Congestion control against `rfc/tcp` (RFC 5681)

The RFC 5681 congestion control algorithms in `layers/tcp/src/congestion.rs`,
proved directly against `rfc/tcp` (`TcpProtoSpec`):

* `initial_window_rfc`: `congestion.initial_window` matches
  `TcpProtoSpec.initialWindow` (RFC 5681 §3.1, IW upper bound).
* `loss_threshold_rfc`: `congestion.loss_threshold` matches
  `TcpProtoSpec.lossThreshold` (RFC 5681 §3.1, equation (4)).
* `congestion_step_rfc`: `congestion.new_ack`, `congestion.duplicate_ack`,
  `congestion.timeout`, and `congestion.idle_restart` meet
  `TcpProtoSpec.CongestionStepOk` and RFC 5681 §4.1's restart bound
  (`c'.cwnd ≤ initialWindow c'.smss` after an idle period exceeding RTO). -/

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

theorem mul_ok_val {a b c : U64} (h : a * b = ok c) : c.val = a.val * b.val := by
  have e := UScalar.mul_equiv a b
  change UScalar.mul a b = ok c at h
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

theorem add_ok_val {a b c : U64} (h : a + b = ok c) : c.val = a.val + b.val :=
  add_ok a b c h

theorem div_ok_val {a b c : U64} (h : a / b = ok c) : b.val ≠ 0 ∧ c.val = a.val / b.val := by
  have hnz : b.val ≠ 0 := by
    intro hz
    have hb0 : b = 0#u64 := UScalar.eq_of_val_eq hz
    subst hb0
    have hf : a / 0#u64 = fail Error.divisionByZero := rfl
    rw [hf] at h
    exact absurd h fail_not_ok
  obtain ⟨z, hz, hzv⟩ := UScalar.div_spec a hnz
  rw [hz] at h
  exact ⟨hnz, by rw [← ok_inj h, hzv]⟩

theorem max64_val {a b c : U64} (h : seq.max64 a b = ok c) : c.val = max a.val b.val := by
  unfold seq.max64 at h
  split at h
  · rename_i hlt
    rw [← ok_inj h]
    have : a.val < b.val := hlt
    omega
  · rename_i hge
    rw [← ok_inj h]
    have : ¬ (a.val < b.val) := hge
    omega

theorem min64_val {a b c : U64} (h : seq.min64 a b = ok c) : c.val = min a.val b.val := by
  unfold seq.min64 at h
  split at h
  · rename_i hlt
    rw [← ok_inj h]
    have : a.val < b.val := hlt
    omega
  · rename_i hge
    rw [← ok_inj h]
    have : ¬ (a.val < b.val) := hge
    omega

theorem sub0_val {a b c : U64} (h : seq.sub0 a b = ok c) : c.val = a.val - b.val := by
  unfold seq.sub0 at h
  rw [← ok_inj h]
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, Nat.zero_max]
  apply Nat.mod_eq_of_lt
  have ha := a.hBounds
  simp only [UScalarTy.numBits] at ha ⊢
  omega

theorem covers_val {a r : U64} {b : Bool} (h : congestion.covers a r = ok b) :
    (b = true ↔ r.val < a.val - 1) := by
  unfold congestion.covers at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have hiv := sub0_val hi
  rw [← ok_inj h, decide_eq_true_iff]
  show r.val < i.val ↔ r.val < a.val - 1
  rw [hiv]
  exact Iff.rfl

/-- RFC 5681 §3.1: `congestion.initial_window` equals `TcpProtoSpec.initialWindow`. -/
theorem initial_window_rfc (mss iw : U64)
    (h : congestion.initial_window mss = ok iw) :
    iw.val = TcpProtoSpec.initialWindow mss.val := by
  unfold congestion.initial_window at h
  unfold TcpProtoSpec.initialWindow TcpProtoSpec.initialWindowSegments
  split at h
  · rename_i h1
    have h1' : mss.val > 2190 := h1
    simp only [h1', ↓reduceIte]
    exact mul_ok_val h
  · rename_i h1
    have h1' : ¬ (mss.val > 2190) := h1
    simp only [h1', ↓reduceIte]
    split at h
    · rename_i h2
      have h2' : mss.val > 1095 := h2
      simp only [h2', ↓reduceIte]
      exact mul_ok_val h
    · rename_i h2
      have h2' : ¬ (mss.val > 1095) := h2
      simp only [h2', ↓reduceIte]
      exact mul_ok_val h

/-- RFC 5681 §3.1 equation (4): `congestion.loss_threshold` equals
`TcpProtoSpec.lossThreshold`. -/
theorem loss_threshold_rfc (flight mss th : U64)
    (h : congestion.loss_threshold flight mss = ok th) :
    th.val = TcpProtoSpec.lossThreshold flight.val mss.val := by
  unfold congestion.loss_threshold at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hdiv := (div_ok_val hi).2
  have hmul := mul_ok_val hi1
  have hmax := max64_val h
  unfold TcpProtoSpec.lossThreshold
  rw [hmax, hdiv, hmul]
  rfl

private theorem sat_add_le {a b i : U64}
    (h : lift (core.num.U64.saturating_add a b) = ok i) : i.val ≤ a.val + b.val := by
  rw [← ok_inj h, core.num.U64.saturating_add_val_eq]
  exact Nat.min_le_right _ _

/-- RFC 5681 §§3.1, 3.2 and 4.1: every step of `layers/tcp`'s congestion
control (`new_ack`, `duplicate_ack`, `timeout`, `idle_restart`) satisfies
`TcpProtoSpec.CongestionStepOk` and the idle restart window bound.

The ACK clauses hold for both values of `c.repair`. They link the trace to
the state by one hypothesis: the trace has a loss episode or is in fast
recovery exactly when `c.recovery` is `Fast`. For a new ACK in fast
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
      TcpProtoSpec.acksNew a (TcpProtoSpec.proj tr.dropLast) x = true →
      ((TcpProtoSpec.lossEpisode a tr.dropLast).1.isSome ||
          TcpProtoSpec.inRecovery a tr.dropLast) =
        (match c.recovery with | .Fast => true | _ => false) →
      (c.recovery = .Fast → (TcpProtoSpec.lossEpisode a tr.dropLast).1.isSome = true →
        TcpProtoSpec.repairs a tr.dropLast x = decide (c.recover.val < ack.val)) →
      (c.recovery = .Fast → (TcpProtoSpec.lossEpisode a tr.dropLast).1 = none →
        c.recover.val < ack.val) →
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
      congestion.duplicate_ack c flight una next = ok (c', res) →
      TcpProtoSpec.CongestionStepOk a tr (some cv⟦c⟧) cv⟦c'⟧) ∧
    (∀ (flight next : U64) (c' : congestion.Congestion)
        (tr : List (TcpProtoSpec.Entry Message)) (t : Nat),
      tr.getLast? = some (.timerExpired t) →
      TcpProtoSpec.earliestOutstanding a (TcpProtoSpec.proj tr.dropLast) ≠ none →
      TcpProtoSpec.resentByTimer a tr.dropLast =
        (match c.recovery with | .Timeout => true | _ => false) →
      flight.val ≤ TcpProtoSpec.flightSize a (TcpProtoSpec.proj tr.dropLast) →
      congestion.timeout c flight next = ok c' →
      TcpProtoSpec.CongestionStepOk a tr (some cv⟦c⟧) cv⟦c'⟧) ∧
    (∀ (idle_ms rto_ms : U64) (c' : congestion.Congestion),
      congestion.idle_restart c idle_ms rto_ms = ok c' →
      (rto_ms.val < idle_ms.val → c'.cwnd.val ≤ TcpProtoSpec.initialWindow c'.mss.val) ∧
      c'.cwnd.val ≤ c.cwnd.val ∧ c'.ssthresh = c.ssthresh ∧ c'.mss = c.mss) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- new_ack
    intro bytes una ack next c' tr x m hlast hacks hloss hrep hfull h
    unfold congestion.new_ack at h
    unfold TcpProtoSpec.CongestionStepOk
    obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    have hlt : TcpProtoSpec.lastTrigger (pre ++ [TcpProtoSpec.Entry.received x m]) =
        some (pre.length, TcpProtoSpec.Entry.received x m) := by
      simpa using TcpProtoSpec.lastTrigger_of_getLast
        (List.getLast?_concat (l := pre) (a := TcpProtoSpec.Entry.received x m)) rfl
    have hdrop : (pre ++ [TcpProtoSpec.Entry.received x m]).drop (pre.length + 1) = [] := by
      exact List.drop_eq_nil_of_le (by simp)
    simp only [List.dropLast_concat] at hacks hloss hrep hfull
    simp only [hlt, hdrop, List.any_nil, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, List.take_left', hacks]
    cases hr : c.recovery with
    | Fast =>
      simp only [hr] at hloss
      simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
      have hcc : ({ c with recovery := congestion.Recovery.Fast } : congestion.Congestion) = c := by
        rw [← hr]
      rw [hcc] at h
      unfold congestion.recovery_ack at h
      by_cases hsome : (TcpProtoSpec.lossEpisode a pre).1.isSome = true
      · -- a loss episode: the ACK repairs it exactly when it is a full acknowledgment
        have hrp := hrep hr hsome
        simp only [hsome, ↓reduceIte]
        split at h
        · rename_i hgt
          have hgt' : c.recover.val < ack.val := hgt
          have e := ok_inj h
          subst e
          have hrp' : TcpProtoSpec.repairs a pre x = true := by
            rw [hrp]; exact decide_eq_true hgt'
          refine ⟨Or.inl (Nat.le_refl _), ?_⟩
          simp only [hrp', ↓reduceIte]
          exact Nat.le_refl _
        · rename_i hng
          have hng' : ¬ c.recover.val < ack.val := hng
          have hrp' : TcpProtoSpec.repairs a pre x = false := by
            rw [hrp]; exact decide_eq_false hng'
          obtain ⟨sack, _, h⟩ := bind_ok_inv h
          split at h
          · -- with SACK (RFC 6675): cwnd + SMSS
            obtain ⟨i, hi, h⟩ := bind_ok_inv h
            have e := ok_inj h
            subst e
            have hadd := sat_add_le hi
            refine ⟨Or.inl (Nat.le_refl _), ?_⟩
            simp only [hrp', Bool.false_eq_true, ↓reduceIte]
            show i.val ≤ c.cwnd.val + c.mss.val
            omega
          · -- without SACK (RFC 6582): deflated by the octets acknowledged
            obtain ⟨back, hback, h⟩ := bind_ok_inv h
            obtain ⟨i, hi, h⟩ := bind_ok_inv h
            obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
            have e := ok_inj h
            subst e
            have hb : back.val ≤ c.mss.val := by
              split at hback
              · rw [← ok_inj hback]
              · rw [← ok_inj hback]; exact Nat.zero_le _
            have hiv := sub0_val hi
            have hadd := sat_add_le hi1
            refine ⟨Or.inl (Nat.le_refl _), ?_⟩
            simp only [hrp', Bool.false_eq_true, ↓reduceIte]
            show i1.val ≤ c.cwnd.val + c.mss.val
            omega
      · -- fast recovery with no loss episode: the full acknowledgment
        have hnone : (TcpProtoSpec.lossEpisode a pre).1 = none := by
          simpa using hsome
        have hin : TcpProtoSpec.inRecovery a pre = true := by
          simpa [hnone] using hloss
        have hgt' : c.recover.val < ack.val := hfull hr hnone
        simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hin]
        split at h
        · have e := ok_inj h
          subst e
          exact ⟨Or.inl (Nat.le_refl _), Nat.le_refl _⟩
        · rename_i hng
          exact absurd hgt' hng
    | None | Timeout =>
      simp only [hr, Bool.or_eq_false_iff] at hloss
      obtain ⟨hnoep, hnr⟩ := hloss
      have hloss : (TcpProtoSpec.lossEpisode a pre).1 = none := by
        simpa using hnoep
      simp only [hr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      have hcc : ∀ r', c.recovery = r' → ({ c with recovery := r' } : congestion.Congestion) = c := by
        intro r' hr'; rw [← hr']
      rw [hcc _ hr] at h
      unfold congestion.open_ack at h
      simp only [hloss, Option.isSome_none, hnr, Bool.false_eq_true, ↓reduceIte]
      split at h
      · have e := ok_inj h
        subst e
        exact ⟨Or.inl (Nat.le_refl _), Nat.le_add_right _ _⟩
      · split at h
        · obtain ⟨i, hi, h⟩ := bind_ok_inv h
          obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
          have e := ok_inj h
          subst e
          have hmin := min64_val hi
          have hadd := sat_add_le hi1
          refine ⟨Or.inl (Nat.le_refl _), ?_⟩
          show i1.val ≤ c.cwnd.val + c.mss.val
          omega
        · split at h
          · have e := ok_inj h
            subst e
            exact ⟨Or.inl (Nat.le_refl _), Nat.le_add_right _ _⟩
          · obtain ⟨i, hi, h⟩ := bind_ok_inv h
            obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
            have e := ok_inj h
            subst e
            have hmin := min64_val hi
            have hadd := sat_add_le hi1
            refine ⟨Or.inl (Nat.le_refl _), ?_⟩
            show i1.val ≤ c.cwnd.val + c.mss.val
            omega
  · -- duplicate_ack
    intro flight una next c' res tr x m hlast hacks hdup hloss hcnt hfl h
    unfold congestion.duplicate_ack at h
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv : i.val = min (UScalar.max .U64) (c.duplicate_acks.val + 1) := by
      rw [← ok_inj hi, core.num.U64.saturating_add_val_eq]; rfl
    unfold TcpProtoSpec.CongestionStepOk
    obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    have hlt : TcpProtoSpec.lastTrigger (pre ++ [TcpProtoSpec.Entry.received x m]) =
        some (pre.length, TcpProtoSpec.Entry.received x m) := by
      simpa using TcpProtoSpec.lastTrigger_of_getLast
        (List.getLast?_concat (l := pre) (a := TcpProtoSpec.Entry.received x m)) rfl
    have hdrop : (pre ++ [TcpProtoSpec.Entry.received x m]).drop (pre.length + 1) = [] := by
      exact List.drop_eq_nil_of_le (by simp)
    simp only [List.dropLast_concat] at hacks hdup hloss hfl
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
      simp only [hr, bind_ok, ↓reduceIte] at h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      obtain ⟨e1, -⟩ := Prod.mk.inj (ok_inj h)
      subst e1
      have hadd := sat_add_le hi1
      refine ⟨Or.inl (Nat.le_refl _), ?_⟩
      simp only [hn, hor, and_false, ↓reduceIte]
      exact ⟨by show i1.val ≤ c.cwnd.val + c.mss.val; omega, Nat.le_refl _⟩
    | None | Timeout =>
      simp only [hr, Bool.or_eq_false_iff] at hloss
      obtain ⟨hnoep, hnr⟩ := hloss
      have hloss : (TcpProtoSpec.lossEpisode a pre).1 = none := by
        simpa using hnoep
      simp only [hloss, hnr, Option.isSome_none] 
      simp only [hr, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hi3 : i = 3#u64
      · simp only [hi3, ↓reduceIte] at h
        have h3 : c.duplicate_acks.val + 1 = 3 := by
          have h4m : (4#u64).val ≤ UScalar.max .U64 := by scalar_tac
          have h4v : (4#u64).val = 4 := rfl
          have hv : i.val = 3 := by rw [hi3]; rfl
          omega
        obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
        cases b1
        · -- does not cover recover: held
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
          obtain ⟨e1, -⟩ := Prod.mk.inj (ok_inj h)
          subst e1
          unfold congestion.held at hc1
          obtain ⟨th, hth, hc1⟩ := bind_ok_inv hc1
          obtain ⟨j1, hj1, hc1⟩ := bind_ok_inv hc1
          obtain ⟨j2, hj2, hc1⟩ := bind_ok_inv hc1
          obtain ⟨j3, hj3, hc1⟩ := bind_ok_inv hc1
          obtain ⟨j4, hj4, hc1⟩ := bind_ok_inv hc1
          rw [← ok_inj hc1]
          have hthv := loss_threshold_rfc flight c.mss th hth
          have hj1v := min64_val hj1
          have hj2v := mul_ok_val hj2
          have hj3v := sat_add_le hj3
          have hj4v := min64_val hj4
          have h3v : (3#u64 : U64).val = 3 := rfl
          rw [h3v] at hj2v
          dsimp only at hthv hj1v hj2v hj3v hj4v
          refine ⟨Or.inl (by show j1.val ≤ c.ssthresh.val; omega), ?_⟩
          simp only [h3, Nat.reduceLeDiff, false_and, true_and, and_self, ↓reduceIte]
          constructor
          · show j1.val ≤ TcpProtoSpec.lossThreshold
                (TcpProtoSpec.flightSize a (TcpProtoSpec.proj pre) -
                  TcpProtoSpec.limitedSent a pre) c.mss.val
            have hdiv : flight.val / 2 ≤
                (TcpProtoSpec.flightSize a (TcpProtoSpec.proj pre) -
                  TcpProtoSpec.limitedSent a pre) / 2 := Nat.div_le_div_right hfl
            unfold TcpProtoSpec.lossThreshold at hthv ⊢
            omega
          · show j4.val ≤ j1.val + 3 * c.mss.val
            omega
        · -- covers recover: fast retransmit
          simp only [↓reduceIte] at h
          obtain ⟨th, hth, h⟩ := bind_ok_inv h
          obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
          obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
          obtain ⟨i3, hi3', h⟩ := bind_ok_inv h
          obtain ⟨e1, -⟩ := Prod.mk.inj (ok_inj h)
          subst e1
          have hthv := loss_threshold_rfc flight c.mss th hth
          have hmul := mul_ok_val hi1
          have hadd := sat_add_le hi2
          refine ⟨Or.inr ⟨rfl, trivial, h3⟩, ?_⟩
          simp only [h3, Nat.reduceLeDiff, false_and, true_and, and_self, ↓reduceIte]
          constructor
          · show th.val ≤ TcpProtoSpec.lossThreshold
                (TcpProtoSpec.flightSize a (TcpProtoSpec.proj pre) -
                  TcpProtoSpec.limitedSent a pre) c.mss.val
            rw [hthv]
            unfold TcpProtoSpec.lossThreshold
            have hdiv : flight.val / 2 ≤
                (TcpProtoSpec.flightSize a (TcpProtoSpec.proj pre) -
                  TcpProtoSpec.limitedSent a pre) / 2 := Nat.div_le_div_right hfl
            omega
          · show i2.val ≤ th.val + 3 * c.mss.val
            have h3v : (3#u64 : U64).val = 3 := rfl
            rw [h3v] at hmul
            omega
      · simp only [hi3, ↓reduceIte] at h
        obtain ⟨e1, -⟩ := Prod.mk.inj (ok_inj h)
        subst e1
        have hne3 : c.duplicate_acks.val + 1 ≠ 3 := by
          intro h3
          apply hi3
          apply UScalar.eq_of_val_eq
          have h3m : (3#u64).val ≤ UScalar.max .U64 := by scalar_tac
          have h3v : (3#u64).val = 3 := rfl
          change i.val = 3
          omega
        refine ⟨Or.inl (Nat.le_refl _), ?_⟩
        by_cases hle2 : c.duplicate_acks.val + 1 ≤ 2
        · simp only [hle2, and_self, ↓reduceIte]
          exact Nat.le_refl _
        · simp only [hle2, hne3, false_and, Bool.false_eq_true, or_self, ↓reduceIte]
          exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · -- timeout
    intro flight next c' tr t hlast hout hres hfl h
    unfold congestion.timeout at h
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
    cases hr : c.recovery with
    | Timeout =>
      simp only [hr, bind_ok, ↓reduceIte] at h
      obtain ⟨i, _, h⟩ := bind_ok_inv h
      have e := ok_inj h
      subst e
      exact ⟨Or.inr ⟨rfl, hout⟩, Nat.le_refl _, rfl⟩
    | None | Fast =>
      simp only [hr, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      obtain ⟨th, hth, ho⟩ := bind_ok_inv ho
      have eo := ok_inj ho
      subst eo
      obtain ⟨i, _, h⟩ := bind_ok_inv h
      have e := ok_inj h
      subst e
      have hthv := loss_threshold_rfc flight c.mss th hth
      refine ⟨Or.inr ⟨rfl, hout⟩, Nat.le_refl _, ?_⟩
      show th.val ≤ TcpProtoSpec.lossThreshold
          (TcpProtoSpec.flightSize a (TcpProtoSpec.proj pre)) c.mss.val
      rw [hthv]
      unfold TcpProtoSpec.lossThreshold
      have hdiv : flight.val / 2 ≤
          TcpProtoSpec.flightSize a (TcpProtoSpec.proj pre) / 2 := Nat.div_le_div_right hfl
      omega
  · -- idle_restart
    intro idle_ms rto_ms c' h
    unfold congestion.idle_restart at h
    split at h
    · rename_i hgt
      obtain ⟨i, hi, h⟩ := bind_ok_inv h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      have e := ok_inj h
      subst e
      have hiw := initial_window_rfc c.mss i hi
      have hmin := min64_val hi1
      refine ⟨fun _ => ?_, ?_, rfl, rfl⟩
      · show i1.val ≤ TcpProtoSpec.initialWindow c.mss.val; omega
      · show i1.val ≤ c.cwnd.val; omega
    · rename_i hng
      have e := ok_inj h
      subst e
      have : ¬ (rto_ms.val < idle_ms.val) := hng
      exact ⟨fun hlt => absurd hlt this, Nat.le_refl _, rfl, rfl⟩

#print axioms initial_window_rfc
#print axioms loss_threshold_rfc
#print axioms congestion_step_rfc

end TcpLayerCongestion
