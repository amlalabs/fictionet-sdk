import QuicProofs.Effect.RttAck
import QuicProofs.Effect.RttTimers
import Quic.Spec.Recovery
import Quic.Facts.Core

/-! # RTT estimation and probe timers against the QUIC recovery RFC spec

`src/rtt.rs` stated against the RFC 9002 rules of the QUIC RFC spec
(`rfc/quic`, `QuicRecovery`, namespace `QuicSpec.Recovery`) directly.
Times are the crate's milliseconds, read as the spec's rationals. A
translated packet number space is the spec's space of the same name
(`spaceOf`, a notation that leaves no constant behind).

* `rtt_sample_rfc`: a sample `sample` takes from an ACK is an RTT sample as
  RFC 9002 5.1 allows: the ACK newly acknowledges an ack-eliciting packet
  (`RttSampleOk`) and the largest acknowledged packet (`RttSampleRecommended`),
  and the sample is `latestRtt` of that packet's send time.
* `rtt_min_rfc`: `Quic::update` sets min_rtt as 5.2 says (`MinRttAfterSample`)
  and records the sample as latest_rtt.
* `adjusted_rtt_rfc`: the value `adjusted_value` gives is `adjustedRtt` (5.3).
* `ack_delay_used_rfc`: the acknowledgment delay `used_delay` subtracts is
  one 5.3 allows (`AckDelayUsedOk`), and before the handshake is confirmed
  it ignores max_ack_delay as 5.3 recommends (`AckDelayUsedRecommended`).
* `min_rtt_reset_rfc`: `Quic::refresh_minimum` sets min_rtt to the newest
  sample, as 5.2 recommends after persistent congestion
  (`MinRttAfterPersistentCongestion`).
* `pto_rfc`: a probe deadline `Quic::pto` gives is the start plus the PTO
  period of 6.2.1 (`ptoPeriod`), which is at least kGranularity
  (`PtoPeriodOk`).
* `pto_backoff_rfc`: `Quic::expire` increases the backoff and doubles the PTO
  period, and `Quic::receive` of an ACK that newly acknowledges packets
  resets it or keeps it as 6.2.1 says (`PtoCountStep`).
* `initial_rtt_rfc`: the default configuration's initial RTT is 333 ms and a
  configured one is the remembered RTT (`InitialRttRecommended`, 6.2.2).
* `pto_arm_rfc`: `Quic::arm` sets no PTO timer while a loss timer is set,
  none for Application Data before the handshake is confirmed, and the timer
  it sets expires at the space's last ack-eliciting packet plus its PTO
  period (`PtoTimerValue`, Appendix A.8). -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_core fictionet_proto_quic
open QuicSpec.Recovery

namespace QuicRttRfc

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

set_option quotPrecheck false in
local notation:max "spaceOf " s:max => (match s with
  | rtt.Space.Initial => QuicSpec.Space.initial
  | rtt.Space.Handshake => QuicSpec.Space.handshake
  | rtt.Space.Application => QuicSpec.Space.appData : QuicSpec.Space)

/-! ## Facts about the RTT model the proofs go through -/

private theorem highest_mem (packets : List RttSpec.Quic.Packet) (best : Option RttSpec.Quic.Packet)
    (p : RttSpec.Quic.Packet) (found : packets.foldl QuicRttFacts.highestStep best = some p) :
    p ∈ packets ∨ best = some p := by
  induction packets generalizing best with
  | nil => exact Or.inr found
  | cons record rest ih =>
    rcases ih (QuicRttFacts.highestStep best record) found with inRest | fromStep
    · exact Or.inl (List.mem_cons_of_mem _ inRest)
    · cases best with
      | none =>
        simp only [QuicRttFacts.highestStep] at fromStep
        exact Or.inl (by rw [← Option.some_inj.mp fromStep]; exact List.mem_cons_self)
      | some kept =>
        simp only [QuicRttFacts.highestStep] at fromStep
        split at fromStep
        · exact Or.inr fromStep
        · exact Or.inl (by rw [← Option.some_inj.mp fromStep]; exact List.mem_cons_self)

private structure ModelSampleHit (ack : RttSpec.Quic.Ack) (value : Nat)
    (p : RttSpec.Quic.Packet) : Prop where
  member : p ∈ ack.newly
  numbered : p.number = ack.largest
  sent_le : p.sentAt ≤ ack.receivedAt
  recv_le : ack.receivedAt ≤ ack.processedAt
  value_eq : value = (if !ack.confirmed && ack.delayedForKeys then ack.receivedAt else ack.processedAt) - p.sentAt

private theorem model_sample_some (ack : RttSpec.Quic.Ack) (value : Nat)
    (taken : RttSpec.Quic.sample ack = some value) :
    ack.newly.any (·.eliciting) = true ∧ ∃ p, ModelSampleHit ack value p := by
  rw [QuicRttFacts.sample_form] at taken
  split at taken
  · simp at taken
  rename_i chronology
  split at taken
  · simp at taken
  rename_i eliciting
  refine ⟨by simpa using eliciting, ?_⟩
  cases hbest : ack.newly.foldl QuicRttFacts.highestStep none with
  | none => simp [hbest] at taken
  | some p =>
    have member : p ∈ ack.newly := by
      rcases highest_mem ack.newly none p hbest with h | h
      · exact h
      · simp at h
    simp only [hbest, Option.map_some, QuicRttFacts.timing] at taken
    split at taken
    · simp at taken
    rename_i numbered
    split at taken
    · simp at taken
    split at taken
    · simp at taken
    rename_i sentBefore
    refine ⟨p, ModelSampleHit.mk member (by simpa using numbered) (by omega) (by omega) ?_⟩
    split at taken <;> rename_i delayed
    · simp only [Option.some_inj] at taken
      simp [delayed, taken]
    · simp only [Option.some_inj] at taken
      simp only [Bool.not_eq_true] at delayed
      simp [delayed, taken]

private theorem rows_any_eliciting (rows : List (Option (U64 × rtt.Packet))) :
    (QuicRttAck.packetRows rows).any (·.eliciting) =
      rows.any (fun row => row.any fun entry => entry.2.eliciting) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    cases row with
    | none => simpa [QuicRttAck.packetRows] using ih
    | some entry =>
      simp only [QuicRttAck.packetRows, List.filterMap_cons, Option.map_some, List.any_cons,
        Option.any_some] at ih ⊢
      rw [← ih]
      rfl

private theorem mem_rows (rows : List (Option (U64 × rtt.Packet))) (p : RttSpec.Quic.Packet)
    (member : p ∈ QuicRttAck.packetRows rows) :
    ∃ key record, some (key, record) ∈ rows ∧ p = QuicRttProofs.packet key record := by
  obtain ⟨row, inRows, hrow⟩ := List.mem_filterMap.mp member
  cases row with
  | none => simp at hrow
  | some entry =>
    exact ⟨entry.1, entry.2, inRows, (Option.some_inj.mp hrow).symm⟩

private theorem rows_nonempty (rows : List (Option (U64 × rtt.Packet)))
    (occupied : rows.any Option.isSome = true) : (QuicRttAck.packetRows rows).isEmpty = false := by
  induction rows with
  | nil => simp at occupied
  | cons row rest ih =>
    cases row with
    | none =>
      simp only [List.any_cons, Option.isSome_none, Bool.false_or] at occupied
      simpa [QuicRttAck.packetRows] using ih occupied
    | some entry => simp [QuicRttAck.packetRows]

/-! ## RTT samples (RFC 9002 5.1) -/

/-- An RTT sample `sample` takes from an ACK, with the ACK's newly acknowledged
packets summarized by the crate's own pass over them, is one RFC 9002 5.1
allows: the ACK newly acknowledges at least one ack-eliciting packet
(`RttSampleOk`, a MUST), and it newly acknowledges the largest acknowledged
packet (`RttSampleRecommended`, a SHOULD). The sample is `latestRtt` of that
packet's send time: the ACK's arrival time when processing waited for keys
before the handshake was confirmed (5.3), else when it was processed. -/
theorem rtt_sample_rfc {N : Usize} (ack : rtt.Ack N) (acknowledged : rtt.Acknowledged)
    (folded : table.Table.fold rtt.Newly.Insts.Fictionet_coreTableFoldU64PacketAcknowledged
      ack.newly () (rtt.Acknowledged.mk false none) = ok acknowledged) :
    rtt.sample ack acknowledged ⦃ result =>
      ∀ value, result = some value →
        RttSampleOk (ack.newly.rows.val.any fun row => row.any fun entry => entry.2.eliciting) true ∧
        RttSampleRecommended
          (ack.newly.rows.val.any fun row => row.any fun entry => entry.1 == ack.largest) true ∧
        ∃ record, some (ack.largest, record) ∈ ack.newly.rows.val ∧
          (value.val : Rat) = latestRtt
            (match ack.confirmation, ack.keys with
              | rtt.Confirmation.Unconfirmed, rtt.Keys.Awaited => (ack.received_at.val : Rat)
              | _, _ => (ack.processed_at.val : Rat))
            (record.sent_at.val : Rat) ⦄ := by
  have summary := QuicRttAck.stats_spec ack
  rw [folded, spec_ok] at summary
  obtain ⟨result, hr, hrv⟩ := TableProofs.ok_of_spec (QuicRttAck.sample_spec ack acknowledged summary)
  rw [hr, spec_ok]
  intro value hv
  subst hv
  have taken : RttSpec.Quic.sample (QuicRttAck.observation ack) = some value.val := by
    rw [← hrv]
    rfl
  obtain ⟨eliciting, p, hhit⟩ := model_sample_some _ _ taken
  have member := hhit.member
  have numbered := hhit.numbered
  have sentBefore := hhit.sent_le
  have ordered := hhit.recv_le
  have hvalue := hhit.value_eq
  simp only [QuicRttAck.observation] at eliciting member numbered sentBefore ordered hvalue
  rw [rows_any_eliciting] at eliciting
  obtain ⟨key, record, inRows, hp⟩ := mem_rows _ p member
  subst hp
  simp only [QuicRttProofs.packet] at numbered sentBefore hvalue
  have sameKey : key = ack.largest := (UScalar.eq_equiv key ack.largest).mpr numbered
  subst sameKey
  refine ⟨fun _ => eliciting, fun _ => ?_, ?_⟩
  · exact List.any_eq_true.mpr ⟨some (ack.largest, record), inRows, by simp⟩
  · refine ⟨record, inRows, ?_⟩
    have processedBefore : record.sent_at.val ≤ ack.processed_at.val := Nat.le_trans sentBefore ordered
    cases hc : ack.confirmation <;> cases hk : ack.keys <;>
      simp only [hc, hk, QuicRttAck.confirmationView, QuicRttAck.keysView, Bool.not_false,
        Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hvalue ⊢ <;>
      rw [hvalue, latestRtt] <;>
      first
        | exact Nat.cast_sub sentBefore
        | exact Nat.cast_sub processedBefore

/-! ## min_rtt and the adjusted sample (RFC 9002 5.2 and 5.3) -/

/-- `Quic::update` records the sample as latest_rtt and sets min_rtt as
RFC 9002 5.2 says (`MinRttAfterSample`): to the sample on the first one, to
the lesser of min_rtt and the sample on every other. -/
theorem rtt_min_rfc (before : rtt.Quic) (policies : rtt.Choice) (numberSpace : rtt.Space)
    (confirmed : Bool) (sampleValue : U64) (delay : U128) (cap : U64) :
    rtt.Quic.update before policies numberSpace confirmed sampleValue delay cap ⦃ after =>
      MinRttAfterSample (if before.sampled then some (before.minimum.val : Rat) else none)
        (sampleValue.val : Rat) (after.minimum.val : Rat) ∧
      after.latest.val = sampleValue.val ∧ after.sampled = true ⦄ := by
  obtain ⟨after, ha, hav⟩ := TableProofs.ok_of_spec
    (QuicRttProofs.update_spec before policies numberSpace confirmed sampleValue delay cap)
  rw [ha, spec_ok]
  have hmin := congrArg RttSpec.Quic.State.minimum hav
  have hlatest := congrArg RttSpec.Quic.State.latest hav
  have hsampled := congrArg RttSpec.Quic.State.sampled hav
  simp only [QuicRttProofs.state] at hmin hlatest hsampled
  unfold RttSpec.Quic.update at hmin hlatest hsampled
  cases hb : before.sampled
  · simp only [hb, QuicRttProofs.state, Bool.not_false, ↓reduceIte] at hmin hlatest hsampled
    refine ⟨?_, hlatest, hsampled⟩
    simp only [MinRttAfterSample, Bool.false_eq_true, ↓reduceIte]
    exact_mod_cast hmin
  · simp only [hb, QuicRttProofs.state, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmin hlatest hsampled
    split at hmin <;> split at hlatest <;> split at hsampled <;>
      simp only at hmin hlatest hsampled <;>
      refine ⟨?_, hlatest, hsampled⟩ <;>
      simp only [MinRttAfterSample, ↓reduceIte] <;>
      rw [hmin] <;> exact Nat.cast_min _ _

/-- The value `adjusted_value` gives for a sample `value` that is `gap` above
min_rtt is the adjusted RTT of RFC 9002 5.3 (`adjustedRtt`): the sample less
the acknowledgment delay when that leaves it at least min_rtt, else the
sample. -/
theorem adjusted_rtt_rfc (value gap : U64) (delay : U128) (withinSample : gap.val ≤ value.val) :
    rtt.adjusted_value value gap delay ⦃ result =>
      (result.val : Rat) = adjustedRtt (value.val : Rat) ((value.val - gap.val : Nat) : Rat)
        (delay.val : Rat) ⦄ := by
  obtain ⟨result, hr, hrv⟩ := TableProofs.ok_of_spec
    (QuicRttProofs.adjusted_value_spec value gap delay withinSample)
  rw [hr, spec_ok, hrv, adjustedRtt, Nat.cast_sub withinSample]
  by_cases small : delay.val ≤ gap.val
  · have fits : (value.val : Rat) - gap.val + delay.val ≤ value.val := by
      have : (delay.val : Rat) ≤ gap.val := by exact_mod_cast small
      linarith
    simp only [small, fits, ↓reduceIte]
    exact Nat.cast_sub (Nat.le_trans small withinSample)
  · have over : ¬ ((value.val : Rat) - gap.val + delay.val ≤ value.val) := by
      have : (gap.val : Rat) < delay.val := by exact_mod_cast Nat.lt_of_not_le small
      linarith
    simp only [small, over, ↓reduceIte]

/-- The acknowledgment delay `used_delay` subtracts is one RFC 9002 5.3
allows (`AckDelayUsedOk`): the lesser of the reported delay and
max_ack_delay once the handshake is confirmed, the reported delay before,
and zero for an Initial ACK when the endpoint chose to ignore it. Before
the handshake is confirmed it uses the reported delay, not limited by
max_ack_delay (`AckDelayUsedRecommended`). -/
theorem ack_delay_used_rfc (policies : rtt.Choice) (numberSpace : rtt.Space) (confirmed : Bool)
    (delay : U128) (cap : U64) :
    rtt.used_delay policies numberSpace confirmed delay cap ⦃ used =>
      AckDelayUsedOk confirmed (match numberSpace with | rtt.Space.Initial => true | _ => false)
        (delay.val : Rat) (cap.val : Rat) (used.val : Rat) ∧
      AckDelayUsedRecommended confirmed (match numberSpace with | rtt.Space.Initial => true | _ => false)
        (delay.val : Rat) (used.val : Rat) ⦄ := by
  obtain ⟨used, hu, huv⟩ := TableProofs.ok_of_spec
    (QuicRttProofs.used_delay_spec policies numberSpace confirmed delay cap)
  rw [hu, spec_ok, huv]
  cases numberSpace <;> cases confirmed <;> cases hi : policies.ignore_initial_delay <;>
    simp [RttSpec.Quic.usedDelay, QuicRttProofs.choice, QuicRttProofs.space, AckDelayUsedOk,
      AckDelayUsedRecommended, hi, Nat.cast_min]

/-- `Quic::refresh_minimum` sets min_rtt to the newest RTT sample it is
given, as RFC 9002 5.2 recommends once persistent congestion is
established (`MinRttAfterPersistentCongestion`): "Endpoints SHOULD set the
min_rtt to the newest RTT sample after persistent congestion is
established." -/
theorem min_rtt_reset_rfc (before : rtt.Quic) (newest : U64) :
    rtt.Quic.refresh_minimum before newest ⦃ after =>
      MinRttAfterPersistentCongestion (newest.val : Rat) (after.minimum.val : Rat) ⦄ := by
  apply spec_mono (QuicRttProofs.refresh_spec before newest)
  intro after ha
  have hmin := congrArg RttSpec.Quic.State.minimum ha
  simp only [QuicRttProofs.state, RttSpec.Quic.refreshMinimum] at hmin
  simp only [MinRttAfterPersistentCongestion]
  exact_mod_cast hmin

/-! ## The probe timeout (RFC 9002 6.2) -/

private theorem period_floor (g s v x : Nat) (count : Nat) :
    (g : Rat) ≤ ((s : Rat) + max (4 * (v : Rat)) (g : Rat) + (x : Rat)) * ((2 ^ count : Nat) : Rat) := by
  have one : (1 : Rat) ≤ ((2 ^ count : Nat) : Rat) := by exact_mod_cast Nat.one_le_two_pow
  have base : (g : Rat) ≤ (s : Rat) + max (4 * (v : Rat)) (g : Rat) + (x : Rat) := by
    have := le_max_right (4 * (v : Rat)) (g : Rat)
    have : (0 : Rat) ≤ s := Nat.cast_nonneg s
    have : (0 : Rat) ≤ x := Nat.cast_nonneg x
    linarith
  have nonneg : (0 : Rat) ≤ (s : Rat) + max (4 * (v : Rat)) (g : Rat) + (x : Rat) :=
    le_trans (Nat.cast_nonneg g) base
  calc (g : Rat) ≤ (s : Rat) + max (4 * (v : Rat)) (g : Rat) + (x : Rat) := base
    _ = ((s : Rat) + max (4 * (v : Rat)) (g : Rat) + (x : Rat)) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left one nonneg

/-- A probe deadline `Quic::pto` gives, for a space whose timer may be armed
(Application Data only once the handshake is confirmed, RFC 9002 6.2.1), is
the start plus the PTO period of 6.2.1 (`ptoPeriod`: smoothed_rtt plus the
larger of 4 rttvar and kGranularity, plus max_ack_delay for Application
Data, doubled for each backoff), and that period is at least kGranularity
(`PtoPeriodOk`). -/
theorem pto_rfc (before : rtt.Quic) (cfg : rtt.Config) (numberSpace : rtt.Space) (confirmed : Bool)
    (cap idle start : U64) (positive : 0 < cfg.granularity.val)
    (armable : numberSpace = rtt.Space.Application → confirmed = true) :
    rtt.Quic.pto before cfg numberSpace confirmed cap idle start ⦃ outcome =>
      ∀ time, outcome = rtt.TimerOutcome.Deadline time →
        (time.val : Rat) = (start.val : Rat) +
          ptoPeriod (cfg.granularity.val : Rat) (cap.val : Rat)
            ⟨(before.minimum.val : Rat), (before.smoothed.val : Rat), (before.variation.val : Rat)⟩
            (spaceOf numberSpace) before.count.val ∧
        PtoPeriodOk (cfg.granularity.val : Rat)
          (ptoPeriod (cfg.granularity.val : Rat) (cap.val : Rat)
            ⟨(before.minimum.val : Rat), (before.smoothed.val : Rat), (before.variation.val : Rat)⟩
            (spaceOf numberSpace) before.count.val) ⦄ := by
  have valid : (QuicRttProofs.config cfg).Valid := by
    simpa [RttSpec.Quic.Config.Valid, QuicRttProofs.config] using positive
  obtain ⟨outcome, ho, hov⟩ := TableProofs.ok_of_spec
    (QuicRttTimers.pto_spec before cfg numberSpace confirmed cap idle start valid)
  rw [ho, spec_ok]
  intro time hdeadline
  subst hdeadline
  rw [QuicRttFacts.pto_form] at hov
  simp only [RttProofs.outcome] at hov
  split at hov
  · have htime := RttSpec.TimerOutcome.deadline.inj hov
    refine ⟨?_, ?_⟩
    · rw [htime]
      cases numberSpace
      · simp [QuicRttFacts.base, QuicRttProofs.config, QuicRttProofs.state, QuicRttProofs.space,
          ptoPeriod]
      · simp [QuicRttFacts.base, QuicRttProofs.config, QuicRttProofs.state, QuicRttProofs.space,
          ptoPeriod]
      · have hc := armable rfl
        simp [QuicRttFacts.base, QuicRttProofs.config, QuicRttProofs.state, QuicRttProofs.space,
          ptoPeriod, hc]
    · simp only [PtoPeriodOk, ptoPeriod]
      cases numberSpace
      · simpa using period_floor cfg.granularity.val before.smoothed.val before.variation.val 0 before.count.val
      · simpa using period_floor cfg.granularity.val before.smoothed.val before.variation.val 0 before.count.val
      · exact period_floor cfg.granularity.val before.smoothed.val before.variation.val cap.val before.count.val
  · cases hov

/-- The PTO backoff (RFC 9002 6.2.1). `Quic::expire`, below the 64
expirations after which no deadline fits a 64-bit clock, takes the backoff
one step up (`PtoCountStep.expire`), which doubles the PTO period
(`ptoPeriod`): "When a PTO timer expires, the PTO backoff MUST be
increased, resulting in the PTO period being set to twice its current
value." `Quic::receive` of an ACK that newly acknowledges packets resets
the backoff, or keeps it at a client not yet sure the server validated its
address (`PtoCountStep.ackReset`, `PtoCountStep.ackKeep`); it never raises
it. -/
theorem pto_backoff_rfc :
    (∀ (before : rtt.Quic), before.count.val < 64 →
      rtt.Quic.expire before ⦃ after =>
        (∀ role validated, PtoCountStep role validated before.count.val after.count.val) ∧
        ∀ granularity maxAckDelay estimator space,
          ptoPeriod granularity maxAckDelay estimator space after.count.val =
            2 * ptoPeriod granularity maxAckDelay estimator space before.count.val ⦄) ∧
    (∀ {N : Usize} (before : rtt.Quic) (policies : rtt.Choice) (ack : rtt.Ack N),
      ack.newly.rows.val.any Option.isSome = true →
      rtt.Quic.receive before policies ack ⦃ after =>
        PtoCountStep
          (match ack.role with | rtt.Role.Client => QuicSpec.Role.client | rtt.Role.Server => .server)
          (match ack.peer_validation with
            | rtt.PeerValidation.Pending => false | rtt.PeerValidation.Complete => true)
          before.count.val after.count.val ∧
        after.count.val ≤ before.count.val ⦄) := by
  refine ⟨fun before room => ?_, fun {N} before policies ack occupied => ?_⟩
  · have bounded : (QuicRttProofs.state before).Bounded := by
      have h1 := before.latest.hBounds
      have h2 := before.minimum.hBounds
      have h3 := before.smoothed.hBounds
      have h4 := before.variation.hBounds
      simp only [UScalarTy.U64_numBits_eq] at h1 h2 h3 h4
      simp only [RttSpec.Quic.State.Bounded, QuicRttProofs.state, RttSpec.clockLimit]
      omega
    obtain ⟨after, ha, hav⟩ := TableProofs.ok_of_spec (QuicRttProofs.expire_spec before bounded)
    rw [ha, spec_ok]
    have hcount := congrArg RttSpec.Quic.State.count hav
    simp only [QuicRttProofs.state, RttSpec.Quic.expireWithin] at hcount
    have step : after.count.val = before.count.val + 1 := by omega
    refine ⟨fun role validated => by rw [step]; exact PtoCountStep.expire, ?_⟩
    intro granularity maxAckDelay estimator space
    simp only [ptoPeriod, step, pow_succ]
    push_cast
    ring
  · obtain ⟨after, ha, hav⟩ := TableProofs.ok_of_spec (QuicRttAck.receive_spec before policies ack)
    rw [ha, spec_ok]
    have hcount := congrArg RttSpec.Quic.State.count hav
    simp only [QuicRttProofs.state, RttSpec.Quic.receive] at hcount
    rw [QuicRttFacts.count_form] at hcount
    have nonempty : (RttSpec.Quic.newlyAcknowledged (QuicRttAck.observation ack)).isEmpty = false := by
      simpa [RttSpec.Quic.newlyAcknowledged, QuicRttAck.observation] using
        rows_nonempty ack.newly.rows.val occupied
    rw [nonempty] at hcount
    cases hrole : ack.role <;> cases hpeer : ack.peer_validation <;>
      simp only [QuicRttAck.observation, hrole, hpeer, QuicRttAck.clientView,
        QuicRttAck.peerValidationView, Bool.not_false, Bool.not_true, Bool.true_and, Bool.or_false,
        Bool.or_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hcount ⊢
    · rw [hcount]; exact ⟨PtoCountStep.ackKeep rfl rfl, le_refl _⟩
    · rw [hcount]; exact ⟨PtoCountStep.ackReset (Or.inr rfl), Nat.zero_le _⟩
    · rw [hcount]; exact ⟨PtoCountStep.ackReset (Or.inl rfl), Nat.zero_le _⟩
    · rw [hcount]; exact ⟨PtoCountStep.ackReset (Or.inl rfl), Nat.zero_le _⟩

/-! ## Arming the PTO timer (RFC 9002 6.2.1 and Appendix A.8) -/

/-- One candidate of the PTO timer choice of the RTT model, as
`RttSpec.Quic.arm` folds it (the same function, by definition). -/
private def pickStep (cfg : RttSpec.Quic.Config) (st : RttSpec.Quic.State) (confirmed : Bool) (delay : Nat)
    (selected : Option (RttSpec.Quic.Space × Nat)) (candidate : RttSpec.Quic.TimerCandidate) :
    Option (RttSpec.Quic.Space × Nat) :=
  if !RttSpec.Quic.eligibleTimer confirmed candidate then selected else
  let time := candidate.lastSent + RttSpec.Quic.pto cfg st candidate.space confirmed delay
  match selected with
  | none => some (candidate.space, time)
  | some (_, earlier) => if time < earlier then some (candidate.space, time) else selected

private theorem arm_eq (cfg : RttSpec.Quic.Config) (st : RttSpec.Quic.State) (confirmed : Bool) (delay : Nat)
    (loss : Option Nat) (candidates : List RttSpec.Quic.TimerCandidate) :
    RttSpec.Quic.arm cfg st confirmed delay loss candidates =
      if loss.isSome then none else candidates.foldl (pickStep cfg st confirmed delay) none := rfl

private theorem pick_cases (cfg : RttSpec.Quic.Config) (st : RttSpec.Quic.State) (confirmed : Bool) (delay : Nat)
    (selected : Option (RttSpec.Quic.Space × Nat)) (candidate : RttSpec.Quic.TimerCandidate) :
    pickStep cfg st confirmed delay selected candidate = selected ∨
      (RttSpec.Quic.eligibleTimer confirmed candidate = true ∧
        pickStep cfg st confirmed delay selected candidate =
          some (candidate.space, candidate.lastSent + RttSpec.Quic.pto cfg st candidate.space confirmed delay)) := by
  unfold pickStep
  by_cases eligible : RttSpec.Quic.eligibleTimer confirmed candidate = true
  · simp only [eligible, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases selected with
    | none => exact Or.inr ⟨by simp [eligible], rfl⟩
    | some kept =>
      obtain ⟨_, earlier⟩ := kept
      dsimp only
      split
      · exact Or.inr ⟨by simp [eligible], rfl⟩
      · exact Or.inl rfl
  · simp only [Bool.not_eq_true] at eligible
    simp [eligible]

private theorem fold_pick (cfg : RttSpec.Quic.Config) (st : RttSpec.Quic.State) (confirmed : Bool) (delay : Nat)
    (candidates : List RttSpec.Quic.TimerCandidate) (selected : Option (RttSpec.Quic.Space × Nat))
    (chosen : RttSpec.Quic.Space × Nat)
    (picked : candidates.foldl (pickStep cfg st confirmed delay) selected = some chosen) :
    selected = some chosen ∨ ∃ c ∈ candidates, RttSpec.Quic.eligibleTimer confirmed c = true ∧
      chosen = (c.space, c.lastSent + RttSpec.Quic.pto cfg st c.space confirmed delay) := by
  induction candidates generalizing selected with
  | nil => exact Or.inl picked
  | cons c rest ih =>
    rcases ih (pickStep cfg st confirmed delay selected c) picked with first | ⟨c', member, eligible, hc⟩
    · rcases pick_cases cfg st confirmed delay selected c with same | ⟨eligible, hc⟩
      · rw [same] at first
        exact Or.inl first
      · rw [hc] at first
        exact Or.inr ⟨c, List.mem_cons_self, eligible, (Option.some_inj.mp first).symm⟩
    · exact Or.inr ⟨c', List.mem_cons_of_mem _ member, eligible, hc⟩

private theorem mem_candidates (rows : List (Option (rtt.Space × U64))) (c : RttSpec.Quic.TimerCandidate)
    (member : c ∈ QuicRttTimers.candidateRows rows) :
    ∃ sp last, some (sp, last) ∈ rows ∧ c = ⟨QuicRttProofs.space sp, last.val⟩ := by
  obtain ⟨row, inRows, hrow⟩ := List.mem_filterMap.mp member
  cases row with
  | none => simp at hrow
  | some entry => exact ⟨entry.1, entry.2, inRows, (Option.some_inj.mp hrow).symm⟩

private theorem space_inj (a b : rtt.Space) (same : QuicRttProofs.space a = QuicRttProofs.space b) : a = b := by
  cases a <;> cases b <;> simp_all [QuicRttProofs.space]

set_option quotPrecheck false in
local notation:max "timerOf " r:max => (match r with
  | some (rtt.ArmOutcome.Deadline sp time) => some (spaceOf sp, ((UScalar.val time : Nat) : Rat))
  | _ => none : Option (QuicSpec.Space × Rat))

/-- `Quic::arm` chooses the PTO timer as RFC 9002 6.2.1 and Appendix A.8
say, given the time of the last ack-eliciting packet of each space with
ack-eliciting packets in flight (`candidates`). It sets none while a timer
for time threshold loss detection is set ("The PTO timer MUST NOT be set if
a timer is set for time threshold loss detection"), none for Application
Data before the handshake is confirmed ("An endpoint MUST NOT set its PTO
timer for the Application Data packet number space until the handshake is
confirmed"), and the timer it sets expires at the space's last
ack-eliciting packet plus the space's PTO period (`PtoTimerValue`, with the
periods of `ptoPeriod`), for every sender state those candidates describe. -/
theorem pto_arm_rfc (before : rtt.Quic) (cfg : rtt.Config) (confirmed : Bool) (cap : U64)
    (loss : Option U64) (candidates : table.Table rtt.Space U64 3#usize) (idle : U64)
    (positive : 0 < cfg.granularity.val) :
    rtt.Quic.arm before cfg confirmed cap loss candidates idle ⦃ result =>
      (loss.isSome = true → result = none) ∧
      (∀ time, timerOf result = some (QuicSpec.Space.appData, time) → confirmed = true) ∧
      ∀ (s : PtoState) (now : Rat),
        (∀ sp last, some (sp, last) ∈ candidates.rows.val →
          s.ackElicitingInFlight (spaceOf sp) = true ∧
          s.lastAckElicitingSent (spaceOf sp) = some (last.val : Rat)) →
        PtoTimerValue s
          (fun space => ptoPeriod (cfg.granularity.val : Rat) (cap.val : Rat)
            ⟨(before.minimum.val : Rat), (before.smoothed.val : Rat), (before.variation.val : Rat)⟩
            space before.count.val)
          now (timerOf result) ⦄ := by
  have valid : (QuicRttProofs.config cfg).Valid := by
    simpa [RttSpec.Quic.Config.Valid, QuicRttProofs.config] using positive
  obtain ⟨result, hr, hrv⟩ := TableProofs.ok_of_spec
    (QuicRttTimers.arm_spec before cfg confirmed cap loss candidates idle valid)
  rw [hr, spec_ok]
  unfold RttSpec.Quic.armWithin at hrv
  rw [arm_eq] at hrv
  have picked : ∀ sp time, result = some (rtt.ArmOutcome.Deadline sp time) →
      ∃ last, some (sp, last) ∈ candidates.rows.val ∧
        (sp = rtt.Space.Application → confirmed = true) ∧
        time.val = last.val + RttSpec.Quic.pto (QuicRttProofs.config cfg) (QuicRttProofs.state before)
          (QuicRttProofs.space sp) confirmed cap.val := by
    intro sp time hres
    rw [hres] at hrv
    cases hl : loss with
    | some l => simp [hl] at hrv
    | none =>
      simp only [hl, Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        Option.map_some] at hrv
      cases hf : (QuicRttTimers.candidateRows candidates.rows.val).foldl
          (pickStep (QuicRttProofs.config cfg) (QuicRttProofs.state before) confirmed cap.val) none with
      | none => simp [hf] at hrv
      | some chosen =>
        rw [hf] at hrv
        obtain ⟨ysp, ytime⟩ := chosen
        simp only [Option.map_some, Option.some_inj, QuicRttTimers.outcome] at hrv
        split at hrv
        · injection hrv with hsp htime
          rcases fold_pick _ _ _ _ _ _ _ hf with none' | ⟨c, member, eligible, hc⟩
          · simp at none'
          · obtain ⟨sp', last, inRows, hcand⟩ := mem_candidates _ c member
            subst hcand
            simp only [Prod.mk.injEq] at hc
            obtain ⟨hysp, hytime⟩ := hc
            have same : sp = sp' := space_inj _ _ (by rw [hsp, hysp])
            subst same
            refine ⟨last, inRows, fun happ => ?_, by rw [htime, hytime]⟩
            subst happ
            simpa [RttSpec.Quic.eligibleTimer, QuicRttProofs.space] using eligible
        · cases hrv
  refine ⟨fun hl => ?_, fun time happ => ?_, fun s now hs => ?_⟩
  · cases hloss : loss with
    | none => simp [hloss] at hl
    | some l =>
      rw [hloss] at hrv
      simp only [Option.map_some, Option.isSome_some, ↓reduceIte, Option.map_none,
        Option.map_eq_none_iff] at hrv
      exact hrv
  · cases hres : result with
    | none => simp [hres] at happ
    | some o =>
      cases o with
      | Lifetime t => simp [hres] at happ
      | Deadline sp t =>
        obtain ⟨last, -, hconf, -⟩ := picked sp t hres
        cases sp <;> simp [hres] at happ
        exact hconf rfl
  · intro sp t ht
    cases hres : result with
    | none => simp [hres] at ht
    | some o =>
      cases o with
      | Lifetime x => simp [hres] at ht
      | Deadline sp' time =>
        obtain ⟨last, inRows, hconf, htime⟩ := picked sp' time hres
        simp only [hres, Option.some_inj, Prod.mk.injEq] at ht
        obtain ⟨hsp, ht⟩ := ht
        subst hsp
        subst ht
        obtain ⟨inFlight, lastSent⟩ := hs sp' last inRows
        refine Or.inl ⟨inFlight, last.val, lastSent, ?_⟩
        rw [htime]
        cases sp'
        · simp [RttSpec.Quic.pto, QuicRttProofs.config, QuicRttProofs.state, QuicRttProofs.space, ptoPeriod]
        · simp [RttSpec.Quic.pto, QuicRttProofs.config, QuicRttProofs.state, QuicRttProofs.space, ptoPeriod]
        · have hc := hconf rfl
          simp [RttSpec.Quic.pto, QuicRttProofs.config, QuicRttProofs.state, QuicRttProofs.space,
            ptoPeriod, hc]

/-! ## The initial RTT (RFC 9002 6.2.2) -/

/-- The default configuration's initial RTT is 333 ms, and a configuration
made with a remembered RTT uses that RTT, as RFC 9002 6.2.2 recommends
(`InitialRttRecommended`): "Resumed connections over the same network MAY
use the previous connection's final smoothed RTT value as the resumed
connection's initial RTT. When no previous RTT is available, the initial
RTT SHOULD be set to 333 milliseconds." -/
theorem initial_rtt_rfc :
    (rtt.Config.Insts.CoreDefaultDefault.default ⦃ cfg =>
      InitialRttRecommended none (cfg.initial_rtt.val : Rat) ⦄) ∧
    (∀ (resumed granularity : U64), rtt.Config.new resumed granularity ⦃ made =>
      ∀ cfg, made = some cfg → InitialRttRecommended (some (resumed.val : Rat)) (cfg.initial_rtt.val : Rat) ⦄) := by
  refine ⟨?_, fun resumed granularity => ?_⟩
  · apply spec_mono QuicRttProofs.config_default_spec
    intro cfg hcfg
    have hi := congrArg RttSpec.Quic.Config.initialRtt hcfg
    simp only [QuicRttProofs.config] at hi
    exact Or.inr ⟨rfl, by exact_mod_cast hi⟩
  · apply spec_mono (QuicRttProofs.config_new_spec resumed granularity)
    intro made hmade cfg hc
    subst hc
    split at hmade
    · simp at hmade
    · simp only [Option.map_some, Option.some_inj] at hmade
      have hi := congrArg RttSpec.Quic.Config.initialRtt hmade
      simp only [QuicRttProofs.config] at hi
      exact Or.inl (by congr 1; exact_mod_cast hi.symm)

end QuicRttRfc
