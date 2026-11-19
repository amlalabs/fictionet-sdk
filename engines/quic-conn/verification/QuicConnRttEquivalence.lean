import QuicConnEngineSpec

/-!
# QUIC RTT estimates and PTO against the shared RTT specification

`QuicConnSpec.initialRtt` is now the shared `RttSpec.Quic.initial` and
`QuicConnSpec.PtoPeriod` the shared `RttSpec.Quic.pto` (core's `rtt-spec`),
both at `rttConfig`: a 333 ms initial RTT and a 1 ms timer granularity. The
engine's `Rtt` keeps no PTO backoff; `Rtt.shared` adds one and
`Rtt.ofShared` drops it. The definitions they had before are kept here,
unchanged, under `QuicConnSpec.Before`, with a proof that each equals its
replacement on every input. Nothing else imports this file.

Kept as the engine's own, with bridges:

* `RttUpdate` stays the engine's relation: it names the two RFC 9002
  section 5.3 MAY choices as alternatives, where the shared `Quic.update`
  takes them as an explicit `Quic.Choice`. `rttUpdate_iff_shared` proves
  they are the same: an update is allowed exactly when it is the shared
  update under some choice, for every backoff count. Both take rttvar from
  the old smoothed_rtt (the verified correction to RFC 9002 section 5.3).
* `ResetDeadline` stays. RFC 9002 section 6.2.2 requires that "the PTO and
  loss detection timers MUST be reset" when Initial or Handshake keys are
  discarded; only the Appendix A.11 pseudocode, which is an example, sets
  pto_count to 0. The engine therefore allows any backoff after a key
  discard and requires zero only after a Retry (section 6.3), while the
  shared `Quic.discardKeys` is the one choice that clears it.
  `resetDeadline_iff` restates `ResetDeadline` with its PTO alternative
  named (`PtoArmed`), and `resetDeadline_discardKeys` shows the shared
  choice is always one the engine allows, after a Retry as well.
* `LossDelay` (RFC 9002 section 6.1.2) has no shared counterpart; the shared
  package leaves loss detection to the engine.
-/

namespace QuicConnSpec.Before

open QuicConnSpec

/-- `initialRtt` as it was. -/
def initialRtt : Rtt := ⟨false, 0, 0, 333, 167⟩

/-- `PtoPeriod` as it was. -/
def PtoPeriod (rtt : Rtt) (space : Space) (confirmed : Bool) (maxAckDelay count : Nat) : Nat :=
  (rtt.smoothed + max (4 * rtt.variance) 1 +
    if space = .application ∧ confirmed = true then maxAckDelay else 0) * 2^count

end QuicConnSpec.Before

namespace QuicConnSpec.RttEquivalence

open QuicConnSpec

theorem initialRtt_eq : Before.initialRtt = initialRtt := rfl

theorem ptoPeriod_eq (rtt : Rtt) (space : Space) (confirmed : Bool) (maxAckDelay count : Nat) :
    Before.PtoPeriod rtt space confirmed maxAckDelay count =
      PtoPeriod rtt space confirmed maxAckDelay count := by
  cases space <;> cases confirmed <;> rfl

theorem ofShared_shared (rtt : Rtt) (count : Nat) : Rtt.ofShared (rtt.shared count) = rtt := rfl

/-- The shared update of sampled estimates, spelled out. -/
private theorem update_sampled (latest minimum smoothed variance count : Nat)
    (choice : RttSpec.Quic.Choice) (space : Space) (confirmed : Bool) (sample delay maxAckDelay : Nat) :
    Rtt.ofShared (RttSpec.Quic.update (Rtt.shared ⟨true, latest, minimum, smoothed, variance⟩ count)
      choice space.shared confirmed sample delay maxAckDelay) =
    (let used := RttSpec.Quic.usedDelay choice space.shared confirmed delay maxAckDelay
     if (!confirmed && choice.skipUndercut && decide (sample < min minimum sample + used)) = true then
       ⟨true, sample, min minimum sample, smoothed, variance⟩
     else
       let adjusted := if min minimum sample + used ≤ sample then sample - used else sample
       ⟨true, sample, min minimum sample, (7 * smoothed + adjusted) / 8,
         (3 * variance + (smoothed - adjusted) + (adjusted - smoothed)) / 4⟩) := by
  simp only [RttSpec.Quic.update, Rtt.shared, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> rename_i first <;> split <;> rename_i second
  · rfl
  · exact absurd first second
  · exact absurd second first
  · simp only [Rtt.ofShared, RttSpec.Quic.adjusted, RttSpec.distance, Nat.add_assoc]

private theorem usedDelay_le (choice : RttSpec.Quic.Choice) (space : RttSpec.Quic.Space)
    (delay maxAckDelay : Nat) :
    RttSpec.Quic.usedDelay choice space false delay maxAckDelay ≤ delay := by
  unfold RttSpec.Quic.usedDelay
  split <;> simp

/-- Bridge: the engine's estimator relation is the shared update under some
choice of the two section 5.3 MAYs, for any backoff count. -/
theorem rttUpdate_iff_shared (rtt : Rtt) (space : Space) (sample delay maxAckDelay : Nat)
    (confirmed : Bool) (next : Rtt) (count : Nat) :
    RttUpdate rtt space sample delay maxAckDelay confirmed next ↔
      ∃ choice, next = Rtt.ofShared (RttSpec.Quic.update (rtt.shared count) choice
        space.shared confirmed sample delay maxAckDelay) := by
  obtain ⟨sampled, latest, minimum, smoothed, variance⟩ := rtt
  constructor
  · intro h
    cases h with
    | first fresh =>
      simp only at fresh
      subst fresh
      exact ⟨{}, rfl⟩
    | later isSampled ignore choice =>
      rename_i ignoreInitial used
      simp only at isSampled
      subst isSampled
      refine ⟨{ ignoreInitialDelay := ignoreInitial }, ?_⟩
      have usedEq : RttSpec.Quic.usedDelay { ignoreInitialDelay := ignoreInitial } space.shared
          confirmed delay maxAckDelay = used := by
        subst choice
        unfold RttSpec.Quic.usedDelay
        cases ignoreInitial with
        | false => simp
        | true =>
          have := ignore rfl
          subst this
          simp [Space.shared]
      rw [update_sampled]
      dsimp only
      simp only [usedEq, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | skip isSampled unconfirmed undercut =>
      simp only at isSampled undercut
      subst isSampled unconfirmed
      refine ⟨{ skipUndercut := true }, ?_⟩
      have usedEq : RttSpec.Quic.usedDelay { skipUndercut := true } space.shared false delay
          maxAckDelay = delay := by
        simp [RttSpec.Quic.usedDelay]
      rw [update_sampled]
      dsimp only
      split
      · rfl
      · rename_i kept
        simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq, usedEq] at kept
        exact absurd undercut kept
  · rintro ⟨choice, rfl⟩
    cases sampled with
    | false => exact .first rfl
    | true =>
      rw [update_sampled]
      dsimp only
      split
      · rename_i undercut
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at undercut
        obtain ⟨⟨unconfirmed, _⟩, below⟩ := undercut
        subst unconfirmed
        have := usedDelay_le choice space.shared delay maxAckDelay
        exact .skip rfl rfl (by simp only; omega)
      · have ignore : (decide (space = .initial) && choice.ignoreInitialDelay) = true →
            space = .initial := by
          intro h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact h.1
        have usedEq : RttSpec.Quic.usedDelay choice space.shared confirmed delay maxAckDelay =
            if (decide (space = .initial) && choice.ignoreInitialDelay) = true then 0
            else if confirmed then min delay maxAckDelay else delay := by
          unfold RttSpec.Quic.usedDelay
          cases space <;> simp [Space.shared]
        exact RttUpdate.later (ignoreInitial := decide (space = .initial) && choice.ignoreInitialDelay)
          (used := RttSpec.Quic.usedDelay choice space.shared confirmed delay maxAckDelay)
          rfl ignore usedEq

/-- The PTO alternative of `ResetDeadline`, word for word, at backoff
`count`. -/
def PtoArmed (s : Machine) (rtt : Rtt) (deadline count : Nat) : Prop :=
  (∃ space number record, s.discarded space = false ∧ s.sent space number = some record ∧
    record.acknowledged = false ∧ record.lost = false ∧ record.frames.any Eliciting = true ∧
    (space = .application → s.phase = .confirmed) ∧
    (∀ other later, s.sent space other = some later → later.acknowledged = false →
      later.lost = false → later.frames.any Eliciting = true → later.time ≤ record.time) ∧
    deadline = record.time + PtoPeriod rtt space (decide (s.phase = .confirmed))
      ((s.parameters.map (·.maxAckDelay)).getD 25) count) ∨
  (s.role = .client ∧ ¬ ElicitingInFlight s ∧
    deadline = s.now + PtoPeriod rtt .handshake false 0 count)

/-- The loss-time alternative of `ResetDeadline`, word for word. -/
def LossArmed (s : Machine) (rtt : Rtt) (deadline : Nat) : Prop :=
  ∃ space number record, s.discarded space = false ∧ s.sent space number = some record ∧
    record.acknowledged = false ∧ record.lost = false ∧ InFlight record.frames ∧
    (∃ later, number < later ∧ s.peerAcked space later = true) ∧
    deadline = record.time + LossDelay rtt

theorem resetDeadline_iff (fresh : Prop) (s : Machine) (rtt : Rtt) (deadline : Nat) :
    ResetDeadline fresh s rtt deadline ↔
      LossArmed s rtt deadline ∨ ∃ count, (fresh → count = 0) ∧ PtoArmed s rtt deadline count :=
  Iff.rfl

/-- The shared key discard clears the backoff and keeps the estimates. -/
theorem discardKeys_shared (rtt : Rtt) (count : Nat) :
    RttSpec.Quic.discardKeys (rtt.shared count) = rtt.shared 0 ∧
      Rtt.ofShared (RttSpec.Quic.discardKeys (rtt.shared count)) = rtt :=
  ⟨rfl, rfl⟩

/-- Bridge: a timer rearmed after the shared key discard (backoff cleared, RFC
9002 Appendix A.11) is always one `ResetDeadline` allows, whether or not the
reset follows a Retry. -/
theorem resetDeadline_discardKeys (fresh : Prop) (s : Machine) (rtt : Rtt) (deadline count : Nat)
    (armed : PtoArmed s rtt deadline (RttSpec.Quic.discardKeys (rtt.shared count)).count) :
    ResetDeadline fresh s rtt deadline :=
  .inr ⟨0, fun _ => rfl, armed⟩

end QuicConnSpec.RttEquivalence
