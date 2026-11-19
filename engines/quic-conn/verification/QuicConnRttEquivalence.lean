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
* The key discard. `discard` now clears the backoff (`ptoCount := 0`, RFC
  9002 Appendix A.11, an engine choice: section 6.2.2 only resets the
  timers), which is the shared `Quic.discardKeys`; `discardKeys_shared`
  shows that one keeps the estimates. The old `ResetDeadline`, which allowed
  any backoff, is gone with the recovery neighbor.
* `LossDelay` (RFC 9002 section 6.1.2) has no shared counterpart; the shared
  package leaves loss detection to the engine.
* The PTO timer. `PtoAt`/`PtoDue` (RFC 9002 section 6.2.1, Appendix A.8)
  against the shared `Quic.arm` over the engine's candidates
  (`ptoCandidates`): `arm_sound`, `arm_complete`, `pto_due_arm`. The loss
  timer takes priority in both (`arm_loss`); the client anti-deadlock PTO
  (section 6.2.2.1) is the engine's own (`arm_anti_deadlock`).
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

/-- The shared key discard clears the backoff and keeps the estimates. -/
theorem discardKeys_shared (rtt : Rtt) (count : Nat) :
    RttSpec.Quic.discardKeys (rtt.shared count) = rtt.shared 0 ∧
      Rtt.ofShared (RttSpec.Quic.discardKeys (rtt.shared count)) = rtt :=
  ⟨rfl, rfl⟩

/-! ## The PTO timer against the shared `arm` (RFC 9002 section 6.2.1, Appendix A.8)

The engine states the PTO time as a relation (`PtoAt`) and the expiry as the
earliest one (`PtoDue`). Core's `RttSpec.Quic.arm` computes it from a list of
candidates, with the loss timer first. With the candidates the engine's state
gives (`ptoCandidates`), the two agree: what `arm` selects is a `PtoAt` time,
the earliest (`arm_sound`); every `PtoAt` time is at or after it
(`arm_complete`); an expired PTO is exactly an `arm` deadline at or before now
(`pto_due_arm`). Two cases sit outside `arm` and are the engine's own: a
pending loss time (core takes it as `lossTimer` and arms no PTO, `arm_loss`),
and the client's anti-deadlock PTO of RFC 9002 section 6.2.2.1, which runs
from `timerSet` with no packet in flight and which `arm` never selects
(`arm_anti_deadlock`). -/

/-- One step of `RttSpec.Quic.arm`'s fold. -/
def armStep (cfg : RttSpec.Quic.Config) (before : RttSpec.Quic.State) (confirmed : Bool)
    (maxAckDelay : Nat) (selected : Option (RttSpec.Quic.Space × Nat))
    (candidate : RttSpec.Quic.TimerCandidate) : Option (RttSpec.Quic.Space × Nat) :=
  if !RttSpec.Quic.eligibleTimer confirmed candidate then selected else
  let deadline := candidate.lastSent + RttSpec.Quic.pto cfg before candidate.space confirmed maxAckDelay
  match selected with
  | none => some (candidate.space, deadline)
  | some (_, earlier) =>
    if deadline < earlier then some (candidate.space, deadline) else selected

theorem arm_fold (cfg : RttSpec.Quic.Config) (before : RttSpec.Quic.State) (confirmed : Bool)
    (maxAckDelay : Nat) (candidates : List RttSpec.Quic.TimerCandidate) :
    RttSpec.Quic.arm cfg before confirmed maxAckDelay none candidates =
      candidates.foldl (armStep cfg before confirmed maxAckDelay) none := rfl

section Fold

variable {cfg : RttSpec.Quic.Config} {before : RttSpec.Quic.State} {confirmed : Bool}
  {maxAckDelay : Nat}

/-- A candidate's absolute deadline. -/
def candidateDeadline (cfg : RttSpec.Quic.Config) (before : RttSpec.Quic.State) (confirmed : Bool)
    (maxAckDelay : Nat) (c : RttSpec.Quic.TimerCandidate) : Nat :=
  c.lastSent + RttSpec.Quic.pto cfg before c.space confirmed maxAckDelay

theorem arm_step_some {acc : Option (RttSpec.Quic.Space × Nat)} {c : RttSpec.Quic.TimerCandidate}
    {sp : RttSpec.Quic.Space} {d : Nat}
    (h : armStep cfg before confirmed maxAckDelay acc c = some (sp, d)) :
    (acc = some (sp, d) ∨ (RttSpec.Quic.eligibleTimer confirmed c = true ∧ c.space = sp ∧
        candidateDeadline cfg before confirmed maxAckDelay c = d)) ∧
      (∀ x, acc = some x → d ≤ x.2) ∧
      (RttSpec.Quic.eligibleTimer confirmed c = true →
        d ≤ candidateDeadline cfg before confirmed maxAckDelay c) := by
  unfold armStep at h
  cases el : RttSpec.Quic.eligibleTimer confirmed c with
  | false =>
      simp only [el, Bool.not_false, ↓reduceIte] at h
      subst h
      exact ⟨.inl rfl, fun x e => (by cases e; exact Nat.le_refl _), fun e => (by cases e)⟩
  | true =>
      simp only [el, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases acc with
      | none =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨.inr ⟨rfl, rfl, rfl⟩, fun x e => (by cases e), fun _ => Nat.le_refl _⟩
      | some y =>
          obtain ⟨y1, y2⟩ := y
          simp only at h
          split at h
          · rename_i lt
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨.inr ⟨rfl, rfl, rfl⟩, fun x e => (by cases e; exact Nat.le_of_lt lt),
              fun _ => Nat.le_refl _⟩
          · rename_i ge
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨.inl rfl, fun x e => (by cases e; exact Nat.le_refl _),
              fun _ => by unfold candidateDeadline; omega⟩

theorem arm_step_none {acc : Option (RttSpec.Quic.Space × Nat)} {c : RttSpec.Quic.TimerCandidate}
    (h : armStep cfg before confirmed maxAckDelay acc c = none) :
    acc = none ∧ RttSpec.Quic.eligibleTimer confirmed c = false := by
  unfold armStep at h
  cases el : RttSpec.Quic.eligibleTimer confirmed c with
  | false => simp only [el, Bool.not_false, ↓reduceIte] at h; exact ⟨h, rfl⟩
  | true =>
      simp only [el, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases acc with
      | none => simp at h
      | some y => obtain ⟨y1, y2⟩ := y; simp only at h; split at h <;> simp at h

/-- What the fold selects: the accumulator, or an eligible candidate, no later
than the accumulator and than every eligible candidate. -/
theorem arm_fold_some (l : List RttSpec.Quic.TimerCandidate) :
    ∀ (acc : Option (RttSpec.Quic.Space × Nat)) (sp : RttSpec.Quic.Space) (d : Nat),
      l.foldl (armStep cfg before confirmed maxAckDelay) acc = some (sp, d) →
      (acc = some (sp, d) ∨ ∃ c ∈ l, RttSpec.Quic.eligibleTimer confirmed c = true ∧ c.space = sp ∧
          candidateDeadline cfg before confirmed maxAckDelay c = d) ∧
        (∀ x, acc = some x → d ≤ x.2) ∧
        ∀ c ∈ l, RttSpec.Quic.eligibleTimer confirmed c = true →
          d ≤ candidateDeadline cfg before confirmed maxAckDelay c := by
  induction l with
  | nil =>
      intro acc sp d h
      simp only [List.foldl_nil] at h
      subst h
      exact ⟨.inl rfl, fun x e => (by cases e; exact Nat.le_refl _), fun c m => (by cases m)⟩
  | cons c l ih =>
      intro acc sp d h
      rw [List.foldl_cons] at h
      obtain ⟨found, below, all⟩ := ih _ sp d h
      cases step : armStep cfg before confirmed maxAckDelay acc c with
      | none =>
          obtain ⟨accNone, notEl⟩ := arm_step_none step
          rw [step] at found below
          rcases found with e | ⟨c', m, rest⟩
          · cases e
          refine ⟨.inr ⟨c', List.mem_cons_of_mem _ m, rest⟩, fun x e => (by rw [accNone] at e; cases e), ?_⟩
          intro c'' m'' el''
          rcases List.mem_cons.mp m'' with rfl | m''
          · rw [notEl] at el''; cases el''
          · exact all c'' m'' el''
      | some y =>
          obtain ⟨y1, y2⟩ := y
          obtain ⟨yFound, yBelow, yAll⟩ := arm_step_some step
          rw [step] at found below
          have dle : d ≤ y2 := below _ rfl
          refine ⟨?_, ?_, ?_⟩
          · rcases found with e | far
            · simp only [Option.some.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, rfl⟩ := e
              rcases yFound with e' | near
              · exact .inl e'
              · exact .inr ⟨c, List.mem_cons_self .., near⟩
            · obtain ⟨c', m, rest⟩ := far
              exact .inr ⟨c', List.mem_cons_of_mem _ m, rest⟩
          · intro x e
            exact Nat.le_trans dle (yBelow x e)
          · intro c'' m'' el''
            rcases List.mem_cons.mp m'' with rfl | m''
            · exact Nat.le_trans dle (yAll el'')
            · exact all c'' m'' el''

/-- The fold selects nothing only from nothing, with no eligible candidate. -/
theorem arm_fold_none (l : List RttSpec.Quic.TimerCandidate) :
    ∀ (acc : Option (RttSpec.Quic.Space × Nat)),
      l.foldl (armStep cfg before confirmed maxAckDelay) acc = none →
      acc = none ∧ ∀ c ∈ l, RttSpec.Quic.eligibleTimer confirmed c = false := by
  induction l with
  | nil => intro acc h; exact ⟨h, fun c m => (by cases m)⟩
  | cons c l ih =>
      intro acc h
      rw [List.foldl_cons] at h
      obtain ⟨stepNone, rest⟩ := ih _ h
      obtain ⟨accNone, notEl⟩ := arm_step_none stepNone
      refine ⟨accNone, fun c' m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact notEl
      · exact rest c' m

end Fold

open Classical in
/-- RFC 9002 Appendix A.8 (GetPtoTimeAndSpace): the engine's timer candidates
in core's form, one for each kept space with an ack-eliciting packet in
flight, at its last ack-eliciting send time. Core's `arm` drops the
Application candidate before confirmation itself (`eligibleTimer`). -/
noncomputable def ptoCandidates (s : Machine) : List RttSpec.Quic.TimerCandidate :=
  [Space.initial, .handshake, .application].filterMap fun sp =>
    if s.discarded sp = false ∧ ElicitingIn s sp then
      (s.lastEliciting sp).map fun last => ⟨sp.shared, last⟩
    else none

theorem mem_pto_candidates {s : Machine} {c : RttSpec.Quic.TimerCandidate} :
    c ∈ ptoCandidates s ↔ ∃ sp last, c = ⟨sp.shared, last⟩ ∧ s.discarded sp = false ∧
      ElicitingIn s sp ∧ s.lastEliciting sp = some last := by
  unfold ptoCandidates
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨sp, -, h⟩
    split at h
    · rename_i cond
      cases e : s.lastEliciting sp with
      | none => rw [e] at h; cases h
      | some last =>
          rw [e] at h
          simp only [Option.map_some, Option.some.injEq] at h
          exact ⟨sp, last, h.symm, cond.1, cond.2, e⟩
    · cases h
  · rintro ⟨sp, last, rfl, kept, el, e⟩
    refine ⟨sp, by cases sp <;> simp, ?_⟩
    simp [kept, el, e]

/-- The first disjunct of `PtoAt`: the space may have a timer. -/
def EligiblePto (s : Machine) (space : Space) (d : Nat) : Prop :=
  PtoEligible s space ∧ ∃ last, s.lastEliciting space = some last ∧
    d = last + PtoPeriod s.rtt space (decide (s.phase = .confirmed)) (peerMaxAckDelay s) s.ptoCount

theorem eligible_timer_iff (s : Machine) (sp : Space) (last : Nat) :
    RttSpec.Quic.eligibleTimer (decide (s.phase = .confirmed)) ⟨sp.shared, last⟩ = true ↔
      (sp = .application → s.phase = .confirmed) := by
  cases sp <;> simp [RttSpec.Quic.eligibleTimer, Space.shared]

theorem candidate_deadline_eq (s : Machine) (sp : Space) (last : Nat) :
    candidateDeadline rttConfig (s.rtt.shared s.ptoCount) (decide (s.phase = .confirmed))
      (peerMaxAckDelay s) ⟨sp.shared, last⟩ =
      last + PtoPeriod s.rtt sp (decide (s.phase = .confirmed)) (peerMaxAckDelay s) s.ptoCount := rfl

/-- An eligible candidate is a first-disjunct PTO time, and back. -/
theorem candidate_eligible_pto {s : Machine} {c : RttSpec.Quic.TimerCandidate}
    (m : c ∈ ptoCandidates s)
    (el : RttSpec.Quic.eligibleTimer (decide (s.phase = .confirmed)) c = true) :
    ∃ sp, sp.shared = c.space ∧ EligiblePto s sp
      (candidateDeadline rttConfig (s.rtt.shared s.ptoCount) (decide (s.phase = .confirmed))
        (peerMaxAckDelay s) c) := by
  obtain ⟨sp, last, rfl, kept, eli, e⟩ := mem_pto_candidates.mp m
  exact ⟨sp, rfl, ⟨kept, eli, (eligible_timer_iff s sp last).mp el⟩, last, e, rfl⟩

theorem eligible_pto_candidate {s : Machine} {sp : Space} {d : Nat} (h : EligiblePto s sp d) :
    ∃ c ∈ ptoCandidates s, RttSpec.Quic.eligibleTimer (decide (s.phase = .confirmed)) c = true ∧
      c.space = sp.shared ∧
      candidateDeadline rttConfig (s.rtt.shared s.ptoCount) (decide (s.phase = .confirmed))
        (peerMaxAckDelay s) c = d := by
  obtain ⟨⟨kept, eli, app⟩, last, e, rfl⟩ := h
  exact ⟨⟨sp.shared, last⟩, mem_pto_candidates.mpr ⟨sp, last, rfl, kept, eli, e⟩,
    (eligible_timer_iff s sp last).mpr app, rfl, rfl⟩

/-- Where some space may have a timer, or the peer has validated the address,
`PtoAt` is its first disjunct. -/
theorem pto_at_iff {s : Machine} (cover : PeerValidated s ∨ ∃ sp, PtoEligible s sp)
    {space : Space} {d : Nat} :
    PtoAt s space d ↔ Live s.phase ∧ ¬ AmplificationBlocked s ∧ ¬ LossPending s ∧
      EligiblePto s space d := by
  constructor
  · rintro ⟨live, open_, notPending, first | ⟨notValidated, none_, -⟩⟩
    · exact ⟨live, open_, notPending, first⟩
    · rcases cover with v | ⟨sp, el⟩
      · exact absurd v notValidated
      · exact absurd el (none_ sp)
  · rintro ⟨live, open_, notPending, first⟩
    exact ⟨live, open_, notPending, .inl first⟩

/-- The shared `arm` of the engine's state, with no loss timer. -/
noncomputable def armOf (s : Machine) : Option (RttSpec.Quic.Space × Nat) :=
  RttSpec.Quic.arm rttConfig (s.rtt.shared s.ptoCount) (decide (s.phase = .confirmed))
    (peerMaxAckDelay s) none (ptoCandidates s)

/-- RFC 9002 section 6.2.1: what core's `arm` selects is a PTO time of the
engine, of the space it names, and the earliest. -/
theorem arm_sound {s : Machine} (live : Live s.phase) (open_ : ¬ AmplificationBlocked s)
    (notPending : ¬ LossPending s) {csp : RttSpec.Quic.Space} {d : Nat}
    (h : armOf s = some (csp, d)) :
    ∃ sp, sp.shared = csp ∧ PtoAt s sp d ∧ ∀ other d', PtoAt s other d' → d ≤ d' := by
  rw [armOf, arm_fold] at h
  obtain ⟨found, -, all⟩ := arm_fold_some _ none csp d h
  rcases found with e | ⟨c, m, el, space, deadline⟩
  · cases e
  obtain ⟨sp, shared, first⟩ := candidate_eligible_pto m el
  rw [deadline] at first
  have cover : PeerValidated s ∨ ∃ sp, PtoEligible s sp := .inr ⟨sp, first.1⟩
  refine ⟨sp, shared.trans space, (pto_at_iff cover).mpr ⟨live, open_, notPending, first⟩, ?_⟩
  intro other d' at'
  obtain ⟨-, -, -, first'⟩ := (pto_at_iff cover).mp at'
  obtain ⟨c', m', el', -, deadline'⟩ := eligible_pto_candidate first'
  rw [← deadline']
  exact all c' m' el'

/-- Every PTO time of the engine, where some space may have a timer or the
peer has validated the address, is at or after what `arm` selects. -/
theorem arm_complete {s : Machine} (cover : PeerValidated s ∨ ∃ sp, PtoEligible s sp)
    {space : Space} {d : Nat} (at_ : PtoAt s space d) :
    ∃ csp d', armOf s = some (csp, d') ∧ d' ≤ d := by
  obtain ⟨-, -, -, first⟩ := (pto_at_iff cover).mp at_
  obtain ⟨c, m, el, -, deadline⟩ := eligible_pto_candidate first
  cases h : armOf s with
  | none =>
      rw [armOf, arm_fold] at h
      have := (arm_fold_none _ none h).2 c m
      rw [el] at this; cases this
  | some y =>
      obtain ⟨csp, d'⟩ := y
      have h' := h
      rw [armOf, arm_fold] at h'
      obtain ⟨-, -, all⟩ := arm_fold_some _ none csp d' h'
      exact ⟨csp, d', rfl, deadline ▸ all c m el⟩

/-- RFC 9002 sections 6.2.1 and 6.2.4: an expired PTO is exactly an `arm`
deadline at or before now, outside the client anti-deadlock case. -/
theorem pto_due_arm {s : Machine} (live : Live s.phase) (open_ : ¬ AmplificationBlocked s)
    (notPending : ¬ LossPending s) (cover : PeerValidated s ∨ ∃ sp, PtoEligible s sp) :
    (∃ sp, PtoDue s sp) ↔ ∃ csp d, armOf s = some (csp, d) ∧ d ≤ s.now := by
  constructor
  · rintro ⟨sp, d, at_, due, -⟩
    obtain ⟨csp, d', h, le⟩ := arm_complete cover at_
    exact ⟨csp, d', h, Nat.le_trans le due⟩
  · rintro ⟨csp, d, h, due⟩
    obtain ⟨sp, -, at_, earliest⟩ := arm_sound live open_ notPending h
    exact ⟨sp, d, at_, due, earliest⟩

/-- RFC 9002 section 6.1.2 and Appendix A.8: with a loss time pending, core arms
no PTO, and the engine has no PTO time. -/
theorem arm_loss {s : Machine} (pending : LossPending s) (lossTimer : Nat) :
    RttSpec.Quic.arm rttConfig (s.rtt.shared s.ptoCount) (decide (s.phase = .confirmed))
      (peerMaxAckDelay s) (some lossTimer) (ptoCandidates s) = none ∧
      ∀ sp d, ¬ PtoAt s sp d :=
  ⟨rfl, fun _ _ at_ => at_.2.2.1 pending⟩

/-- RFC 9002 section 6.2.2.1: the client's anti-deadlock PTO is the engine's own.
With nothing eligible, core's `arm` selects nothing. -/
theorem arm_anti_deadlock {s : Machine} (none_ : ∀ sp, ¬ PtoEligible s sp) : armOf s = none := by
  cases h : armOf s with
  | none => rfl
  | some y =>
      obtain ⟨csp, d⟩ := y
      rw [armOf, arm_fold] at h
      obtain ⟨found, -, -⟩ := arm_fold_some _ none csp d h
      rcases found with e | ⟨c, m, el, -, -⟩
      · cases e
      obtain ⟨sp, -, first⟩ := candidate_eligible_pto m el
      exact absurd first.1 (none_ sp)

#print axioms arm_sound
#print axioms arm_complete
#print axioms pto_due_arm
#print axioms arm_loss
#print axioms arm_anti_deadlock

end QuicConnSpec.RttEquivalence
