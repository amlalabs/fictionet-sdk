import DhcpEngineSpec

/-! # A candidate lease exists only while requesting or rebooting

`CandidatePhase a`: a spec client state holds a candidate lease (an ACK
waiting for its address probe, RFC 2131 section 4.4.1) only in REQUESTING
or REBOOTING. Every `ClientTimer`, `ClientPump`, `ClientInputStep`,
`ClientOperation` and `ClientTransition` keeps it, and every run has it.

The translated `input` dispatches on the phase first, while the spec's
`actionable` tests the candidate before the phase. With this fact the two
orders agree: no BOUND, RENEWING, REBINDING or INFORMING state holds a
candidate. Spec only: nothing here imports the translation. -/

namespace DhcpClient

open DhcpEngineSpec

/-- A candidate exists only while requesting or rebooting. -/
def CandidatePhase (a : ClientState) : Prop :=
  a.candidate.isSome = true → a.phase = .requesting ∨ a.phase = .rebooting

theorem candidatePhase_none {a : ClientState} (h : a.candidate = none) : CandidatePhase a := by
  intro hs; rw [h] at hs; cases hs

theorem candidatePhase_start : CandidatePhase {} := candidatePhase_none rfl

theorem restart_candidate (r : Entropy) (s : ClientState) (d : Nat) :
    (restartClient r s d).candidate = none := rfl

theorem candidatePhase_restart (r : Entropy) (s : ClientState) (d : Nat) :
    CandidatePhase (restartClient r s d) := candidatePhase_none rfl

/-- Outside REQUESTING and REBOOTING the state has no candidate. -/
theorem CandidatePhase.none_of {a : ClientState} (h : CandidatePhase a)
    (hr : a.phase ≠ .requesting) (hb : a.phase ≠ .rebooting) : a.candidate = none := by
  cases hc : a.candidate with
  | none => rfl
  | some x =>
    rcases h (by simp [hc]) with e | e
    · exact absurd e hr
    · exact absurd e hb

/-- A due timer other than the two expiries runs with no candidate. -/
theorem CandidatePhase.timer_none {c : ClientConfig} {a : ClientState} {k : TimerKind}
    (h : CandidatePhase a) (hk : timerKind c a = some k) (he : k ≠ .expire)
    (hc : k ≠ .candidateExpire) : a.candidate = none := by
  cases hx : a.candidate with
  | none => rfl
  | some x =>
    exfalso
    rcases h (by simp [hx]) with hp | hp <;>
    · unfold timerKind at hk
      simp only [hx, hp, Option.isSome_some, beq_self_eq_true] at hk
      split_ifs at hk <;> simp_all

theorem retry_candidate (c : ClientConfig) (r : Entropy) (s : ClientState) :
    (retryClient c r s).candidate = s.candidate := by
  unfold retryClient
  cases c.retransmissionIdentifiers <;> simp only [] <;>
    (split <;> simp [scheduleRetry, scheduleRenewal, emitClient])

theorem giveUp_candidate (c : ClientConfig) (r : Entropy) (s : ClientState) :
    (giveUpClient c r s).candidate = s.candidate ∨ (giveUpClient c r s).candidate = none := by
  unfold giveUpClient
  split
  · exact Or.inl rfl
  · split
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact Or.inr rfl

theorem candidatePhase_timer {c : ClientConfig} {r : Entropy} {a a' : ClientState}
    (h : CandidatePhase a) (ht : ClientTimer c r a a') : CandidatePhase a' := by
  cases ht with
  | expire l hk hl => exact candidatePhase_restart r _ 0
  | candidateExpire hk => exact candidatePhase_restart r _ 0
  | renew l hk hl =>
    apply candidatePhase_none
    have := h.timer_none hk (by decide) (by decide)
    simp [beginRenewal, scheduleRenewal, emitClient, newTransaction, this]
  | rebind l hk hl =>
    apply candidatePhase_none
    have := h.timer_none hk (by decide) (by decide)
    simp [beginRenewal, scheduleRenewal, emitClient, newTransaction, this]
  | choose o hk _ _ _ _ =>
    apply candidatePhase_none
    have := h.timer_none hk (by decide) (by decide)
    simp [chooseOffer, scheduleRetry, emitClient, this]
  | rejectOffers hk _ _ =>
    apply candidatePhase_none
    have := h.timer_none hk (by decide) (by decide)
    rw [retry_candidate]
    exact this
  | start hk _ =>
    apply candidatePhase_none
    have := h.timer_none hk (by decide) (by decide)
    unfold startClient
    split <;> simp [scheduleRetry, emitClient, newTransaction, this]
  | retry hk _ =>
    apply candidatePhase_none
    have := h.timer_none hk (by decide) (by decide)
    rw [retry_candidate]
    exact this
  | giveUp hk _ =>
    apply candidatePhase_none
    have := h.timer_none hk (by decide) (by decide)
    rcases giveUp_candidate c r a with e | e
    · rw [e]; exact this
    · exact e

theorem candidatePhase_pump {c : ClientConfig} {r : Entropy} {a a' : ClientState}
    (h : CandidatePhase a) (hp : ClientPump c r a a') : CandidatePhase a' := by
  induction hp with
  | done => exact h
  | full => exact h
  | step =>
    rename_i ht _ ih
    exact ih (candidatePhase_timer h ht)

theorem candidatePhase_advance {c : ClientConfig} {r : Entropy} {ms : Nat} {a a' : ClientState}
    (h : CandidatePhase a) (hp : ClientAdvance c r ms a a') : CandidatePhase a' := by
  cases hp with
  | current hp => exact candidatePhase_pump (a := { a with now := a.now + ms }) h hp

theorem candidatePhase_input {c : ClientConfig} {r : Entropy} {a a' : ClientState} {m : Message}
    (h : CandidatePhase a) (hi : ClientInputStep c r a m a') : CandidatePhase a' := by
  cases hi with
  | discard => exact h
  | offer _ hp => exact h
  | inform _ hp =>
    apply candidatePhase_none
    exact h.none_of (by rw [hp]; decide) (by rw [hp]; decide)
  | nak => exact candidatePhase_restart r _ 0
  | ack l _ _ _ _ _ =>
    unfold CandidatePhase acceptAck
    split
    · split
      · intro hs; simp [expireClient, restartClient] at hs
      · intro hs; simp [restartClient] at hs
    · simp only
      split
      · rename_i hp
        intro _
        simpa using hp
      · intro hs; simp at hs

theorem candidatePhase_boot (r : Entropy) (s : ClientState) (saved : Option Lease) :
    CandidatePhase (bootClient r s saved) := by
  apply candidatePhase_none
  unfold bootClient
  cases saved with
  | none => rfl
  | some l => simp only; split <;> rfl

theorem candidatePhase_operation {c : ClientConfig} {r : Entropy} {a a' : ClientState}
    {x : ClientAction} {o : ClientObservation}
    (h : CandidatePhase a) (ho : ClientOperation c r a x o a') : CandidatePhase a' := by
  cases ho with
  | tick hp => exact candidatePhase_advance h hp
  | receive hp _ hi => exact candidatePhase_input (candidatePhase_pump h hp) hi
  | fullReceive hp => exact candidatePhase_pump h hp
  | clear hp => exact candidatePhase_none rfl
  | conflict hp => exact candidatePhase_restart r _ _
  | fullProbe hp => exact candidatePhase_pump h hp
  | staleProbe hp => exact candidatePhase_pump h hp
  | boot hp => exact candidatePhase_boot r _ _
  | changed hp => exact candidatePhase_boot r _ _
  | inform hp hs =>
    apply candidatePhase_none
    have := (candidatePhase_pump h hp).none_of (by rw [hs]; decide) (by rw [hs]; decide)
    simp [startInform, scheduleRetry, emitClient, newTransaction, this]
  | early hp hb =>
    apply candidatePhase_none
    have := (candidatePhase_pump h hp).none_of (by rw [hb]; decide) (by rw [hb]; decide)
    simp [beginRenewal, scheduleRenewal, emitClient, newTransaction, this]
  | release => exact candidatePhase_none rfl
  | busy hp => exact candidatePhase_pump h hp
  | drainEmpty => exact h
  | drain => exact h

theorem candidatePhase_transition {c : ClientConfig} {r : Entropy} {a a' : ClientState}
    {x : ClientAction} {o : ClientObservation}
    (h : CandidatePhase a) (ht : ClientTransition c r a x o a') : CandidatePhase a' := by
  cases ht with
  | step ho hp => exact candidatePhase_pump (candidatePhase_operation h ho) hp

/-- Every state a run reaches has `CandidatePhase`. -/
theorem candidatePhase_run {c : ClientConfig} {r : Entropy} {xs os} {a : ClientState}
    (h : ClientRun c r xs os a) : CandidatePhase a := by
  induction h with
  | nil => exact candidatePhase_start
  | append =>
    rename_i ht ih
    exact candidatePhase_transition ih ht

end DhcpClient

#print axioms DhcpClient.candidatePhase_transition
#print axioms DhcpClient.candidatePhase_run
