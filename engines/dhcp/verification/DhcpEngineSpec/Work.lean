import DhcpEngineSpec.SpecDone
import DhcpWork

/-! Work in the engine relations. Timer firings are counted explicitly;
the separate wire scanner charges list traversals. These bounds do not
claim that the noncomputable specification models have executable costs. -/

namespace DhcpEngineSpec.Work

set_option maxHeartbeats 2000000

private theorem cleared_retry_quiet (c : ClientConfig) (s : ClientState)
    (kind : timerKind c s = some .retry) :
    timerKind c { s with nextAt := none, tries := s.tries + 1 } = none := by
  simp only [timerKind, reached, Option.any_none, Bool.false_eq_true, ↓reduceIte] at kind ⊢
  grind (splits := 32)

theorem timer_output_growth {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (h : ClientTimer c r s t) : s.outputs.length ≤ t.outputs.length := by
  cases h <;>
    simp only [expireClient, restartClient, beginRenewal, newTransaction,
      chooseOffer, startClient, retryClient, giveUpClient, emitClient,
      scheduleRenewal, scheduleRetry]
  all_goals repeat' split
  all_goals simp

theorem timer_grows_or_quiet {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (h : ClientTimer c r s t) :
    s.outputs.length + 1 ≤ t.outputs.length ∨ timerKind c t = none := by
  cases h
  case candidateExpire kind =>
    right
    simp [restartClient, timerKind, reached]
    omega
  case retry kind room =>
    simp only [retryClient]
    repeat' split
    all_goals first
      | (left; solve | simp [emitClient, scheduleRetry, scheduleRenewal])
      | (right; exact cleared_retry_quiet c s kind)
  case rejectOffers kind rejected room =>
    have phase : s.phase = .selecting := by grind (splits := 32) only [timerKind]
    left
    simp [retryClient, phase, emitClient, scheduleRetry]
  all_goals
    left
    simp only [expireClient, restartClient, beginRenewal, newTransaction,
      chooseOffer, startClient, giveUpClient, emitClient,
      scheduleRenewal, scheduleRetry]
    repeat' split
    all_goals simp

/-- Exactly the timer-pump relation, with one charge for each timer rule. -/
inductive Pump (c : ClientConfig) (r : Entropy) : ClientState → ClientState → Nat → Prop where
  | done (s) : timerKind c s = none → Pump c r s s 0
  | full (s) : ¬ ClientOutputRoom c s →
      timerKind c s ≠ some .expire → timerKind c s ≠ some .candidateExpire →
      timerKind c s ≠ some .renew → timerKind c s ≠ some .rebind → Pump c r s s 0
  | step {s t u k} : ClientTimer c r s t → Pump c r t u k → Pump c r s u (k + 1)

theorem pump_costed {c r s t} (h : ClientPump c r s t) : ∃ k, Pump c r s t k := by
  induction h with
  | done s quiet => exact ⟨0, .done s quiet⟩
  | full s room ex cand renew rebind => exact ⟨0, .full s room ex cand renew rebind⟩
  | step timer _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, .step timer hk⟩

theorem pump_erases {c r s t k} (h : Pump c r s t k) : ClientPump c r s t := by
  induction h with
  | done s quiet => exact .done s quiet
  | full s room ex cand renew rebind => exact .full s room ex cand renew rebind
  | step timer _ ih => exact .step timer ih

theorem quiet_cost {c r s t k} (h : Pump c r s t k) (quiet : timerKind c s = none) :
    k = 0 ∧ t = s := by
  cases h with
  | done => exact ⟨rfl, rfl⟩
  | full => exact ⟨rfl, rfl⟩
  | step timer _ => cases timer <;> simp_all

/-- Every timer firing produces output or ends the pump. No elapsed-time
or retry-history factor occurs in the number of internal firings. -/
theorem pump_work_bound {c r s t k} (h : Pump c r s t k) :
    k + s.outputs.length ≤ t.outputs.length + 1 := by
  induction h with
  | done => omega
  | full => omega
  | step timer tail ih =>
    have mono := timer_output_growth timer
    rcases timer_grows_or_quiet timer with grows | quiet
    · omega
    · have zero := quiet_cost tail quiet
      rcases zero with ⟨zero, same⟩
      subst same
      omega

/-- From any reachable client state, one pump takes at most the configured
output capacity plus one timer firing. This includes the silent expiry of
a candidate and timers that cannot emit in an incomplete raw state. -/
theorem reachable_pump_bound {c r actions observations s t}
    (run : ClientRun c r actions observations s) (pump : ClientPump c r s t) :
    ∃ k, Pump c r s t k ∧ k ≤ c.outputCapacity + 1 := by
  obtain ⟨k, hk⟩ := pump_costed pump
  have bound := pump_work_bound hk
  have output := ClientOutputBound.output_bounded run
  refine ⟨k, hk, ?_⟩
  have preserved := ClientOutputBound.pump_charge pump output
  unfold ClientOutputBound.charge at preserved
  omega

/-- `serverTick` maps bindings and filters offers exactly once. Expiry
tests and record updates are fixed work per row; elapsed milliseconds do
not cause any replay loop. This counts those row visits, not byte copies
inside other server operations. -/
def normalizationWork (s : ServerState) : Nat :=
  1 + s.bindings.length + s.offers.length

theorem server_normalization_bound {c r now committed unavailable actions observations s}
    (run : ServerRun c r now committed unavailable actions observations s) (ms : Nat) :
    ServerTransition c r s (.tick ms) .consumed (serverTick s ms) ∧
    normalizationWork s ≤
      1 + committed.length + (c.pools.flatMap (·.addresses)).length + c.offerCapacity := by
  have memory := SpecDone.server_memory_bound run
  exact ⟨.tick s ms, by unfold normalizationWork; omega⟩

/-- The recommended strategy evaluates a power only before the fourth
doubling. At and after saturation it has constant work even if the peer
never answers and the retry counter continues to grow. -/
theorem retry_center_saturates (attempt : Nat) (h : 4 ≤ attempt) :
    retryCenter attempt = 64000 := by
  simp [retryCenter, show ¬ attempt < 4 by omega]

#print axioms timer_grows_or_quiet
#print axioms pump_work_bound
#print axioms reachable_pump_bound
#print axioms server_normalization_bound
#print axioms retryCenter_eq

end DhcpEngineSpec.Work
