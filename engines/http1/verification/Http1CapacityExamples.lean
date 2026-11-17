import Http1EngineSpec

/-! RFC 9112 9.3.2 and 9.5: a valid pipeline can exceed every fixed queue
bound if the receiver keeps consuming heads without admission. These are runs
of the existing reference spec, not an implementation or a memory theorem.
Temporary pressure needs backpressure, rather than a new HTTP error status.
The request's wire meaning is checked by Http1Spec.ex_recv. -/

namespace HttpSpec.CapacityExamples

private def request : Request := Http1Spec.exRequest

private theorem no_close : option request.headers "close" = false := by decide

private theorem no_fault : faultyReuse request.version request.headers true = false := by decide

private theorem not_connect : (request.method == bytes "CONNECT") = false := by decide

private theorem persistent : Persists request.version request.headers true := by
  have hv : request.version.atLeast11 = true := by decide
  simp [Persists, no_close, hv]

private theorem receive_shape (s : State) :
    (receiveRequest s request .none true).server = s.server ∧
    (receiveRequest s request .none true).read = .head ∧
    (receiveRequest s request .none true).stopRequests = s.stopRequests ∧
    (receiveRequest s request .none true).live = s.live ∧
    (receiveRequest s request .none true).pending.length = s.pending.length + 1 ∧
    (receiveRequest s request .none true).user.length = s.user.length + 2 := by
  simp [receiveRequest, active, emit, emptyBody, afterRequest, exchange,
    no_fault, no_close, not_connect]

def pipeline : Nat → State
  | 0 => initial true
  | n + 1 => receiveRequest (pipeline n) request .none true

theorem pipeline_shape (n : Nat) :
    (pipeline n).server = true ∧ (pipeline n).read = .head ∧
    (pipeline n).stopRequests = false ∧ (pipeline n).live = true ∧
    (pipeline n).pending.length = n ∧ (pipeline n).user.length = 2 * n := by
  induction n with
  | zero => simp [pipeline, initial]
  | succ n ih =>
    obtain ⟨hserver, _, hstop, hlive, hpending, huser⟩ := ih
    obtain ⟨hs, hr, ht, hl, hp, hu⟩ := receive_shape (pipeline n)
    refine ⟨hs.trans hserver, hr, ht.trans hstop, hl.trans hlive, ?_, ?_⟩
    · rw [pipeline, hp, hpending]
    · rw [pipeline, hu, huser]; omega

theorem pipeline_step (cfg : Config) (facts : ApplicationFacts) (n : Nat) :
    Transition cfg facts (pipeline n) (.requestHead request .none) .silent (pipeline (n + 1)) := by
  obtain ⟨hserver, hread, hstop, hlive, _⟩ := pipeline_shape n
  exact .move _ _ _ hlive (.serverHead _ _ _ true hserver hread hstop rfl rfl persistent
    (by decide) (by decide) rfl)

def pipeline_run (cfg : Config) (facts : ApplicationFacts) : Run cfg facts where
  state := pipeline
  input := fun _ => .requestHead request .none
  observation := fun _ => .silent
  start := ⟨true, none, rfl⟩
  step := pipeline_step cfg facts

theorem pipeline_reachable (cfg : Config) (facts : ApplicationFacts) (n : Nat) :
    Interface.Reachable cfg facts (pipeline n) := by
  induction n with
  | zero => exact .start true none
  | succ n ih => exact .step ih (pipeline_step cfg facts n)

theorem pending_exceeds (cfg : Config) (facts : ApplicationFacts) (bound : Nat) :
    ∃ s, Interface.Reachable cfg facts s ∧ bound < s.pending.length := by
  refine ⟨pipeline (bound + 1), pipeline_reachable cfg facts _, ?_⟩
  rw [(pipeline_shape _).2.2.2.2.1]
  omega

theorem user_exceeds (cfg : Config) (facts : ApplicationFacts) (bound : Nat) :
    ∃ s, Interface.Reachable cfg facts s ∧ bound < s.user.length := by
  refine ⟨pipeline (bound + 1), pipeline_reachable cfg facts _, ?_⟩
  rw [(pipeline_shape _).2.2.2.2.2]
  omega

#print axioms pipeline_run
#print axioms pending_exceeds
#print axioms user_exceeds

end HttpSpec.CapacityExamples
