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

/-! RFC 9112 9.5: the reference runs above still describe the peer's legal
pipeline. The bounded interface takes only transitions whose effects fit;
pressure delays a pull and does not diagnose that pipeline as malformed. -/

theorem initial_fits (cfg : Config) (server : Bool) (recovery : Option Recovery) :
    QueueFits cfg (initial server recovery) := by
  simp [QueueFits, initial]

private theorem receive_transport (s : State) (persist : Bool) :
    (receiveRequest s request .none persist).transport = s.transport := by
  simp [receiveRequest, active, emit, emptyBody]

private theorem receive_pending (s : State) (persist : Bool) :
    (receiveRequest s request .none persist).pending.length = s.pending.length + 1 := by
  simp [receiveRequest, active, emit]

private theorem pipeline_transport (n : Nat) : (pipeline n).transport = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [pipeline, receive_transport] using ih

theorem pipeline_fits_iff (cfg : Config) (n : Nat) :
    QueueFits cfg (pipeline n) ↔ n ≤ cfg.queues.pending ∧ 2 * n ≤ cfg.queues.user := by
  obtain ⟨_, _, _, _, hp, hu⟩ := pipeline_shape n
  simp [QueueFits, hp, hu, pipeline_transport]

theorem pipeline_admitted (cfg : Config) (facts : ApplicationFacts) (n : Nat)
    (hp : n + 1 ≤ cfg.queues.pending) (hu : 2 * (n + 1) ≤ cfg.queues.user) :
    Admitted cfg facts (pipeline n) (.requestHead request .none) .silent (pipeline (n + 1)) :=
  ⟨pipeline_step cfg facts n, (pipeline_fits_iff cfg _).mpr ⟨hp, hu⟩⟩

theorem pipeline_full (cfg : Config) (facts : ApplicationFacts) (n : Nat)
    (hn : cfg.queues.pending ≤ n) :
    ¬ Interface.Admissible cfg facts (pipeline n) (.requestHead request .none) := by
  rintro ⟨o, t, ht, hfit⟩
  cases ht with
  | move _ _ _ hm =>
    cases hm
    have hp := hfit.1
    rw [receive_pending, (pipeline_shape n).2.2.2.2.1] at hp
    omega

theorem full_stops_pull (cfg : Config) (facts : ApplicationFacts) (n : Nat)
    (hn : cfg.queues.pending ≤ n) :
    ¬ InputRoom cfg facts (pipeline n) (.requestHead request .none) := by
  intro h
  have hf := h _ _ (pipeline_step cfg facts n)
  have hp := (pipeline_fits_iff cfg _).mp hf
  omega

theorem admitted_run_fits (cfg : Config) (facts : ApplicationFacts) {s t : State}
    {xs : List (Input × Observation)} (hs : QueueFits cfg s)
    (h : AdmittedRun cfg facts s xs t) : QueueFits cfg t := by
  induction h with
  | nil => exact hs
  | cons ht _ ih => exact ih ht.2

theorem drop_user_fits (cfg : Config) (s : State) (n : Nat) (h : QueueFits cfg s) :
    QueueFits cfg { s with user := s.user.drop n } := by
  refine ⟨h.1, ?_, h.2.2⟩
  have := h.2.1
  simp only [List.length_drop]
  omega

theorem drain_user_fits (cfg : Config) (s : State) (h : QueueFits cfg s) :
    QueueFits cfg { s with user := s.user.drop 1 } := drop_user_fits cfg s 1 h

theorem drain_transport_fits (cfg : Config) (s : State) (h : QueueFits cfg s) :
    QueueFits cfg { s with transport := s.transport.drop 1 } := by
  refine ⟨h.1, h.2.1, ?_⟩
  have := h.2.2
  simp only [List.length_drop]
  omega

private def smallConfig : Config :=
  { queues := ⟨1, 5, 4, by decide, by decide, by decide⟩ }

/-- A real admitted run accepts the first request and drains both events. -/
theorem first_request_run (facts : ApplicationFacts) :
    AdmittedRun smallConfig facts (initial true)
      [(.requestHead request .none, .silent),
       (.drainUser, .user (pipeline 1).user.head?),
       (.drainUser, .user ((pipeline 1).user.drop 1).head?)]
      { pipeline 1 with user := (pipeline 1).user.drop 2 } := by
  have hf := (pipeline_fits_iff smallConfig 1).mpr ⟨by decide, by decide⟩
  apply AdmittedRun.cons (pipeline_admitted smallConfig facts 0 (by decide) (by decide))
  apply AdmittedRun.cons
    ⟨Transition.drainUser _, drain_user_fits _ _ hf⟩
  apply AdmittedRun.cons
    ⟨Transition.drainUser _, drain_user_fits _ _ (drain_user_fits _ _ hf)⟩
  exact .nil _

private def clientHead (cfg : Config) : State :=
  beginRequest cfg (initial false) request .none false false

private theorem client_can_send (cfg : Config) (facts : ApplicationFacts) :
    CanSendRequest cfg facts (clientHead cfg) request .none false := by
  have hi : idempotent request.method = true := by decide
  have hte : present request.headers "transfer-encoding" = false := by decide
  have hc : request.content = [] := by decide
  have ht : request.trailers = [] := by decide
  simp [CanSendRequest, CanPipeline, clientHead, beginRequest, initial, exchange,
    emit, active, emptyBody, closeDelimited, no_close, no_fault, IdempotentRequest,
    hi, hte, hc, ht]
  decide

theorem local_pressure_is_busy {σ ε : Type} (facts : ApplicationFacts)
    (sf : Interface.SendFacts) (enc : Http1Spec.Interface.Encoder ε) (writing : Option ε) :
    Interface.RefusalOk smallConfig facts sf enc writing (clientHead smallConfig)
      (.app (.request request .none false))
      (Interface.Submission.busy (.app (.request request .none false)) : Interface.Submission σ) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact ⟨_, _, .move _ _ _ rfl (.clientRequest _ _ _ _ (client_can_send _ _))⟩
  · left
    rintro ⟨o, t, ht, hf⟩
    cases ht with
    | move _ _ _ hm =>
      cases hm
      have hp := hf.1
      simp [beginRequest, clientHead, initial, exchange, emit, active, smallConfig] at hp

/-- Both outlets stay admissible under pressure and after closure. -/
theorem outlets_admitted (cfg : Config) (facts : ApplicationFacts) (s : State)
    (hf : QueueFits cfg s) :
    Admitted cfg facts s .drainUser (.user s.user.head?) { s with user := s.user.drop 1 } ∧
    Admitted cfg facts s .drainTransport (.transport s.transport.head?)
      { s with transport := s.transport.drop 1 } :=
  ⟨⟨.drainUser s, drain_user_fits _ _ hf⟩, ⟨.drainTransport s, drain_transport_fits _ _ hf⟩⟩

theorem legal_pipeline_is_blocked {σ ε : Type} (facts : ApplicationFacts)
    (sf : Interface.SendFacts) (enc : Http1Spec.Interface.Encoder ε) (writing : Option ε) :
    Interface.RefusalOk smallConfig facts sf enc writing (pipeline 1)
      (.requestHead request .none) (Interface.Submission.blocked (.requestHead request .none) : Interface.Submission σ) := by
  refine ⟨rfl, rfl, ⟨_, _, pipeline_step smallConfig facts 1⟩, ?_⟩
  exact .inl (pipeline_full smallConfig facts 1 (by decide))

/-- An empty receiver cannot use pressure as a reason to refuse its first
legal head. This rejects a provider that reports blocked unconditionally. -/
theorem first_head_cannot_be_blocked {σ ε : Type} (facts : ApplicationFacts)
    (sf : Interface.SendFacts) (enc : Http1Spec.Interface.Encoder ε) (writing : Option ε) :
    ¬ Interface.RefusalOk smallConfig facts sf enc writing (pipeline 0)
      (.requestHead request .none) (Interface.Submission.blocked (.requestHead request .none) : Interface.Submission σ) := by
  rintro ⟨_, _, _, hn⟩
  have ha := pipeline_admitted smallConfig facts 0 (by decide) (by decide)
  rcases hn with hn | ⟨_, hn⟩
  · exact hn ⟨_, _, ha⟩
  · apply hn
    refine ⟨_, _, ha, ?_⟩
    intro outs hout
    obtain ⟨kept, heq, _, _⟩ := hout
    rw [pipeline_transport] at heq
    have ho := (List.append_eq_nil_iff.mp heq.symm).2
    subst outs
    exact ⟨writing, .nil writing⟩

/-- Pressure cannot turn a rejected pull into an accepted call. -/
theorem blocked_does_not_take {σ : Type} (input : Input) :
    (Interface.Submission.blocked input : Interface.Submission σ).isAccepted = false := rfl

/-- The identity of every refused input is part of the contract, rather
than an assumption about an unobserved value held by the caller. -/
theorem refused_input_is_returned {σ ε : Type} (cfg : Config) (facts : ApplicationFacts)
    (sf : Interface.SendFacts) (enc : Http1Spec.Interface.Encoder ε) (writing : Option ε)
    (s : State) (input : Input) (answer : Interface.Submission σ)
    (h : Interface.RefusalOk cfg facts sf enc writing s input answer)
    (hn : answer.isAccepted = false) : answer.returned = some input := by
  cases answer <;> simp_all [Interface.Submission.isAccepted, Interface.Submission.returned,
    Interface.RefusalOk]

theorem wrong_busy_return_rejected {σ ε : Type} (facts : ApplicationFacts)
    (sf : Interface.SendFacts) (enc : Http1Spec.Interface.Encoder ε) (writing : Option ε) :
    ¬ Interface.RefusalOk smallConfig facts sf enc writing (clientHead smallConfig)
      (.app (.request request .none false))
      (Interface.Submission.busy .drive : Interface.Submission σ) := by
  intro h
  cases h.1

theorem wrong_content_return_rejected {σ ε : Type} (cfg : Config) (facts : ApplicationFacts)
    (sf : Interface.SendFacts) (enc : Http1Spec.Interface.Encoder ε) (writing : Option ε)
    (s : State) :
    ¬ Interface.RefusalOk cfg facts sf enc writing s (.content (bytes "abc"))
      (Interface.Submission.blocked (.content (bytes "xyz")) : Interface.Submission σ) := by
  intro h
  have he := Input.content.inj h.1
  exact (by decide : bytes "xyz" ≠ bytes "abc") he

#print axioms pipeline_fits_iff
#print axioms pipeline_admitted
#print axioms pipeline_full
#print axioms full_stops_pull
#print axioms admitted_run_fits
#print axioms first_request_run
#print axioms legal_pipeline_is_blocked
#print axioms first_head_cannot_be_blocked
#print axioms local_pressure_is_busy
#print axioms outlets_admitted
#print axioms refused_input_is_returned
#print axioms wrong_busy_return_rejected
#print axioms wrong_content_return_rejected

/-! RFC 9110 5.6.7, 6.6.1: clock configuration cannot make a mandatory
generated response use a malformed Date or suppress an available clock. -/

theorem clock_fields_valid (cfg : Config) (now : Nat) (f : Field)
    (hf : f ∈ cfg.dateFields now) : ∃ d, Http1Spec.ImfFixdate f.value d := by
  unfold Config.dateFields at hf
  cases hc : cfg.dateAt now with
  | none => simp [hc] at hf
  | some utc =>
    simp only [hc, List.mem_singleton] at hf
    subst f
    exact ⟨utc.date, utc.valid, rfl⟩

theorem clock_context_exists (cfg : Config) (now : Nat) :
    ∃ hasClock : Bool, ∃ clockNow : Option Http1Spec.HttpDate,
      hasClock = (cfg.dateAt now).isSome ∧
      clockNow = (cfg.dateAt now).map (·.date) ∧
      ∀ date, clockNow = some date → date.Valid := by
  refine ⟨(cfg.dateAt now).isSome, (cfg.dateAt now).map (·.date), rfl, rfl, ?_⟩
  intro date hd
  cases hc : cfg.dateAt now with
  | none => simp [hc] at hd
  | some reading =>
    simp only [hc, Option.map_some, Option.some.injEq] at hd
    exact hd ▸ reading.valid

private def utcReading : ClockReading :=
  ⟨⟨1, 15, 11, 1994, 8, 12, 31⟩, by dsimp [Http1Spec.HttpDate.Valid]; decide⟩

private def withClock : Config := { dateAt := fun _ => some utcReading }

theorem clock_example :
    withClock.dateFields 0 = [⟨bytes "Date", bytes "Tue, 15 Nov 1994 08:12:31 GMT"⟩] := by
  decide

theorem without_clock_example : ({} : Config).dateFields 0 = [] := rfl

theorem invalid_month_is_not_a_clock : ¬ ∃ reading : ClockReading,
    reading.date = ⟨1, 15, 13, 1994, 8, 12, 31⟩ := by
  rintro ⟨reading, he⟩
  have hv := reading.valid
  rw [he] at hv
  simp [Http1Spec.HttpDate.Valid] at hv

theorem available_date_cannot_be_omitted : withClock.dateFields 0 ≠ [] := by decide

/-- The actual generated response transition uses the typed clock. -/
theorem generated_error_clock_run (facts : ApplicationFacts) (method : Bytes) :
    let s := { initial true with pending := [rejectedExchange (initial true) method .malformed 400] }
    let e := rejectedExchange (initial true) method .malformed 400
    let response : Response := {
      version := ⟨1, 1⟩, status := 400, reason := []
      headers := [⟨bytes "Content-Length", bytes "0"⟩,
        ⟨bytes "Date", bytes "Tue, 15 Nov 1994 08:12:31 GMT"⟩]
      content := [], codings := some [], trailers := [] }
    Transition withClock facts s .drive (Observation.silent)
      (startResponse s e [] response (if method == bytes "HEAD" then .none else .length 0)) := by
  exact .move _ _ _ rfl (.sendError _ _ [] .malformed 400 rfl rfl rfl rfl)

#print axioms clock_fields_valid
#print axioms clock_context_exists
#print axioms clock_example
#print axioms without_clock_example
#print axioms invalid_month_is_not_a_clock
#print axioms available_date_cannot_be_omitted
#print axioms generated_error_clock_run

/-! RFC 9110 5.6.7, 6.6.1: clock configuration cannot make a mandatory
generated response use a malformed Date or suppress an available clock. -/

theorem clock_fields_valid (cfg : Config) (now : Nat) (f : Field)
    (hf : f ∈ cfg.dateFields now) : ∃ d, Http1Spec.ImfFixdate f.value d := by
  unfold Config.dateFields at hf
  cases hc : cfg.dateAt now with
  | none => simp [hc] at hf
  | some utc =>
    simp only [hc, List.mem_singleton] at hf
    subst f
    exact ⟨utc.date, utc.valid, rfl⟩

theorem clock_context_exists (cfg : Config) (now : Nat) :
    ∃ hasClock : Bool, ∃ clockNow : Option Http1Spec.HttpDate,
      hasClock = (cfg.dateAt now).isSome ∧
      clockNow = (cfg.dateAt now).map (·.date) ∧
      ∀ date, clockNow = some date → date.Valid := by
  refine ⟨(cfg.dateAt now).isSome, (cfg.dateAt now).map (·.date), rfl, rfl, ?_⟩
  intro date hd
  cases hc : cfg.dateAt now with
  | none => simp [hc] at hd
  | some reading =>
    simp only [hc, Option.map_some, Option.some.injEq] at hd
    exact hd ▸ reading.valid

private def utcReading : ClockReading :=
  ⟨⟨1, 15, 11, 1994, 8, 12, 31⟩, by dsimp [Http1Spec.HttpDate.Valid]; decide⟩

private def withClock : Config := { dateAt := fun _ => some utcReading }

theorem clock_example :
    withClock.dateFields 0 = [⟨bytes "Date", bytes "Tue, 15 Nov 1994 08:12:31 GMT"⟩] := by
  decide

theorem without_clock_example : ({} : Config).dateFields 0 = [] := rfl

theorem invalid_month_is_not_a_clock : ¬ ∃ reading : ClockReading,
    reading.date = ⟨1, 15, 13, 1994, 8, 12, 31⟩ := by
  rintro ⟨reading, he⟩
  have hv := reading.valid
  rw [he] at hv
  simp [Http1Spec.HttpDate.Valid] at hv

theorem available_date_cannot_be_omitted : withClock.dateFields 0 ≠ [] := by decide

/-- The actual generated response transition uses the typed clock. -/
theorem generated_error_clock_run (facts : ApplicationFacts) (method : Bytes) :
    let s := { initial true with pending := [rejectedExchange (initial true) method .malformed 400] }
    let e := rejectedExchange (initial true) method .malformed 400
    let response : Response := {
      version := ⟨1, 1⟩, status := 400, reason := []
      headers := [⟨bytes "Content-Length", bytes "0"⟩,
        ⟨bytes "Date", bytes "Tue, 15 Nov 1994 08:12:31 GMT"⟩]
      content := [], codings := some [], trailers := [] }
    Transition withClock facts s .drive (Observation.silent)
      (startResponse s e [] response (if method == bytes "HEAD" then .none else .length 0)) := by
  exact .move _ _ _ rfl (.sendError _ _ [] .malformed 400 rfl rfl rfl rfl)

#print axioms clock_fields_valid
#print axioms clock_context_exists
#print axioms clock_example
#print axioms without_clock_example
#print axioms invalid_month_is_not_a_clock
#print axioms available_date_cannot_be_omitted
#print axioms generated_error_clock_run

end HttpSpec.CapacityExamples
