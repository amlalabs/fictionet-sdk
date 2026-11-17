import Http1EngineSpec

/-! RFC 9110 9.3.6 and RFC 9112 9.3: rejecting CONNECT does not create a
tunnel. A reliably framed request can receive a nonclosing error, then the
same connection can accept an ordinary request. These are specification
runs, not the missing translated engine proof. -/

namespace HttpSpec.ConnectExamples

def request : Request :=
  { Http1Spec.exRequest with method := bytes "CONNECT", target := .authority (bytes "a") [] }

def entry : Exchange :=
  { exchange (initial true) request .none true with
    continueDue := false, error := some (.badTargetPort, 400) }

def rejected : State :=
  { initial true with pending := [entry], nextNumber := 1, read := .paused }

def response : Response :=
  { version := ⟨1, 1⟩, status := 400, reason := [],
    headers := [⟨bytes "Content-Length", bytes "0"⟩],
    content := [], codings := some [], trailers := [] }

def answered : State :=
  startResponse (resumeAfterConnect rejected entry) entry [] response (.length 0)

def drained : State := { answered with transport := [] }

def next : State := receiveRequest drained Http1Spec.exRequest .none true

/-- The empty authority port is the actual CONNECT-specific diagnosis;
it is not a closing syntax or framing failure. -/
theorem empty_port_rejected : ¬ Http1Spec.connectPortValid [] ∧
    ErrorStatus .badTargetPort 400 ∧ ErrorCloses .badTargetPort = false := by
  exact ⟨by simp [Http1Spec.connectPortValid], rfl, rfl⟩

open Http1Spec in
/-- Literal wire evidence for the error used by the connection run. The
request line and field grammar are valid; its empty CONNECT port is not. -/
theorem rejected_wire (understood : TransferCoding → Bool) :
    RequestErrorAt bigLimits strictChoices understood (str "CONNECT a: HTTP/1.1\r\nHost: a\r\n\r\n")
    .open (RequestError.connectPort) := by
  let rl : RequestLine := ⟨str "CONNECT", .authority (str "a") [], http11⟩
  have hline : rl.Valid := by
    refine ⟨token_of _ (by decide) (by decide), ⟨?_, ⟨0, rfl⟩⟩,
      ⟨by decide, by decide⟩, rfl⟩
    exact Or.inr (Or.inr (Or.inl ⟨1, str "a", [], rfl,
      Or.inl ⟨chr 'a', rfl, by decide⟩, rfl⟩))
  refine ⟨rl, [⟨str "Host", str "a"⟩], [], str "a", [], ?_, rfl,
    empty_port_rejected.1⟩
  refine ⟨str "CONNECT a: HTTP/1.1", [str "Host: a"], ?_,
    ⟨hline, Or.inl ⟨_, ⟨by decide, rfl⟩, rfl⟩⟩, ?_⟩
  · refine ⟨⟨[], 0, CRLF, str "Host: a\r\n", CRLF, by decide, rfl, by decide,
      by simp, fun h => absurd h (by decide), by decide, Or.inl rfl, ?_, Or.inl rfl⟩,
      by decide⟩
    exact Lines.cons (l := str "Host: a") (t := CRLF) (rest := []) (by decide)
      (by decide) (Or.inl rfl) Lines.nil
  · refine ⟨[str "Host: a"], [str "Host: a"], [str "Host: a"],
      Each2.cons ⟨by decide, rfl⟩ Each2.nil,
      ⟨[], rfl, rfl, fun r hr => by simp at hr; subst hr; decide, Or.inr rfl⟩,
      ?_, Each2.cons ?_ Each2.nil⟩
    · exact Unfold.line (conts := []) (rest := []) (ks := []) (by decide) rfl
        (by simp) (Or.inr rfl) rfl rfl Unfold.nil
    · refine ⟨[bSP], str "a", [], rfl, token_of _ (by decide) (by decide),
        ⟨1, [bSP], [], rfl, ⟨bSP, rfl, rfl⟩, rfl⟩, ⟨0, rfl⟩,
        Or.inr ⟨rfl, rfl⟩, ?_⟩
      exact ⟨rfl, Or.inl ex_fieldValue⟩

theorem reject_step (cfg : Config) (facts : ApplicationFacts) :
    Transition cfg facts (initial true) (.rejectedRequest request .none .badTargetPort)
      .silent rejected := by
  exact .move _ _ _ rfl (.serverRejectedFramed _ _ _ _ 400 true false rfl rfl rfl rfl
    (by unfold Persists; decide) (by decide) (by decide) (by decide) rfl)

theorem answer_step (facts : ApplicationFacts) :
    Transition {} facts rejected .drive .silent answered := by
  exact .move _ _ _ rfl (.sendError _ entry [] .badTargetPort 400 rfl rfl rfl rfl)

theorem drain_step (cfg : Config) (facts : ApplicationFacts) :
    Transition cfg facts answered .drainTransport
      (.transport (some (.writeResponse response (.length 0)))) drained := by
  exact .drainTransport _

theorem next_step (cfg : Config) (facts : ApplicationFacts) :
    Transition cfg facts drained (.requestHead Http1Spec.exRequest .none) .silent next := by
  exact .move _ _ _ rfl (.serverHead _ _ _ true rfl rfl rfl rfl rfl
    (by unfold Persists; decide) (by decide) (by decide) rfl)

/-- The generated error is actually offered and taken before the next head.
Every state in this finite schedule fits the same configured queues. -/
theorem reuse_run (facts : ApplicationFacts) :
    AdmittedRun {} facts (initial true)
      [(.rejectedRequest request .none .badTargetPort, .silent),
       (.drive, .silent),
       (.drainTransport, .transport (some (.writeResponse response (.length 0)))),
       (.requestHead Http1Spec.exRequest .none, .silent)] next := by
  exact .cons ⟨reject_step {} facts, by unfold QueueFits; decide⟩
    (.cons ⟨answer_step facts, by unfold QueueFits; decide⟩
      (.cons ⟨drain_step {} facts, by unfold QueueFits; decide⟩
        (.cons ⟨next_step {} facts, by unfold QueueFits; decide⟩ (.nil _))))

theorem reusable_result : rejected.read = .paused ∧ answered.read = .head ∧
    answered.live = true ∧ answered.handoff = none ∧
    next.pending = [exchange drained Http1Spec.exRequest .none true] ∧
    next.user = [.requestHead 1 Http1Spec.exRequest, .endMessage 1 []] := by decide

/-- The old state cannot be the result of answering this error. Invert all
drive moves rather than assuming the chosen response is the only move. -/
theorem stalled_error_rejected (facts : ApplicationFacts) :
    ¬ Transition {} facts rejected .drive .silent
      (startResponse rejected entry [] response (.length 0)) := by
  have reading : ∀ t, Move {} facts rejected .drive t → t.read = .head := by
    intro t hm
    cases hm with
    | continueNow e rest _ _ hp hc _ =>
      have he : entry = e := by simpa [rejected] using congrArg List.head? hp
      subst e
      cases hc
    | timeout ht _ _ =>
      obtain ⟨_, ht, _⟩ := ht
      cases ht
    | finishServer _ _ hp _ => cases hp
    | sendError e rest reason status _ _ hp he =>
      have hh : e = entry ∧ rest = [] := by simpa [rejected] using hp.symm
      obtain ⟨rfl, rfl⟩ := hh
      cases he
      rfl
  intro h
  cases h with
  | move _ _ _ hm =>
    have hread := reading _ hm
    cases hread

theorem closure_barrier_preserved :
    (startResponse (resumeAfterConnect { rejected with stopRequests := true } entry)
      { entry with mustClose := true } [] response (.length 0)).read = .discard ∧
    (resumeAfterConnect { rejected with stopRequests := true } entry).stopRequests = true := by decide

theorem body_cursor_preserved (s : State) (e : Exchange) (rd : Receiving)
    (h : s.read = .body rd) : resumeAfterConnect s e = s := by
  simp [resumeAfterConnect, h]

#print axioms empty_port_rejected
#print axioms rejected_wire
#print axioms reuse_run
#print axioms reusable_result
#print axioms stalled_error_rejected
#print axioms closure_barrier_preserved
#print axioms body_cursor_preserved

end HttpSpec.ConnectExamples
