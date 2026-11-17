import Http2EngineSpec

namespace Http2Spec.Interface.AdmissionWork

/-- Local field validation starts only after its output-byte reservation can
    fit. This derives the classification bound from the actual admission. -/
theorem accepted_headers_size (options : Options) (s : State) (id : Nat) (last : Bool)
    (fields : List Field)
    (accepted : admitted options s (.sendHeaders id last fields) = true) :
    fieldBytes fields ≤ s.outputByteLimit := by
  have ready := admitted_ready options s (.sendHeaders id last fields) rfl accepted
  simp only [localReady, Bool.and_eq_true, decide_eq_true_eq] at ready
  exact ready.1

theorem accepted_promise_size (options : Options) (s : State) (id promised : Nat)
    (fields : List Field)
    (accepted : admitted options s (.pushPromise id promised fields) = true) :
    fieldBytes fields ≤ s.outputByteLimit := by
  have ready := admitted_ready options s (.pushPromise id promised fields) rfl accepted
  simp only [localReady, Bool.and_eq_true, decide_eq_true_eq] at ready
  exact ready.1

/-- An oversized offered section is refused before protocol classification;
    all ownership and every part of the engine state remain with the caller. -/
theorem oversized_headers_busy (options : Options) (s : State) (id : Nat) (last : Bool)
    (fields : List Field) (large : s.outputByteLimit < fieldBytes fields) :
    admitted options s (.sendHeaders id last fields) = false ∧
      advance options s (.sendHeaders id last fields) = s := by
  have busy : admitted options s (.sendHeaders id last fields) = false := by
    simp [admitted, localReady, Input.localSubmission, Nat.not_le.mpr large]
  exact ⟨busy, by simp [advance, busy]⟩

/-- A rejected peer field section commits no speculative content or completed
    field work. The existing configured field-block refusal happens before
    the semantic classifier and application Cookie normalization. -/
theorem oversized_receive_keeps_work (options : Options) (s : State) (frame : Frame)
    (fields : List Field) (large : s.blockLimit < fieldBytes fields)
    (live : s.engine.failure = none) (openTransport : s.engine.transportClosed = false) :
    (attempted options s (.receive frame (some fields))).content = s.content ∧
    (attempted options s (.receive frame (some fields))).processFields = s.processFields := by
  have exceeds : decide ((fields.map (fun field =>
      field.name.length + field.value.length + 32)).sum > s.blockLimit) = true := by
    simpa only [fieldBytes, decide_eq_true_eq] using large
  simp only [attempted, Option.any_some, exceeds, Bool.or_true, Bool.false_eq_true,
    ↓reduceIte, live, Option.isNone_none, openTransport, Bool.not_false,
    Bool.and_true, List.append_nil]
  simp

#print axioms accepted_headers_size
#print axioms accepted_promise_size
#print axioms oversized_headers_busy
#print axioms oversized_receive_keeps_work

end Http2Spec.Interface.AdmissionWork
