import Http3EngineSpec.ReceivingRun
import Http3EngineSpec.ReceivingInitialRefinement

namespace Http3Engine.Refinement

def finishMessageOutput (state : Connection) (id : Nat) (row : Stream) : Connection :=
  let next := putStream state id { row with
    receivingOpen := false
    receiving := { row.receiving with phase := .finished, complete := true } }
  let next := match row.kind with
    | .push push => match next.pushes push with
      | none => next
      | some promise => putPush next push { promise with delivered := true }
    | _ => next
  emit next [] (if row.tunnel then [.tunnelClosed id false] else [.complete id])

theorem processFinish_complete (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (streamKind : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (open_ : row.receivingOpen = true) (started : row.receiving.phase ≠ .initial)
    (complete : LengthComplete row row.receiving) :
    processFinish c state id row = finishMessageOutput state id row := by
  rcases streamKind with request | ⟨push, pushed⟩
  · simp [processFinish, request, open_, started, complete, finishMessageOutput]
  · simp [processFinish, pushed, open_, started, complete, finishMessageOutput]
    rfl

/-- On clean body FIN, the protocol's required and optional errors are
exactly its end-of-content verdict. -/
theorem finish_body_errors (row : Stream) (interim : Bool) (kind : Http3Spec.MsgKind)
    (connection : Http3Spec.ConnState) (rejected : Bool)
    (makeStream : Http3Spec.MsgState → Http3Spec.StreamState)
    (body : row.receiving.phase = .body) (notTunnel : row.tunnel = false) :
    let protocol := Http3Spec.messageFinish connection kind (receivingMeaning row interim)
      rejected makeStream []
    (protocol.must, protocol.may) = Http3Spec.endOfMessage (receivingMeaning row interim) := by
  have phase : (receivingMeaning row interim).phase = .body := by simp [receivingMeaning, body]
  have tunnel : (receivingMeaning row interim).tunnel = false := notTunnel
  simp [Http3Spec.messageFinish, phase, tunnel, Http3Spec.errIf]

inductive BodyFinishRefines (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (interim : Bool) (kind : Http3Spec.MsgKind) (connection : Http3Spec.ConnState)
    (rejected : Bool) (makeStream : Http3Spec.MsgState → Http3Spec.StreamState) : Connection → Prop where
  | malformed
      (error : Http3Spec.msgErr ∈
        (Http3Spec.messageFinish connection kind (receivingMeaning row interim) rejected makeStream []).must ++
        (Http3Spec.messageFinish connection kind (receivingMeaning row interim) rejected makeStream []).may) :
      BodyFinishRefines c state id row interim kind connection rejected makeStream
        (cancelStream c (putStream state id { row with receivingOpen := false }) id .message)
  | complete
      (required : (Http3Spec.messageFinish connection kind (receivingMeaning row interim)
        rejected makeStream []).must = [])
      (optional : (Http3Spec.messageFinish connection kind (receivingMeaning row interim)
        rejected makeStream []).may = []) :
      BodyFinishRefines c state id row interim kind connection rejected makeStream
        (finishMessageOutput state id row)

/-- Body FIN is fully interpreted from the retained receiving declaration.
Closing the engine row is terminal bookkeeping; the protocol retains its
pre-FIN message state for error interpretation. -/
theorem processFinish_body_refines (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (interim : Bool) (kind : Http3Spec.MsgKind)
    (connection : Http3Spec.ConnState) (rejected : Bool)
    (makeStream : Http3Spec.MsgState → Http3Spec.StreamState)
    (declaration : ReceivedDeclaration row)
    (streamKind : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (open_ : row.receivingOpen = true) (body : row.receiving.phase = .body)
    (notTunnel : row.tunnel = false) :
    BodyFinishRefines c state id row interim kind connection rejected makeStream
      (processFinish c state id row) := by
  classical
  by_cases complete : LengthComplete row row.receiving
  · rw [processFinish_complete c state id row streamKind open_ (by simp [body]) complete]
    have ending := (length_complete_meaning row interim declaration notTunnel).mp complete
    have errors := finish_body_errors row interim kind connection rejected makeStream body notTunnel
    rw [ending] at errors
    apply BodyFinishRefines.complete
    · exact congrArg Prod.fst errors
    · exact congrArg Prod.snd errors
  · obtain ⟨actual, error⟩ := finish_mismatch_protocol c state id row interim kind connection
      rejected makeStream declaration streamKind open_ body notTunnel complete
    rw [actual]
    exact BodyFinishRefines.malformed error

theorem run_processFinish_body_refines {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (interim : Bool) (kind : Http3Spec.MsgKind) (connection : Http3Spec.ConnState) (rejected : Bool)
    (makeStream : Http3Spec.MsgState → Http3Spec.StreamState)
    (streamKind : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (open_ : row.receivingOpen = true) (body : row.receiving.phase = .body)
    (notTunnel : row.tunnel = false) :
    BodyFinishRefines c state id row interim kind connection rejected makeStream
      (processFinish c state id row) :=
  processFinish_body_refines c state id row interim kind connection rejected makeStream
    (run_received_declaration execution id row found) streamKind open_ body notTunnel

theorem processFinish_tunnel (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (interim : Bool) (kind : Http3Spec.MsgKind)
    (connection : Http3Spec.ConnState) (rejected : Bool)
    (makeStream : Http3Spec.MsgState → Http3Spec.StreamState)
    (streamKind : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (open_ : row.receivingOpen = true) (started : row.receiving.phase ≠ .initial)
    (tunnel : row.tunnel = true) :
    processFinish c state id row = finishMessageOutput state id row ∧
    let protocol := Http3Spec.messageFinish connection kind (receivingMeaning row interim)
      rejected makeStream []
    protocol.must = [] ∧ protocol.may = [] := by
  refine ⟨processFinish_complete c state id row streamKind open_ started ?_, ?_⟩
  · simp [LengthComplete, LengthApplies, tunnel]
  · cases phase : row.receiving.phase <;>
      simp_all [Http3Spec.messageFinish, receivingMeaning, Http3Spec.errIf]

theorem processFinish_initial_request (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (interim : Bool) (connection : Http3Spec.ConnState) (rejected : Bool)
    (makeStream : Http3Spec.MsgState → Http3Spec.StreamState)
    (request : ¬ ReceivingResponse c row)
    (streamKind : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (open_ : row.receivingOpen = true) (initial : row.receiving.phase = .initial) :
    processFinish c state id row =
      cancelStream c (putStream state id { row with receivingOpen := false }) id .requestIncomplete ∧
    Http3Spec.Err.stream .requestIncomplete ∈
      (Http3Spec.messageFinish connection .request (initialMessageMeaning row interim)
        rejected makeStream []).may := by
  constructor
  · rcases streamKind with requestKind | ⟨push, pushed⟩
    · simp [processFinish, requestKind, request, open_, initial]
    · simp [processFinish, pushed, request, open_, initial]
  · simp [Http3Spec.messageFinish, initialMessageMeaning, Http3Spec.errIf]

theorem processFinish_initial_response (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (interim : Bool) (connection : Http3Spec.ConnState) (rejected : Bool)
    (makeStream : Http3Spec.MsgState → Http3Spec.StreamState)
    (response : ReceivingResponse c row)
    (streamKind : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (open_ : row.receivingOpen = true) (initial : row.receiving.phase = .initial) :
    processFinish c state id row =
      cancelStream c (putStream state id { row with receivingOpen := false }) id .message ∧
    Http3Spec.msgErr ∈
      (Http3Spec.messageFinish connection (responseMessageKind row) (initialMessageMeaning row interim)
        rejected makeStream []).must := by
  constructor
  · rcases streamKind with request | ⟨push, pushed⟩
    · simp [processFinish, request, response, open_, initial]
    · simp [processFinish, pushed, response, open_, initial]
  · unfold responseMessageKind
    split <;> simp [Http3Spec.messageFinish, initialMessageMeaning, Http3Spec.errIf]

/-- Trailers have already ended the content. FIN performs terminal
bookkeeping without a second declaration check. -/
theorem processFinish_ended (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (interim : Bool) (kind : Http3Spec.MsgKind)
    (connection : Http3Spec.ConnState) (rejected : Bool)
    (makeStream : Http3Spec.MsgState → Http3Spec.StreamState)
    (streamKind : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (open_ : row.receivingOpen = true) (started : row.receiving.phase ≠ .initial)
    (ended : row.receiving.phase ≠ .body) :
    processFinish c state id row = finishMessageOutput state id row ∧
    let protocol := Http3Spec.messageFinish connection kind (receivingMeaning row interim)
      rejected makeStream []
    protocol.must = [] ∧ protocol.may = [] := by
  constructor
  · rcases streamKind with request | ⟨push, pushed⟩
    · simp [processFinish, request, open_, started, ended, finishMessageOutput]
    · simp [processFinish, pushed, open_, started, ended, finishMessageOutput]
      rfl
  · cases phase : row.receiving.phase <;>
      simp_all [Http3Spec.messageFinish, receivingMeaning, Http3Spec.errIf]

def finishMessageMeaning (row : Stream) (interim : Bool) : Http3Spec.MsgState :=
  if row.receiving.phase = .initial then initialMessageMeaning row interim else receivingMeaning row interim

noncomputable def finishProtocol (c : Config) (connection : Http3Spec.ConnState)
    (row : Stream) (interim rejected : Bool)
    (makeStream : Http3Spec.MsgState → Http3Spec.StreamState) : Http3Spec.Verdict := by
  classical
  exact Http3Spec.messageFinish connection
    (if ReceivingResponse c row then responseMessageKind row else .request)
    (finishMessageMeaning row interim) rejected makeStream []

/-- Closed receive directions stutter. An open message either selects
a named protocol error or completes with the exact terminal notification. -/
inductive MessageFinishRefines (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (interim : Bool) (connection : Http3Spec.ConnState) (rejected : Bool)
    (makeStream : Http3Spec.MsgState → Http3Spec.StreamState) : Connection → Prop where
  | closed (closed : row.receivingOpen = false) :
      MessageFinishRefines c state id row interim connection rejected makeStream state
  | incomplete
      (error : Http3Spec.Err.stream .requestIncomplete ∈
        (finishProtocol c connection row interim rejected makeStream).may) :
      MessageFinishRefines c state id row interim connection rejected makeStream
        (cancelStream c (putStream state id { row with receivingOpen := false }) id .requestIncomplete)
  | malformed
      (error : Http3Spec.msgErr ∈
        (finishProtocol c connection row interim rejected makeStream).must ++
        (finishProtocol c connection row interim rejected makeStream).may) :
      MessageFinishRefines c state id row interim connection rejected makeStream
        (cancelStream c (putStream state id { row with receivingOpen := false }) id .message)
  | complete
      (required : (finishProtocol c connection row interim rejected makeStream).must = [])
      (optional : (finishProtocol c connection row interim rejected makeStream).may = []) :
      MessageFinishRefines c state id row interim connection rejected makeStream
        (finishMessageOutput state id row)

theorem processFinish_refines (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (interim : Bool) (connection : Http3Spec.ConnState) (rejected : Bool)
    (makeStream : Http3Spec.MsgState → Http3Spec.StreamState)
    (declaration : ReceivedDeclaration row)
    (streamKind : row.kind = .request ∨ ∃ push, row.kind = .push push) :
    MessageFinishRefines c state id row interim connection rejected makeStream
      (processFinish c state id row) := by
  classical
  by_cases closed : row.receivingOpen = false
  · have actual : processFinish c state id row = state := by
      rcases streamKind with request | ⟨push, pushed⟩
      · simp [processFinish, request, closed]
      · simp [processFinish, pushed, closed]
    rw [actual]
    exact MessageFinishRefines.closed closed
  · have open_ : row.receivingOpen = true := by
      cases value : row.receivingOpen <;> simp_all
    by_cases initial : row.receiving.phase = .initial
    · by_cases response : ReceivingResponse c row
      ·
        obtain ⟨actual, error⟩ := processFinish_initial_response c state id row interim connection
          rejected makeStream response streamKind open_ initial
        rw [actual]
        apply MessageFinishRefines.malformed
        have included := List.mem_append_left
          (Http3Spec.messageFinish connection (responseMessageKind row) (initialMessageMeaning row interim)
            rejected makeStream []).may error
        simpa [finishProtocol, finishMessageMeaning, initial, response] using included
      · obtain ⟨actual, error⟩ := processFinish_initial_request c state id row interim connection
          rejected makeStream response streamKind open_ initial
        rw [actual]
        apply MessageFinishRefines.incomplete
        simpa [finishProtocol, finishMessageMeaning, initial, response] using error
    · let kind := if ReceivingResponse c row then responseMessageKind row else Http3Spec.MsgKind.request
      have protocol : finishProtocol c connection row interim rejected makeStream =
          Http3Spec.messageFinish connection kind (receivingMeaning row interim) rejected makeStream [] := by
        simp [finishProtocol, finishMessageMeaning, initial, kind]
      by_cases tunnel : row.tunnel = true
      · obtain ⟨actual, required, optional⟩ := processFinish_tunnel c state id row interim kind
          connection rejected makeStream streamKind open_ initial tunnel
        rw [actual]
        exact MessageFinishRefines.complete (by simpa only [protocol] using required)
          (by simpa only [protocol] using optional)
      · have notTunnel : row.tunnel = false := Bool.eq_false_iff.mpr tunnel
        by_cases body : row.receiving.phase = .body
        · have joined := processFinish_body_refines c state id row interim kind connection rejected
            makeStream declaration streamKind open_ body notTunnel
          generalize completed : processFinish c state id row = after at joined ⊢
          cases joined with
          | malformed error =>
            exact MessageFinishRefines.malformed (by simpa only [protocol] using error)
          | complete required optional =>
            exact MessageFinishRefines.complete (by simpa only [protocol] using required)
              (by simpa only [protocol] using optional)
        · obtain ⟨actual, required, optional⟩ := processFinish_ended c state id row interim kind
            connection rejected makeStream streamKind open_ initial body
          rw [actual]
          exact MessageFinishRefines.complete (by simpa only [protocol] using required)
            (by simpa only [protocol] using optional)

theorem run_processFinish_refines {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (interim : Bool) (connection : Http3Spec.ConnState) (rejected : Bool)
    (makeStream : Http3Spec.MsgState → Http3Spec.StreamState)
    (streamKind : row.kind = .request ∨ ∃ push, row.kind = .push push) :
    MessageFinishRefines c state id row interim connection rejected makeStream
      (processFinish c state id row) :=
  processFinish_refines c state id row interim connection rejected makeStream
    (run_received_declaration execution id row found) streamKind

#print axioms processFinish_body_refines
#print axioms run_processFinish_body_refines
#print axioms processFinish_tunnel
#print axioms processFinish_initial_request
#print axioms processFinish_initial_response
#print axioms processFinish_ended
#print axioms processFinish_refines
#print axioms run_processFinish_refines

end Http3Engine.Refinement
