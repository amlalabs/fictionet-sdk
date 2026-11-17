import Http2EngineSpec

namespace Http2Spec.Interface.Backpressure

/-- Every accepted DATA call has a new transmission of its own, even when
    unrelated transmissions were already queued before the call. -/
theorem accepted_data_has_transmission (options : Options) (s : State)
    (id : Nat) (last : Bool) (padding : Option Bytes) (bytes : Bytes)
    (accepted : admitted options s (.sendData id last padding bytes) = true) :
    (baseAdvance options.receiver { s with wire := [], events := [], processFields := [] }
      (.sendData id last padding bytes)).wire.isEmpty = false := by
  have ready := admitted_ready options s (.sendData id last padding bytes) rfl accepted
  cases empty : (baseAdvance options.receiver
      { s with wire := [], events := [], processFields := [] }
      (.sendData id last padding bytes)).wire.isEmpty with
  | false => rfl
  | true => simp [localReady, empty] at ready

/-- A live stream whose peer has exhausted both send windows. -/
def starved : State := {
  engine := {
    role := .server
    prefaceReceived := true
    remoteHigh := 1
    sendWindow := 0
    streams := Records.arbitrary fun id => if id = 1 then {
      state := .opened
      sendPhase := .body
      recvPhase := .body
      sendWindow := 0 } else {} } }

def content : Input := .sendData 1 false none [1]

/-- The call has valid stream state, padding and payload size. Credit is
    the sole missing precondition; RFC 9113 section 6.9.1 forbids its send. -/
theorem data_waits_for_credit :
    FrameError starved.engine .send 1 (.data 1 0 false) = some .blocked := by
  decide +kernel

/-- The previous admission policy tests only storage budgets. -/
noncomputable def formerAdmission (options : Options) (s : State) (input : Input) : Bool :=
  !input.localSubmission || fits s (proposed options s input)

theorem former_accepts_starved : formerAdmission {} starved content = true := by
  decide +kernel

/-- Fitting storage alone does not justify transferring an unsent octet. -/
theorem fits_alone_does_not_accept :
    fits starved (proposed {} starved content) = true ∧
      admitted {} starved content = false := by
  decide +kernel

theorem starved_call_busy : admitted {} starved content = false := by
  decide +kernel

/-- The blocked transition queues nothing and records no sent content.
    A producer cannot release the octet on the former acknowledgment. -/
theorem starved_content_not_queued :
    (advance {} starved content).wire = [] ∧
      ((advance {} starved content).engine.streams 1).sentContent = 0 := by
  decide +kernel

theorem starved_call_unchanged : advance {} starved content = starved := by
  simp [advance, starved_call_busy]

/-- RFC 9113 section 6.9.1 permits an empty END_STREAM even with no credit. -/
theorem empty_end_stream_ready : localReady {} starved (.sendData 1 true none []) = true := by
  decide +kernel

/-- The credit supplied by WINDOW_UPDATE makes the same retained octet
    ready for submission. -/
def credited : State := {
  starved with engine := {
    starved.engine with
    sendWindow := 1
    streams := Records.arbitrary fun id => if id = 1 then {
      state := .opened
      sendPhase := .body
      recvPhase := .body
      sendWindow := 1 } else {} } }

theorem credited_content_accepted : admitted {} credited content = true := by
  decide +kernel

theorem credited_content_queued :
    (advance {} credited content).wire = [.frame (.data 1 false none [1])] := by
  decide +kernel

theorem old_transmission_does_not_accept :
    admitted {} { starved with wire := [.frame (.data 1 false none [1])] } content = false := by
  decide +kernel

theorem settings_budget_busy :
    admitted {} { starved with engine := {
      starved.engine with unacked := [{}], settingsLimit := 1 } } (.settings []) = false := by
  decide +kernel

#print axioms former_accepts_starved
#print axioms fits_alone_does_not_accept
#print axioms accepted_data_has_transmission
#print axioms starved_call_busy
#print axioms starved_content_not_queued
#print axioms starved_call_unchanged
#print axioms credited_content_queued

end Http2Spec.Interface.Backpressure
