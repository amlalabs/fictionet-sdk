import Http3EngineSpec.RequiredRefinement
import Http3EngineSpec.MessagePlacementRefinement
import Http3EngineSpec.PendingSections

namespace Http3Engine.Refinement

open Classical

/-- At the first QPACK integer, only the frame type and optional push ID
have HTTP meaning. The supplied suffix is still unread representation input. -/
def requiredWire (push : Option Nat) (body : Bytes) : Http3Spec.RawFrame :=
  match push with
  | none => ⟨Http3Spec.FrameType.headers, body⟩
  | some push => promiseWire push body

theorem required_message_placement (c : Config) (state : Connection) (row : Stream)
    (push : Option Nat) (error : Error) (body : Bytes)
    (message : row.kind = .request ∨ ∃ p, row.kind = .push p)
    (bounded : ∀ p, push = some p → VarInt p)
    (misplaced : placementError c state row (pendingSeed push) = some error) :
    MessagePlacementRefines c state row (requiredWire push body) error := by
  cases push with
  | none =>
    have same : error = .frameUnexpected := by
      rcases message with request | ⟨p, pushed⟩ <;>
        simp only [pendingSeed, placementError, *] at misplaced <;>
        split_ifs at misplaced <;> simp_all
    subst error
    refine ⟨.frameUnexpected, rfl, ?_⟩
    intro fields interim recover make
    exact misplaced_headers c state row _ _ _ interim false recover make body fields message misplaced
  | some push =>
    have payload := congrArg Http3Spec.PayloadCheck.frame (promise_wire_parse push body (bounded push rfl))
    obtain ⟨code, same, _⟩ := promise_payload_placement_refines c state row (promiseWire push body)
      push body _ error [] false false .response message payload misplaced
    refine ⟨code, same, ?_⟩
    intro fields interim recover make
    obtain ⟨other, equal, required⟩ := promise_payload_placement_refines c state row (promiseWire push body)
      push body _ error fields interim recover make message payload misplaced
    have codes : code = other := by
      have numeric := congrArg Error.code (same.symm.trans equal)
      rw [http_error_code, http_error_code] at numeric
      cases code <;> cases other <;> simp_all [Http3Spec.H3Error.code]
    simpa only [codes, requiredWire] using required

inductive RequiredDispatchRefines (c : Config) (state : Connection) (id : Nat)
    (push : Option Nat) (encoded : Nat) : Connection → Prop where
  | control (row : Stream) (error : Error) (code : Http3Spec.H3Error)
      (found : state.streams id = some row) (control : row.kind = .control)
      (same : error = Error.ofHttpError code)
      (required : ∀ body, Http3Spec.Err.conn code ∈
        (Http3Spec.controlFrame (settingsMeaning c state) row.settingsSeen (requiredWire push body)).must) :
      RequiredDispatchRefines c state id push encoded (connectionError state error)
  | misplaced (row : Stream) (error : Error) (found : state.streams id = some row)
      (required : ∀ body, MessagePlacementRefines c state row (requiredWire push body) error) :
      RequiredDispatchRefines c state id push encoded (connectionError state error)
  | count (row : Stream) (found : state.streams id = some row)
      (meaning : RequiredReceptionRefines c state id row push encoded next) :
      RequiredDispatchRefines c state id push encoded next

theorem run_required_dispatch_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id : Nat) (push : Option Nat) (encoded : Nat)
    (source : ∃ row, state.streams id = some row ∧ FramedSource row)
    (bounded : ∀ p, push = some p → VarInt p) :
    RequiredDispatchRefines c state id push encoded (receiveSectionRequired c state id push encoded) := by
  obtain ⟨row, found, live, kind⟩ := source
  have active : (!row.receivingOpen || row.kind == .ignored) = false := by
    rcases kind with control | request | ⟨p, pushed⟩ <;> simp [*]
  rcases kind with control | message
  · cases seen : row.settingsSeen
    · have effect : receiveSectionRequired c state id push encoded = connectionError state .missingSettings := by
        cases push <;> simp [receiveSectionRequired, found, live, placementError, control, seen]
      rw [effect]
      apply RequiredDispatchRefines.control row .missingSettings .missingSettings found control rfl
      intro body
      rw [seen]
      apply control_missing_settings
      cases push <;> simp [requiredWire, promiseWire, Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise, Http3Spec.FrameType.settings]
    · have effect : receiveSectionRequired c state id push encoded = connectionError state .frameUnexpected := by
        cases push <;> simp [receiveSectionRequired, found, live, placementError, control, seen]
      rw [effect]
      apply RequiredDispatchRefines.control row .frameUnexpected .frameUnexpected found control rfl
      intro body
      apply control_message_frame
      cases push <;> simp [requiredWire, promiseWire]
  · cases placement : placementError c state row (pendingSeed push) with
    | none =>
      apply RequiredDispatchRefines.count row found
      apply run_receive_required_refines configuration execution found live
      · rcases message with request | ⟨p, pushed⟩ <;> simp [*]
      · exact placement
    | some error =>
      have effect : receiveSectionRequired c state id push encoded = connectionError state error := by
        cases push <;> simp only [pendingSeed] at placement <;>
          simp [receiveSectionRequired, found, active, placement]
      rw [effect]
      exact .misplaced row error found (fun body =>
        required_message_placement c state row push error body message bounded placement)

#print axioms required_message_placement
#print axioms run_required_dispatch_refines

end Http3Engine.Refinement
