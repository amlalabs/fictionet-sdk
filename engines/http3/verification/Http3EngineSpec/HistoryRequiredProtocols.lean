import Http3EngineSpec.HistoryPlacement
import Http3EngineSpec.RequiredProtocolRefinement

namespace Http3Engine.Refinement

open Classical

/-- RIC dispatch checks HTTP placement before interpreting QPACK. Placement
errors use the full protocol step for every possible subsequent block. The
count branch records reconstruction and the distinct blocked-stream bound. -/
inductive RequiredProtocolAt (c : Config) (state : Connection) (history : List Http3Spec.PushReception) (id : Nat)
    (push : Option Nat) (encoded : Nat) : Connection → Prop where
  | control (row : Stream) (error : Error) (code : Http3Spec.H3Error)
      (found : state.streams id = some row) (control : row.kind = .control)
      (same : error = Error.ofHttpError code)
      (allowed : ∀ body, Http3Spec.Allowed
        (Http3Spec.step (settingsMeaning c state) (.control row.settingsSeen)
          (.frame (requiredWire push body) [])) (.connError code)) :
      RequiredProtocolAt c state history id push encoded (connectionError state error)
  | misplaced (row : Stream) (error : Error) (found : state.streams id = some row)
      (allowed : ∀ body interim recover, ∃ code, error = Error.ofHttpError code ∧
        Http3Spec.Allowed (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
          (receivingStream c id row (receivingMeaning row interim))
          (.decodedFrame (requiredWire push body) [] recover)) (.connError code)) :
      RequiredProtocolAt c state history id push encoded (connectionError state error)
  | count (row : Stream) (found : state.streams id = some row)
      (meaning : RequiredReceptionRefines c state id row push encoded next) :
      RequiredProtocolAt c state history id push encoded next

theorem run_required_protocol_with_history {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (history : List Http3Spec.PushReception)
    (id : Nat) (push : Option Nat) (encoded : Nat)
    (source : ∃ row, state.streams id = some row ∧ FramedSource row)
    (bounded : ∀ p, push = some p → VarInt p) :
    RequiredProtocolAt c state history id push encoded (receiveSectionRequired c state id push encoded) := by
  obtain ⟨row, found, live, kind⟩ := source
  have active : (!row.receivingOpen || row.kind == .ignored) = false := by
    rcases kind with control | request | ⟨p, pushed⟩ <;> simp [*]
  rcases kind with control | message
  · cases seen : row.settingsSeen
    · have effect : receiveSectionRequired c state id push encoded = connectionError state .missingSettings := by
        cases push <;> simp [receiveSectionRequired, found, live, placementError, control, seen]
      rw [effect]
      apply RequiredProtocolAt.control row .missingSettings .missingSettings found control rfl
      intro body
      apply control_full_error
      apply Or.inl
      apply List.mem_append_left
      rw [seen]
      apply control_missing_settings
      cases push <;> simp [requiredWire, promiseWire, Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise, Http3Spec.FrameType.settings]
    · have effect : receiveSectionRequired c state id push encoded = connectionError state .frameUnexpected := by
        cases push <;> simp [receiveSectionRequired, found, live, placementError, control, seen]
      rw [effect]
      apply RequiredProtocolAt.control row .frameUnexpected .frameUnexpected found control rfl
      intro body
      apply control_full_error
      apply Or.inl
      apply List.mem_append_left
      apply control_message_frame
      cases push <;> simp [requiredWire, promiseWire]
  · cases placement : placementError c state row (pendingSeed push) with
    | none =>
      apply RequiredProtocolAt.count row found
      apply run_receive_required_refines configuration execution found live
      · rcases message with request | ⟨p, pushed⟩ <;> simp [*]
      · exact placement
    | some error =>
      have effect : receiveSectionRequired c state id push encoded = connectionError state error := by
        cases push <;> simp only [pendingSeed] at placement <;>
          simp [receiveSectionRequired, found, active, placement]
      rw [effect]
      apply RequiredProtocolAt.misplaced row error found
      intro body interim recover
      exact (run_message_certificates configuration execution found live message).placement_with_history history
        (required_message_placement c state row push error body message bounded placement) interim recover

#print axioms run_required_protocol_with_history

end Http3Engine.Refinement
