import Http3EngineSpec.FramePayload
import Http3EngineSpec.PromiseSnapshot
import Http3EngineSpec.PeerErrorRefinement
import Http3EngineSpec.PeerPushRefinement

namespace Http3Engine.Refinement

open Classical

theorem promise_role_error (connection : Http3Spec.ConnState) (kind : Http3Spec.MsgKind)
    (message : Http3Spec.MsgState) (make : Http3Spec.MsgState → Http3Spec.StreamState)
    (raw : Http3Spec.RawFrame) (fields : List FieldLine) (recover : Bool)
    (type : raw.type = Http3Spec.FrameType.pushPromise) (wrong : kind ≠ .response) :
    Http3Spec.Err.conn .frameUnexpected ∈
      (Http3Spec.decodedMessageFrame connection kind message false make raw fields recover).must := by
  simp [Http3Spec.decodedMessageFrame, type, wrong, Http3Spec.errIf]

theorem promise_tunnel_error (connection : Http3Spec.ConnState) (kind : Http3Spec.MsgKind)
    (message : Http3Spec.MsgState) (make : Http3Spec.MsgState → Http3Spec.StreamState)
    (raw : Http3Spec.RawFrame) (fields : List FieldLine) (recover : Bool)
    (type : raw.type = Http3Spec.FrameType.pushPromise) (tunnel : message.tunnel = true) :
    Http3Spec.Err.conn .frameUnexpected ∈
      (Http3Spec.decodedMessageFrame connection kind message false make raw fields recover).must := by
  simp [Http3Spec.decodedMessageFrame, Http3Spec.msgFrame, type, tunnel,
    Http3Spec.FrameType.pushPromise, Http3Spec.FrameType.data, Http3Spec.isDefinedFrameType]

theorem promise_id_error (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (make : Http3Spec.MsgState → Http3Spec.StreamState) (raw : Http3Spec.RawFrame)
    (push : Nat) (bytes : Bytes) (fields : List FieldLine) (recover : Bool)
    (payload : (Http3Spec.checkPayload raw).frame = some (.pushPromise push bytes))
    (beyond : Http3Spec.beyondMaxPushId connection.maxPushId push = true) :
    Http3Spec.Err.conn .idError ∈
      (Http3Spec.decodedMessageFrame connection .response message false make raw fields recover).must := by
  have clean := (promise_payload_clean payload).1
  simp only [Http3Spec.decodedMessageFrame, clean]
  split <;> simp [beyond, Http3Spec.errIf]

theorem promise_placement_shape (c : Config) (state : Connection) (row : Stream)
    (push : Nat) (sec : Section) (source : row.kind = .request ∨ ∃ p, row.kind = .push p) :
    placementError c state row (.pushPromise push sec) =
      if c.role ≠ .client ∨ row.kind ≠ .request ∨ row.tunnel then some .frameUnexpected
      else if ¬ VarInt push ∨ ¬ (∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum)
        then some .id else none := by
  rcases source with request | ⟨p, pushed⟩ <;> simp only [placementError, *]

/-- Placement errors retain their required connection scope even though
the QPACK field body is intentionally left unread at this point. -/
theorem promise_payload_placement_refines (c : Config) (state : Connection) (row : Stream)
    (raw : Http3Spec.RawFrame) (push : Nat) (bytes : Bytes) (sec : Section)
    (error : Error) (fields : List FieldLine) (interim recover : Bool)
    (make : Http3Spec.MsgState → Http3Spec.StreamState)
    (source : row.kind = .request ∨ ∃ p, row.kind = .push p)
    (payload : (Http3Spec.checkPayload raw).frame = some (.pushPromise push bytes))
    (misplaced : placementError c state row (.pushPromise push sec) = some error) :
    ∃ code, error = Error.ofHttpError code ∧ Http3Spec.Err.conn code ∈
      (Http3Spec.decodedMessageFrame (promiseSnapshot c state) (receivingMessageKind c row)
        (receivingMeaning row interim) false make raw fields recover).must := by
  classical
  have type : raw.type = Http3Spec.FrameType.pushPromise :=
    (payload_frame_type raw (.pushPromise push bytes) payload).symm
  have bounded := (promise_payload_clean payload).2
  rw [promise_placement_shape c state row push sec source] at misplaced
  by_cases wrong : c.role ≠ .client ∨ row.kind ≠ .request ∨ row.tunnel = true
  · simp only [wrong, ite_true, Option.some.injEq] at misplaced
    subst error
    refine ⟨.frameUnexpected, rfl, ?_⟩
    rcases wrong with role | kind | tunnel
    · apply promise_role_error _ _ _ _ _ _ _ type
      rcases source with request | ⟨p, pushed⟩ <;>
        cases roleValue : c.role <;>
        simp_all [receivingMessageKind, ReceivingResponse, responseMessageKind]
    · apply promise_role_error _ _ _ _ _ _ _ type
      rcases source with request | ⟨p, pushed⟩
      · exact False.elim (kind request)
      · simp [receivingMessageKind, ReceivingResponse, responseMessageKind, pushed]
    · exact promise_tunnel_error _ _ _ _ _ _ _ type tunnel
  · have client : c.role = .client := by tauto
    have request : row.kind = .request := by tauto
    have ungranted : ¬ ∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum := by
      by_contra granted
      simp [wrong, bounded, granted] at misplaced
    simp [wrong, ungranted] at misplaced
    subst error
    refine ⟨.idError, rfl, ?_⟩
    have response : receivingMessageKind c row = .response := by
      simp [receivingMessageKind, ReceivingResponse, responseMessageKind, client, request]
    rw [response]
    apply promise_id_error _ _ _ raw push bytes fields recover payload
    exact (push_beyond_max state.sentMaximumPush push).mpr ungranted

theorem promise_placement_refines (c : Config) (state : Connection) (row : Stream)
    (raw : Http3Spec.RawFrame) (limits : Qpack.Limits) (push : Nat) (sec : Section)
    (error : Error) (fields : List FieldLine) (interim recover : Bool)
    (make : Http3Spec.MsgState → Http3Spec.StreamState)
    (source : row.kind = .request ∨ ∃ p, row.kind = .push p)
    (parsed : decodePeerFrame limits c state row raw = .ok (.pushPromise push sec))
    (misplaced : placementError c state row (.pushPromise push sec) = some error) :
    ∃ code, error = Error.ofHttpError code ∧ Http3Spec.Err.conn code ∈
      (Http3Spec.decodedMessageFrame (promiseSnapshot c state) (receivingMessageKind c row)
        (receivingMeaning row interim) false make raw fields recover).must := by
  obtain ⟨bytes, payload⟩ := decoded_frame_payload limits c state row raw (.pushPromise push sec) parsed
  exact promise_payload_placement_refines c state row raw push bytes sec error fields interim recover
    make source payload misplaced

#print axioms promise_role_error
#print axioms promise_tunnel_error
#print axioms promise_id_error
#print axioms promise_payload_placement_refines
#print axioms promise_placement_refines

end Http3Engine.Refinement
