import Http3EngineSpec.PromisePlacementRefinement

namespace Http3Engine.Refinement

/-- Placement is independent of fields that have not yet been decoded.
The named error is required for every possible decoded list. -/
def MessagePlacementRefines (c : Config) (state : Connection) (row : Stream)
    (raw : Http3Spec.RawFrame) (error : Error) : Prop :=
  ∃ code, error = Error.ofHttpError code ∧ ∀ fields interim recover make,
    Http3Spec.Err.conn code ∈
      (Http3Spec.decodedMessageFrame (promiseSnapshot c state) (receivingMessageKind c row)
        (receivingMeaning row interim) false make raw fields recover).must

theorem receive_placement_error (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (frame : Frame) (duplicates excess recover : Bool) (error : Error)
    (found : state.streams id = some row) (source : FramedSource row)
    (misplaced : placementError c state row frame = some error) :
    receiveFrame c state id frame duplicates excess recover = connectionError state error := by
  have active : row.kind ≠ .ignored := by
    rcases source.2 with control | request | ⟨push, pushed⟩ <;> simp [*]
  simp [receiveFrame, found, source.1, active, misplaced]

theorem message_placement_refines (c : Config) (state : Connection) (row : Stream)
    (raw : Http3Spec.RawFrame) (limits : Qpack.Limits) (frame : Frame) (error : Error)
    (source : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (bounded : VarInt raw.type)
    (parsed : decodePeerFrame limits c state row raw = .ok frame)
    (misplaced : placementError c state row frame = some error) :
    MessagePlacementRefines c state row raw error := by
  classical
  have type := decoded_frame_type limits c state row raw frame parsed
  cases frame with
  | data bytes =>
    rcases source with request | ⟨push, pushed⟩ <;> simp [placementError, *] at misplaced
  | headers sec =>
    have errorIs : error = .frameUnexpected := by
      rcases source with request | ⟨push, pushed⟩ <;>
        simp only [placementError, *] at misplaced <;> split_ifs at misplaced <;> simp_all
    subst error
    refine ⟨.frameUnexpected, rfl, ?_⟩
    intro fields interim recover make
    have rawIs : raw = ⟨Http3Spec.FrameType.headers, raw.payload⟩ := by
      cases raw
      simp_all [frameType]
    rw [rawIs]
    exact misplaced_headers c state row sec _ _ interim false recover make raw.payload fields source misplaced
  | pushPromise push sec =>
    obtain ⟨code, same, _⟩ := promise_placement_refines c state row raw limits push sec error [] false false
      .response source parsed misplaced
    refine ⟨code, same, ?_⟩
    intro fields interim recover make
    obtain ⟨other, equal, permitted⟩ := promise_placement_refines c state row raw limits push sec error fields
      interim recover make source parsed misplaced
    have codes : code = other := by
      have numeric := congrArg Error.code (same.symm.trans equal)
      rw [http_error_code, http_error_code] at numeric
      cases code <;> cases other <;> simp_all [Http3Spec.H3Error.code]
    simpa only [codes] using permitted
  | cancelPush push | settings settings | goaway bound | maxPushId push =>
    have errorIs : error = .frameUnexpected := by
      rcases source with request | ⟨push, pushed⟩ <;> simpa [placementError, *] using misplaced.symm
    subst error
    refine ⟨.frameUnexpected, rfl, ?_⟩
    intro fields interim recover make
    apply message_control_frame
    simp only [frameType] at type
    simp [← type]
  | unknown kind bytes =>
    rcases decoded_unknown_kind limits c state row raw kind bytes parsed bounded with reserved | unknown
    · have forbidden : ¬ UnknownFrame kind := by
        intro known
        exact Bool.noConfusion (reserved.symm.trans known.2.2)
      have errorIs : error = .frameUnexpected := by
        rcases source with request | ⟨push, pushed⟩ <;> simpa [placementError, *, forbidden] using misplaced.symm
      subst error
      refine ⟨.frameUnexpected, rfl, ?_⟩
      intro fields interim recover make
      apply message_reserved_frame
      simpa only [← type, frameType] using reserved
    · rcases source with request | ⟨push, pushed⟩ <;> simp [placementError, *] at misplaced

#print axioms receive_placement_error
#print axioms message_placement_refines

end Http3Engine.Refinement
