import Http3EngineSpec.GrantProjection

namespace Http3Engine.Refinement

/-- Unknown-input accounting changes no stream grant (RFC 9114 section 10.5). -/
@[simp] theorem grants_receive_unknown (c : Config) (state : Connection) (count : Nat) :
    grantView (receiveUnknown c state count) = grantView state := by
  unfold receiveUnknown
  split <;> rfl

@[simp] theorem grants_goaway_stream (c : Config) (state : Connection) (bound id : Nat) :
    grantView (Http3Engine.goawayStream c state bound id) = grantView state := by
  unfold Http3Engine.goawayStream
  repeat' first | rfl | simp only [grants_cancel_stream] | split

@[simp] theorem grants_reject_push (c : Config) (state : Connection) (push : Nat) :
    grantView (Http3Engine.rejectPush c state push) = grantView state := by
  unfold Http3Engine.rejectPush
  repeat' first
    | rfl
    | simp only [grants_cancel_stream]
    | simp only [grants_emit_control]
    | split

theorem grants_reject_fold (c : Config) (state : Connection) (ids : List Nat) (bound : Nat) :
    grantView (ids.foldl (fun next push => if bound ≤ push then Http3Engine.rejectPush c next push else next) state) =
      grantView state := by
  apply grants_fold
  intro next push
  split
  · exact grants_reject_push c next push
  · rfl

@[simp] theorem grants_control_frame (c : Config) (state : Connection)
    (id : Nat) (row : Stream) (frame : Frame) (duplicates : Bool) :
    grantView (Http3Engine.controlFrame c state id row frame duplicates) = grantView state := by
  classical
  cases frame <;> simp only [Http3Engine.controlFrame, Bool.false_eq_true, and_false, and_true, ite_false]
  case goaway bound =>
    split
    · rfl
    · split
      · rfl
      · rw [grants_emit]
        split
        · rw [grants_reject_fold]
          exact (grants_fold _ _ _ (fun next sid => grants_goaway_stream c next bound sid)).trans rfl
        · exact (grants_fold _ _ _ (fun next sid => grants_goaway_stream c next bound sid)).trans rfl
  case cancelPush push =>
    generalize (if c.role = .server then state.peerMaximumPush else state.sentMaximumPush) = maximum
    repeat' first | rfl | simp only [grants_cancel_stream] | split
  all_goals repeat' first | rfl | simp only [grants_receive_unknown] | split

@[simp] theorem grants_send_goaway (c : Config) (state : Connection) (bound : Nat) :
    grantView (Http3Engine.sendGoaway c state bound) = grantView { state with sentGoaway := some bound } := by
  classical
  unfold Http3Engine.sendGoaway
  split
  · rw [grants_reject_fold, grants_emit_control]
  · trans grantView (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound))
    · apply grants_fold
      intro next id
      repeat' first | rfl | simp only [grants_cancel_stream] | split
    · rw [grants_emit_control]

#print axioms grants_control_frame
#print axioms grants_send_goaway

end Http3Engine.Refinement
