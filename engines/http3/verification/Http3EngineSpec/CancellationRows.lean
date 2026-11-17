import Http3EngineSpec.ReceiveWindowControl

namespace Http3Engine.Refinement

theorem emitControl_streams (state : Connection) (frame : Frame) :
    (Http3Engine.emitControl state frame).streams = state.streams := by
  unfold Http3Engine.emitControl
  split <;> rfl

theorem emitControl_pushes (state : Connection) (frame : Frame) :
    (Http3Engine.emitControl state frame).pushes = state.pushes := by
  unfold Http3Engine.emitControl
  split <;> rfl

theorem emitControl_sent_goaway (state : Connection) (frame : Frame) :
    (Http3Engine.emitControl state frame).sentGoaway = state.sentGoaway := by
  unfold Http3Engine.emitControl
  split <;> rfl

theorem abandon_other_stream (c : Config) (state : Connection) (id other : Nat)
    (different : other ≠ id) : (Http3Engine.abandon c state id).streams other = state.streams other := by
  unfold Http3Engine.abandon
  repeat' split
  all_goals simp [Http3Engine.putStream, different]

theorem abandon_receiving_open (c : Config) (state : Connection) (id : Nat) :
    ((Http3Engine.abandon c state id).streams id).map Stream.receivingOpen =
      (state.streams id).map Stream.receivingOpen := by
  unfold Http3Engine.abandon
  split
  · rfl
  · rename_i row found
    split
    · rfl
    · simp [Http3Engine.putStream, found]

theorem cancel_other_stream (c : Config) (state : Connection) (id other : Nat)
    (error : Error) (known : Bool) (different : other ≠ id) :
    (Http3Engine.cancelStream c state id error known).streams other = state.streams other := by
  classical
  unfold Http3Engine.cancelStream
  split
  · rfl
  · dsimp only
    simp only [Http3Engine.emit]
    split
    · split
      · rw [abandon_other_stream _ _ _ _ different]
        simp [Http3Engine.putStream, different]
      · simp only [Http3Engine.putPush]
        rw [abandon_other_stream _ _ _ _ different]
        simp [Http3Engine.putStream, different]
    · rw [abandon_other_stream _ _ _ _ different]
      simp [Http3Engine.putStream, different]

theorem cancel_receiving_closed (c : Config) (state : Connection) (id : Nat)
    (error : Error) (known : Bool) :
    ∀ row, (Http3Engine.cancelStream c state id error known).streams id = some row →
      row.receivingOpen = false := by
  classical
  unfold Http3Engine.cancelStream
  split
  · rename_i absent
    intro row found
    simp [absent] at found
  · dsimp only
    simp only [Http3Engine.emit]
    split
    · split
      all_goals
        intro row found
        try simp only [Http3Engine.putPush] at found
        have seen := congrArg (Option.map Stream.receivingOpen) found
        rw [abandon_receiving_open] at seen
        simpa [Http3Engine.putStream] using seen.symm
    · intro row found
      have seen := congrArg (Option.map Stream.receivingOpen) found
      rw [abandon_receiving_open] at seen
      simpa [Http3Engine.putStream] using seen.symm

theorem cancel_open_before (c : Config) (state : Connection) (id : Nat)
    (error : Error) (known : Bool) {other : Nat} {row : Stream}
    (found : (Http3Engine.cancelStream c state id error known).streams other = some row)
    (opened : row.receivingOpen = true) : other ≠ id ∧ state.streams other = some row := by
  have different : other ≠ id := by
    intro same
    subst other
    have closed := cancel_receiving_closed c state id error known row found
    simp [opened] at closed
  exact ⟨different, by rwa [cancel_other_stream c state id other error known different] at found⟩

theorem reject_open_before (c : Config) (state : Connection) (push : Nat)
    {id : Nat} {row : Stream} (found : (Http3Engine.rejectPush c state push).streams id = some row)
    (opened : row.receivingOpen = true) : state.streams id = some row := by
  unfold Http3Engine.rejectPush at found
  split at found
  · exact found
  · split at found
    · exact found
    · dsimp only at found
      split at found
      · split at found <;> simpa only [emitControl_streams, Http3Engine.putPush] using found
      · have old := (cancel_open_before c _ _ .requestCancelled false found opened).2
        split at old <;> simpa only [emitControl_streams, Http3Engine.putPush] using old

theorem abandon_pushes (c : Config) (state : Connection) (id : Nat) :
    (Http3Engine.abandon c state id).pushes = state.pushes := by
  unfold Http3Engine.abandon
  repeat' split
  all_goals rfl

theorem abandon_sent_goaway (c : Config) (state : Connection) (id : Nat) :
    (Http3Engine.abandon c state id).sentGoaway = state.sentGoaway := by
  unfold Http3Engine.abandon
  repeat' split
  all_goals rfl

theorem cancel_other_push (c : Config) (state : Connection) (id push : Nat)
    (error : Error) (known : Bool)
    (different : ∀ row, state.streams id = some row → row.kind ≠ .push push) :
    (Http3Engine.cancelStream c state id error known).pushes push = state.pushes push := by
  classical
  unfold Http3Engine.cancelStream
  split
  · rfl
  · rename_i row found
    dsimp only
    simp only [Http3Engine.emit]
    cases kind : row.kind <;> dsimp only <;>
      try { rw [abandon_pushes]; rfl }
    rename_i number
    split
    · rw [abandon_pushes]; rfl
    · have unequal : push ≠ number := by
        intro same
        subst push
        exact different row found kind
      simp only [Http3Engine.putPush, unequal, ite_false]
      rw [abandon_pushes]
      rfl

theorem cancel_sent_goaway (c : Config) (state : Connection) (id : Nat) (error : Error) (known : Bool) :
    (Http3Engine.cancelStream c state id error known).sentGoaway = state.sentGoaway := by
  unfold Http3Engine.cancelStream
  split
  · rfl
  · dsimp only
    simp only [Http3Engine.emit]
    split
    · split
      all_goals
        try simp only [Http3Engine.putPush]
        rw [abandon_sent_goaway]
        rfl
    · rw [abandon_sent_goaway]
      rfl

theorem reject_sent_goaway (c : Config) (state : Connection) (push : Nat) :
    (Http3Engine.rejectPush c state push).sentGoaway = state.sentGoaway := by
  unfold Http3Engine.rejectPush
  split
  · rfl
  · split
    · rfl
    · dsimp only
      split
      · split <;> simp only [emitControl_sent_goaway, Http3Engine.putPush]
      · rw [cancel_sent_goaway]
        split <;> simp only [emitControl_sent_goaway, Http3Engine.putPush]

theorem fold_sent_goaway (step : Connection → Nat → Connection) (ids : List Nat) (state : Connection)
    (same : ∀ next id, (step next id).sentGoaway = next.sentGoaway) :
    (ids.foldl step state).sentGoaway = state.sentGoaway := by
  induction ids generalizing state with
  | nil => rfl
  | cons id rest ih => rw [List.foldl_cons, ih, same]

#print axioms cancel_open_before
#print axioms reject_open_before
#print axioms cancel_other_push
#print axioms reject_sent_goaway

end Http3Engine.Refinement
