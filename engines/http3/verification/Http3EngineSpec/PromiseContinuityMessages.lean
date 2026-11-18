import Http3EngineSpec.PromiseContinuityFields

namespace Http3Engine.Refinement

theorem PromiseContinuity.oversizedHeaders (c : Config) (state : Connection) (id : Nat) (row : Stream) :
    PromiseContinuity state (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · apply PromiseContinuity.trans ?_ (PromiseContinuity.emit _ _ _)
    exact (PromiseContinuity.putStream state id _).trans (PromiseContinuity.abandon c _ id)
  · exact .cancelStream c state id .message

theorem PromiseContinuity.messageData (c : Config) (state : Connection) (id : Nat) (row : Stream) (bytes : Bytes) :
    PromiseContinuity state (Http3Engine.messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact .keep rfl rfl rfl rfl
  · split
    · exact .keep rfl rfl rfl rfl
    · dsimp only
      split
      · exact .cancelStream c state id .message
      · exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.messageHeaders (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (raw : List FieldLine) (repair : Bool) :
    PromiseContinuity state (Http3Engine.messageHeaders c state id row raw repair) := by
  classical
  unfold Http3Engine.messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  split
  · exact .oversizedHeaders c state id row
  · split
    · exact .keep rfl rfl rfl rfl
    · split
      · split
        · split
          · exact .cancelStream c state id .message
          · split
            · exact .cancelStream c state id .message
            · split <;> exact .keep rfl rfl rfl rfl
        · split
          · exact .keep rfl rfl rfl rfl
          · exact .cancelStream c state id .message
      · split
        · exact .keep rfl rfl rfl rfl
        · exact .cancelStream c state id .message
      · exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.decodeFrameSection (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (frame : Frame) (sec : Section) (excess repair : Bool) :
    PromiseContinuity state (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact .connectionError state .decompression
  · exact .oversizedHeaders c state id row
  · split
    · exact .connectionError state .decompression
    · dsimp only
      split
      · apply PromiseContinuity.trans ?_ (PromiseContinuity.messageHeaders c _ _ _ _ _)
        split <;> exact .keep rfl rfl rfl rfl
      · apply PromiseContinuity.trans ?_ (PromiseContinuity.promiseFields c _ _ _ _ _)
        split <;> exact .keep rfl rfl rfl rfl
      · exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.processFinish (c : Config) (state : Connection) (id : Nat) (row : Stream) :
    PromiseContinuity state (Http3Engine.processFinish c state id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind
  case control | encoder | decoder | «prefix» | pushPrefix | ignored => exact .keep rfl rfl rfl rfl
  case request =>
    dsimp only
    split
    · exact .refl state
    · split
      · exact (PromiseContinuity.putStream state id _).trans (PromiseContinuity.cancelStream c _ id _)
      · split
        · exact (PromiseContinuity.putStream state id _).trans (PromiseContinuity.cancelStream c _ id _)
        · exact .keep rfl rfl rfl rfl
  case push push =>
    dsimp only
    split
    · exact .refl state
    · split
      · exact (PromiseContinuity.putStream state id _).trans (PromiseContinuity.cancelStream c _ id _)
      · split
        · exact (PromiseContinuity.putStream state id _).trans (PromiseContinuity.cancelStream c _ id _)
        · apply PromiseContinuity.trans ?_ (PromiseContinuity.emit _ _ _)
          split
          · exact .keep rfl rfl rfl rfl
          · rename_i previous found
            apply (PromiseContinuity.putStream state id _).trans
            exact PromiseContinuity.putPush _ _ _ (by simp [found]) (by simp [found]) (by simp)

theorem PromiseContinuity.fold (state : Connection) (step : Connection → Nat → Connection) (ids : List Nat)
    (preserved : ∀ next id, PromiseContinuity next (step next id)) :
    PromiseContinuity state (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact .refl state
  | cons id ids ih => exact (preserved state id).trans (ih (state := step state id))

#print axioms PromiseContinuity.messageHeaders
#print axioms PromiseContinuity.decodeFrameSection
#print axioms PromiseContinuity.processFinish

end Http3Engine.Refinement
