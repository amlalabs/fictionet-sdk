import Http3EngineSpec.PromiseContinuityControl

namespace Http3Engine.Refinement

theorem PromiseContinuity.processFrame (c : Config) (state : Connection)
    (id : Nat) (row : Stream) (frame : Frame) (duplicates excess repair : Bool) :
    PromiseContinuity state (Http3Engine.processFrame c state id row frame duplicates excess repair) := by
  classical
  unfold Http3Engine.processFrame
  cases kind : row.kind
  case control => exact .controlFrame c state id row frame duplicates
  case request | push =>
    cases frame with
    | unknown kind bytes =>
      dsimp only
      simp only [receiveUnknown]
      repeat' split
      all_goals exact .keep rfl rfl rfl rfl
    | data bytes => exact .messageData c state id row bytes
    | headers sec => exact .decodeFrameSection c state id row (.headers sec) sec excess repair
    | pushPromise pid sec =>
      dsimp only
      split
      · exact .keep rfl rfl rfl rfl
      · split
        · exact .keep rfl rfl rfl rfl
        · exact .decodeFrameSection c state id row (.pushPromise pid sec) sec excess repair
    | cancelPush _ | settings _ | goaway _ | maxPushId _ => exact .keep rfl rfl rfl rfl
  case «prefix» | pushPrefix | encoder | decoder | ignored => exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.receiveFrame (c : Config) (state : Connection)
    (id : Nat) (frame : Frame) (duplicates excess repair : Bool) :
    PromiseContinuity state (Http3Engine.receiveFrame c state id frame duplicates excess repair) := by
  classical
  unfold Http3Engine.receiveFrame
  split
  · exact .keep rfl rfl rfl rfl
  · rename_i row found
    split
    · exact .keep rfl rfl rfl rfl
    · split
      · exact .keep rfl rfl rfl rfl
      · split
        · exact .keep rfl rfl rfl rfl
        · split
          · exact .keep rfl rfl rfl rfl
          · split
            · exact .oversizedHeaders c state id row
            · split
              · dsimp only
                split <;> exact .keep rfl rfl rfl rfl
              · exact .processFrame c state id row frame duplicates excess repair

theorem PromiseContinuity.receiveSectionRequired (c : Config) (state : Connection)
    (id : Nat) (push : Option Nat) (encoded : Nat) :
    PromiseContinuity state (Http3Engine.receiveSectionRequired c state id push encoded) := by
  classical
  unfold Http3Engine.receiveSectionRequired
  dsimp only
  split
  · exact .keep rfl rfl rfl rfl
  · split
    · exact .keep rfl rfl rfl rfl
    · split
      · exact .keep rfl rfl rfl rfl
      · split
        · exact .keep rfl rfl rfl rfl
        · split <;> exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.receiveSectionPrefix (c : Config) (state : Connection)
    (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    PromiseContinuity state (Http3Engine.receiveSectionPrefix c state id push pfx) := by
  unfold Http3Engine.receiveSectionPrefix
  split
  · exact .keep rfl rfl rfl rfl
  · split
    · split
      · exact .keep rfl rfl rfl rfl
      · split
        · exact .keep rfl rfl rfl rfl
        · split <;> exact .keep rfl rfl rfl rfl
    · exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.receiveSectionComplete (c : Config) (state : Connection)
    (id : Nat) (sec : Section) (duplicates excess repair : Bool) :
    PromiseContinuity state (Http3Engine.receiveSectionComplete c state id sec duplicates excess repair) := by
  unfold Http3Engine.receiveSectionComplete
  split
  · exact .keep rfl rfl rfl rfl
  · rename_i row found
    split
    · split
      · exact .keep rfl rfl rfl rfl
      · dsimp only
        have cleared := PromiseContinuity.putStream state id { row with pending := [] }
        split
        · exact cleared.trans (PromiseContinuity.oversizedHeaders c _ id _)
        · exact cleared.trans (PromiseContinuity.processFrame c _ id _ _ duplicates excess repair)
    · exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.receiveSectionTooLarge (c : Config) (state : Connection) (id : Nat) :
    PromiseContinuity state (Http3Engine.receiveSectionTooLarge c state id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact .keep rfl rfl rfl rfl
  · exact .oversizedHeaders c state id _

theorem PromiseContinuity.receiveFinish (c : Config) (state : Connection) (id : Nat) :
    PromiseContinuity state (Http3Engine.receiveFinish c state id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact .keep rfl rfl rfl rfl
  · rename_i row found
    split
    · exact .keep rfl rfl rfl rfl
    · split
      · exact .keep rfl rfl rfl rfl
      · split
        · exact .processFinish c state id row
        · split <;> exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.resume (c : Config) (state : Connection) (id : Nat) (duplicates excess repair : Bool) :
    PromiseContinuity state (Http3Engine.resume c state id duplicates excess repair) := by
  classical
  unfold Http3Engine.resume
  split
  · exact .keep rfl rfl rfl rfl
  · rename_i row found
    split
    · exact .keep rfl rfl rfl rfl
    · split
      · exact .keep rfl rfl rfl rfl
      · rename_i first rest pending
        have advanced := PromiseContinuity.putStream state id { row with pending := rest }
        cases first with
        | frame frame => exact advanced.trans (PromiseContinuity.processFrame c _ id _ frame duplicates excess repair)
        | finish => exact advanced.trans (PromiseContinuity.processFinish c _ id _)
        | started _ | required _ => exact .keep rfl rfl rfl rfl

#print axioms PromiseContinuity.receiveFrame
#print axioms PromiseContinuity.receiveSectionComplete
#print axioms PromiseContinuity.receiveFinish
#print axioms PromiseContinuity.resume

end Http3Engine.Refinement
