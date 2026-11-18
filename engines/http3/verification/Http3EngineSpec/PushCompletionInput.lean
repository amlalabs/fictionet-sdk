import Http3EngineSpec.PushCompletionFields
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem DeliveredBy.processFrame {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config)
    (id : Nat) (row : Stream) (frame : Frame) (duplicates excess repair : Bool) :
    DeliveredBy known (Http3Engine.processFrame c state id row frame duplicates excess repair) := by
  classical
  unfold Http3Engine.processFrame
  cases kind : row.kind
  case control => exact valid.controlFrame c id row frame duplicates
  case request | push =>
    cases frame with
    | unknown kind bytes =>
      dsimp only
      split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid valid
    | data bytes => exact valid.messageData c id row bytes
    | headers sec => exact valid.decodeFrameSection c id row (.headers sec) sec excess repair
    | pushPromise pid sec =>
      dsimp only
      split
      · exact valid
      · split
        · exact valid
        · exact valid.decodeFrameSection c id row (.pushPromise pid sec) sec excess repair
    | cancelPush _ | settings _ | goaway _ | maxPushId _ => exact valid
  case «prefix» | pushPrefix | encoder | decoder | ignored => exact valid

theorem DeliveredBy.receiveFrame {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config)
    (id : Nat) (frame : Frame) (duplicates excess repair : Bool) :
    DeliveredBy known (Http3Engine.receiveFrame c state id frame duplicates excess repair) := by
  classical
  unfold Http3Engine.receiveFrame
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · split
            · exact valid.oversizedHeaders c id row
            · split
              · dsimp only
                split <;> exact valid
              · exact valid.processFrame c id row frame duplicates excess repair

theorem DeliveredBy.receiveSectionRequired {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) (push : Option Nat) (encoded : Nat) :
    DeliveredBy known (Http3Engine.receiveSectionRequired c state id push encoded) := by
  classical
  unfold Http3Engine.receiveSectionRequired
  dsimp only
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split <;> exact valid

theorem DeliveredBy.receiveSectionPrefix {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config)
    (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    DeliveredBy known (Http3Engine.receiveSectionPrefix c state id push pfx) := by
  unfold Http3Engine.receiveSectionPrefix
  split
  · exact valid
  · rename_i row found
    split
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · exact valid
    · exact valid

theorem DeliveredBy.receiveSectionComplete {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config)
    (id : Nat) (sec : Section) (duplicates excess repair : Bool) :
    DeliveredBy known (Http3Engine.receiveSectionComplete c state id sec duplicates excess repair) := by
  unfold Http3Engine.receiveSectionComplete
  split
  · exact valid
  · rename_i row found
    split
    · split
      · exact valid
      · dsimp only
        have cleared := valid.putStream id { row with pending := [] }
        split
        · exact cleared.oversizedHeaders c id _
        · exact cleared.processFrame c id _ _ duplicates excess repair
    · exact valid

theorem DeliveredBy.receiveSectionTooLarge {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) :
    DeliveredBy known (Http3Engine.receiveSectionTooLarge c state id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact valid
  · rename_i row found
    exact valid.oversizedHeaders c id row

/-- The only new delivered flag in the receiver is a successfully completed
push body. The premise records that concrete success, not the resulting flag. -/
theorem DeliveredBy.processFinish {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) (row : Stream)
    (completed : ∀ push, FinishablePush row push → known state.epoch push) :
    DeliveredBy known (Http3Engine.processFinish c state id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind
  case control | encoder | decoder | «prefix» | pushPrefix | ignored => exact valid
  case request =>
    dsimp only
    split
    · exact valid
    · split
      · apply DeliveredBy.cancelStream; exact valid
      · split
        · apply DeliveredBy.cancelStream; exact valid
        · exact valid
  case push push =>
    dsimp only
    split
    · exact valid
    · rename_i opened
      split
      · apply DeliveredBy.cancelStream; exact valid
      · rename_i started
        split
        · apply DeliveredBy.cancelStream; exact valid
        · rename_i complete
          apply DeliveredBy.emit
          split
          · exact valid
          · apply DeliveredBy.putPush
            · exact valid
            · intro _
              exact completed push ⟨kind, by simpa using opened, started,
                fun body => Classical.byContradiction (fun incomplete => complete ⟨body, incomplete⟩)⟩

theorem DeliveredBy.receiveFinish {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat)
    (completed : ∀ push, ImmediatePushFinish state id push → known state.epoch push) :
    DeliveredBy known (Http3Engine.receiveFinish c state id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · rename_i empty
          apply valid.processFinish c id row
          intro push finishable
          exact completed push ⟨row, found, by simpa using empty, finishable⟩
        · split <;> exact valid

theorem DeliveredBy.resume {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) (duplicates excess repair : Bool)
    (completed : ∀ push, ResumedPushFinish state id push → known state.epoch push) :
    DeliveredBy known (Http3Engine.resume c state id duplicates excess repair) := by
  classical
  unfold Http3Engine.resume
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · rename_i ready
      split
      · exact valid
      · rename_i first rest pending
        have advanced := valid.putStream id { row with pending := rest }
        cases first with
        | frame frame => exact advanced.processFrame c id _ frame duplicates excess repair
        | finish =>
          apply advanced.processFinish c id _
          intro push finishable
          exact completed push ⟨row, rest, found, pending,
            (not_or.mp ready).1 |> Classical.not_not.mp,
            (not_or.mp ready).2 |> Classical.not_not.mp, finishable⟩
        | started _ | required _ => exact valid

#print axioms DeliveredBy.receiveFrame
#print axioms DeliveredBy.processFinish
#print axioms DeliveredBy.receiveFinish
#print axioms DeliveredBy.resume

end Http3Engine.Refinement
