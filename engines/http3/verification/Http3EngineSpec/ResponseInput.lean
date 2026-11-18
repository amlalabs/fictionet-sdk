import Http3EngineSpec.ResponseControl
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem ResponseState.decodeFrameSection {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (row : Stream) (frame : Frame) (sec : Section)
    (excess repair : Bool) (declaration : CheckedReceiving row) (context : PushContext c state)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (promise : ∀ push other, frame = .pushPromise push other → c.role = .client) :
    ResponseState (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid
  · exact valid.oversizedHeaders c id row declaration
  · rename_i fields refs decoded
    split
    · exact valid
    · have acknowledged : ResponseState (if sec.required = 0 then state else
          { state with qpack := { state.qpack with feedback := state.qpack.feedback ++ [(.sectionAck id, sec.required)] } }) := by
        split <;> exact valid
      dsimp only
      cases frame with
      | headers fieldSection => exact acknowledged.messageHeaders c id row fields repair declaration message
      | pushPromise pid fieldSection =>
        apply acknowledged.promiseFields c id pid fields repair
        · split <;> exact context
        · exact promise pid fieldSection rfl
      | data _ | settings _ | cancelPush _ | goaway _ | maxPushId _ | unknown _ _ => exact valid

theorem ResponseState.processFrame {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (row : Stream) (frame : Frame) (duplicates excess repair : Bool)
    (declaration : CheckedReceiving row) (context : PushContext c state) :
    ResponseState (Http3Engine.processFrame c state id row frame duplicates excess repair) := by
  classical
  unfold Http3Engine.processFrame
  cases kind : row.kind
  case control => exact valid.controlFrame c id row frame duplicates declaration
  case request | push =>
    cases frame with
    | unknown kind bytes =>
      dsimp only
      split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid (valid.connectionError _)
    | data bytes => exact valid.messageData c id row bytes declaration
    | headers sec =>
      apply valid.decodeFrameSection c id row (.headers sec) sec excess repair declaration context
      · simp [kind]
      · intro push other impossible; cases impossible
    | pushPromise pid sec =>
      dsimp only
      split
      · exact valid
      · split
        · exact valid
        · apply valid.decodeFrameSection c id row (.pushPromise pid sec) sec excess repair declaration context
          · simp [kind]
          · intros; tauto
    | cancelPush _ | settings _ | goaway _ | maxPushId _ => exact valid
  case «prefix» | pushPrefix | encoder | decoder | ignored => exact valid

theorem ResponseState.receiveFrame {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (frame : Frame) (duplicates excess repair : Bool) (context : PushContext c state) :
    ResponseState (Http3Engine.receiveFrame c state id frame duplicates excess repair) := by
  classical
  unfold Http3Engine.receiveFrame
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · split
            · exact valid.oversizedHeaders c id row declaration
            · split
              · dsimp only
                split
                · exact valid.connectionError _
                apply valid.putStream; exact declaration
              · exact valid.processFrame c id row frame duplicates excess repair declaration context

theorem ResponseState.receiveSectionRequired {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (push : Option Nat) (encoded : Nat) :
    ResponseState (Http3Engine.receiveSectionRequired c state id push encoded) := by
  classical
  unfold Http3Engine.receiveSectionRequired
  dsimp only
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid.connectionError _
          apply valid.putStream; exact declaration

theorem ResponseState.receiveSectionPrefix {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    ResponseState (Http3Engine.receiveSectionPrefix c state id push pfx) := by
  unfold Http3Engine.receiveSectionPrefix
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    split
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · apply valid.putStream
            exact declaration
    · exact valid

theorem ResponseState.receiveSectionComplete {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (sec : Section) (duplicates excess repair : Bool) (context : PushContext c state) :
    ResponseState (Http3Engine.receiveSectionComplete c state id sec duplicates excess repair) := by
  unfold Http3Engine.receiveSectionComplete
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    split
    · split
      · exact valid
      · dsimp only
        have cleared := valid.putStream id { row with pending := [] } declaration
        split
        · exact cleared.oversizedHeaders c id _ declaration
        · exact cleared.processFrame c id { row with pending := [] } _ duplicates excess repair declaration
            (context.keep found _ rfl rfl (fun open_ => open_))
    · exact valid

theorem ResponseState.receiveSectionTooLarge {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) : ResponseState (Http3Engine.receiveSectionTooLarge c state id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact valid
  · rename_i row found
    exact valid.oversizedHeaders c id row (valid id row found)

theorem ResponseState.processFinish {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (row : Stream) (declaration : CheckedReceiving row) :
    ResponseState (Http3Engine.processFinish c state id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind
  case control | encoder | decoder => exact valid
  case «prefix» | pushPrefix | ignored =>
    apply valid.putStream
    simpa only [CheckedReceiving, kind] using declaration.shut
  case request | push =>
    dsimp only
    split
    · exact valid
    · split
      · apply ResponseState.cancelStream
        apply valid.putStream
        simpa only [CheckedReceiving, kind] using declaration.shut
      · split
        · apply ResponseState.cancelStream
          apply valid.putStream
          simpa only [CheckedReceiving, kind] using declaration.shut
        · apply ResponseState.emit
          first
          | (apply valid.putStream; simpa only [CheckedReceiving, kind] using declaration.finish)
          | (split <;> apply valid.putStream <;> simpa only [CheckedReceiving, kind] using declaration.finish)

theorem ResponseState.receiveFinish {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) : ResponseState (Http3Engine.receiveFinish c state id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    split
    · exact valid
    · split
      · apply valid.putStream
        exact declaration.shut
      · split
        · exact valid.processFinish c id row declaration
        · split
          · exact valid
          · apply valid.putStream
            exact declaration

theorem ResponseState.resume {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (duplicates excess repair : Bool) (context : PushContext c state) :
    ResponseState (Http3Engine.resume c state id duplicates excess repair) := by
  unfold Http3Engine.resume
  split
  · exact valid
  · rename_i row found
    have declaration := valid id row found
    split
    · exact valid
    · split
      · exact valid
      · rename_i first rest pending
        have advanced := valid.putStream id { row with pending := rest } declaration
        cases first with
        | frame frame =>
          exact advanced.processFrame c id { row with pending := rest } frame duplicates excess repair declaration
            (context.keep found _ rfl rfl (fun open_ => open_))
        | finish => exact advanced.processFinish c id _ declaration
        | started _ | required _ => exact valid

#print axioms ResponseState.receiveFrame
#print axioms ResponseState.receiveSectionComplete
#print axioms ResponseState.receiveFinish
#print axioms ResponseState.resume

end Http3Engine.Refinement
