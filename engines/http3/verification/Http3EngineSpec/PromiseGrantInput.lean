import Http3EngineSpec.PromiseGrant
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem PromiseGrant.controlFrame {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (row : Stream) (frame : Frame) (duplicates : Bool) :
    PromiseGrant c (Http3Engine.controlFrame c state id row frame duplicates) := by
  classical
  cases frame <;> simp only [Http3Engine.controlFrame, Bool.false_eq_true,
    and_false, and_true, ite_false]
  case settings settings =>
    repeat' split
    all_goals exact valid
  case goaway bound =>
    split
    · exact valid
    · split
      · exact valid
      · have cancelled := (show PromiseGrant c { state with peerGoaway := some bound } from valid).fold
          (fun next sid => Http3Engine.goawayStream c next bound sid) state.streamIds
          (fun next sid good => good.goawayStream bound sid)
        apply PromiseGrant.emit
        split
        · apply cancelled.fold
          intro next push good
          split
          · exact good.rejectPush push
          · exact good
        · exact cancelled
  case maxPushId push =>
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · rename_i allowed
          have kept := (not_or.mp allowed).2
          exact valid.raisePeer push
            (fun old found => Nat.le_of_not_lt (fun below => kept ⟨old, found, below⟩))
  case cancelPush push =>
    split
    · exact valid
    · generalize (if c.role = .server then state.peerMaximumPush else state.sentMaximumPush) = maximum
      split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · rename_i absent
            have updated := valid.cancelEntry push { firstSeen := state.now } rfl
              (fun server none => absent (Or.inl ⟨server, none⟩))
            split
            · exact updated
            · exact updated.cancelStream _ .requestCancelled
  case unknown kind bytes =>
    split
    · exact valid
    · split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid (valid.connectionError _)
  case data | headers | pushPromise => split <;> exact valid

theorem PromiseGrant.processFrame {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (row : Stream) (frame : Frame) (duplicates excess repair : Bool) :
    PromiseGrant c (Http3Engine.processFrame c state id row frame duplicates excess repair) := by
  classical
  unfold Http3Engine.processFrame
  cases kind : row.kind
  case control => exact valid.controlFrame id row frame duplicates
  case request | push =>
    cases frame with
    | unknown kind bytes =>
      dsimp only
      split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid (valid.connectionError _)
    | data bytes => exact valid.messageData id row bytes
    | headers sec =>
      exact valid.decodeFrameSection id row (.headers sec) sec excess repair
        (fun _ _ same => Frame.noConfusion same)
    | pushPromise pid sec =>
      dsimp only
      split
      · exact valid
      · rename_i placed
        split
        · exact valid
        · rename_i allowed
          have client : c.role = .client := not_not.mp (not_or.mp placed).1
          have bound := not_not.mp (not_or.mp allowed).2
          refine valid.decodeFrameSection id row (.pushPromise pid sec) sec excess repair ?_
          intro push promised same
          cases same
          exact ⟨client, bound⟩
    | cancelPush _ | settings _ | goaway _ | maxPushId _ => exact valid
  case «prefix» | pushPrefix | encoder | decoder | ignored => exact valid

theorem PromiseGrant.receiveFrame {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (frame : Frame) (duplicates excess repair : Bool) :
    PromiseGrant c (Http3Engine.receiveFrame c state id frame duplicates excess repair) := by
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
            · exact valid.oversizedHeaders id row
            · split
              · dsimp only
                split <;> exact valid
              · exact valid.processFrame id row frame duplicates excess repair

theorem PromiseGrant.receiveSectionRequired {c : Config} {state : Connection}
    (valid : PromiseGrant c state) (id : Nat) (push : Option Nat) (encoded : Nat) :
    PromiseGrant c (Http3Engine.receiveSectionRequired c state id push encoded) := by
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

theorem PromiseGrant.receiveSectionPrefix {c : Config} {state : Connection}
    (valid : PromiseGrant c state) (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    PromiseGrant c (Http3Engine.receiveSectionPrefix c state id push pfx) := by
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

theorem PromiseGrant.receiveSectionComplete {c : Config} {state : Connection}
    (valid : PromiseGrant c state) (id : Nat) (sec : Section) (duplicates excess repair : Bool) :
    PromiseGrant c (Http3Engine.receiveSectionComplete c state id sec duplicates excess repair) := by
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
        · exact cleared.oversizedHeaders id _
        · exact cleared.processFrame id _ _ duplicates excess repair
    · exact valid

theorem PromiseGrant.receiveSectionTooLarge {c : Config} {state : Connection}
    (valid : PromiseGrant c state) (id : Nat) :
    PromiseGrant c (Http3Engine.receiveSectionTooLarge c state id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact valid
  · rename_i row found
    exact valid.oversizedHeaders id row

theorem PromiseGrant.processFinish {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (row : Stream) :
    PromiseGrant c (Http3Engine.processFinish c state id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind
  case control | encoder | decoder => exact valid
  case «prefix» | pushPrefix | ignored =>
    exact valid
  case request | push =>
    dsimp only
    split
    · exact valid
    · split
      · apply PromiseGrant.cancelStream
        exact valid
      · split
        · apply PromiseGrant.cancelStream
          exact valid
        · apply PromiseGrant.emit
          first
          | exact valid
          | (split
             · exact valid
             · rename_i previous foundPush
               exact (valid.putStream _ _).putPushSame _ _ previous foundPush rfl rfl (Or.inr rfl))

theorem PromiseGrant.receiveFinish {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) : PromiseGrant c (Http3Engine.receiveFinish c state id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid.processFinish id row
        · split
          · exact valid
          · exact valid

theorem PromiseGrant.resume {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (duplicates excess repair : Bool) :
    PromiseGrant c (Http3Engine.resume c state id duplicates excess repair) := by
  unfold Http3Engine.resume
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · rename_i first rest pending
        have advanced := valid.putStream id { row with pending := rest }
        cases first with
        | frame frame => exact advanced.processFrame id _ frame duplicates excess repair
        | finish => exact advanced.processFinish id _
        | started _ | required _ => exact valid

#print axioms PromiseGrant.controlFrame
#print axioms PromiseGrant.processFrame
#print axioms PromiseGrant.receiveFrame
#print axioms PromiseGrant.receiveSectionComplete
#print axioms PromiseGrant.receiveFinish
#print axioms PromiseGrant.resume

end Http3Engine.Refinement
