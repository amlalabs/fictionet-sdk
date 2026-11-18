import Http3EngineSpec.QueueState
import Http3EngineSpec.UnknownInput

namespace Http3Engine

theorem EncodingState.decodeFrameSection {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (row : Stream) (frame : Frame) (sec : Section)
    (excess repair : Bool) (stream : VarInt id)
    (push : ∀ pid fieldSection, frame = .pushPromise pid fieldSection → VarInt pid) :
    EncodingState (decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid.connectionError .decompression (by unfold VarInt Error.code; decide)
  · exact valid.oversizedHeaders c id row stream
  · rename_i fields refs decoded
    split
    · exact valid.connectionError .decompression (by unfold VarInt Error.code; decide)
    · have acknowledged : EncodingState (if sec.required = 0 then state else
          { state with qpack := { state.qpack with feedback := state.qpack.feedback ++ [(.sectionAck id, sec.required)] } }) := by
        split
        · exact valid
        · refine { valid with feedback := ?_ }
          intro item member
          rcases List.mem_append.mp member with old | fresh
          · exact valid.feedback item old
          · simp only [List.mem_singleton] at fresh
            subst item
            exact stream
      dsimp only
      cases frame with
      | headers fieldSection => exact acknowledged.messageHeaders c id row fields repair stream
      | pushPromise pid fieldSection => exact acknowledged.promiseFields c id pid fields repair (push pid fieldSection rfl)
      | data _ | settings _ | cancelPush _ | goaway _ | maxPushId _ | unknown _ _ =>
        exact valid.connectionError .internal (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)

theorem EncodingState.processFrame {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (row : Stream) (frame : Frame) (duplicates excess repair : Bool)
    (stream : VarInt id) : EncodingState (processFrame c state id row frame duplicates excess repair) := by
  classical
  unfold Http3Engine.processFrame
  cases kind : row.kind
  case control => exact valid.controlFrame c id row frame duplicates stream
  case request | push =>
    cases frame with
    | unknown kind bytes =>
      dsimp only
      split
      · exact receiveUnknown_preserves (P := EncodingState) _ _ _ { valid with }
          (valid.connectionError .excessiveLoad (by unfold VarInt Error.code Http3Spec.H3Error.code; decide))
      · exact valid.connectionError .frameUnexpected (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
    | data bytes => exact valid.messageData c id row bytes stream
    | headers sec =>
      exact valid.decodeFrameSection c id row (.headers sec) sec excess repair stream
        (by intro pid fieldSection impossible; cases impossible)
    | pushPromise pid sec =>
      dsimp only
      split
      · exact valid.connectionError .frameUnexpected (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
      · split
        · exact valid.connectionError .id (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
        · rename_i permitted
          apply valid.decodeFrameSection c id row (.pushPromise pid sec) sec excess repair stream
          intro actual fieldSection equal
          cases equal
          by_contra invalid
          exact permitted (Or.inl invalid)
    | cancelPush _ | settings _ | goaway _ | maxPushId _ =>
      exact valid.connectionError .frameUnexpected (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  case «prefix» | pushPrefix | encoder | decoder | ignored =>
    exact valid.connectionError .frameUnexpected (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)

theorem placementError_bounded (c : Config) (state : Connection) (row : Stream) (frame : Frame) :
    ∀ error, placementError c state row frame = some error → VarInt error.code := by
  unfold placementError
  intro error found
  repeat' first
    | cases found
    | (unfold VarInt Error.code Http3Spec.H3Error.code; decide)
    | split at found

theorem EncodingState.receiveFrame {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (frame : Frame) (duplicates excess repair : Bool) :
    EncodingState (receiveFrame c state id frame duplicates excess repair) := by
  classical
  unfold Http3Engine.receiveFrame
  split
  · exact valid.connectionError .streamCreation (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  · rename_i row found
    have stream := valid.streams id row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · rename_i fault
          obtain ⟨error, located⟩ := fault
          simp only [located, Option.getD_some]
          exact valid.connectionError error (placementError_bounded c state row frame error located)
        · split
          · exact valid.connectionError .decompression (by unfold VarInt Error.code; decide)
          · split
            · exact valid.oversizedHeaders c id row stream
            · split
              · dsimp only
                split
                · exact valid.connectionError .decompression
                    (by unfold VarInt Error.code; decide)
                · exact valid.putStream id _ stream
              · exact valid.processFrame c id row frame duplicates excess repair stream

theorem EncodingState.receiveSectionRequired {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (push : Option Nat) (encoded : Nat) :
    EncodingState (receiveSectionRequired c state id push encoded) := by
  classical
  unfold Http3Engine.receiveSectionRequired
  dsimp only
  split
  · exact valid.connectionError .streamCreation (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  · rename_i row found
    have stream := valid.streams id row found
    split
    · exact valid
    · split
      · rename_i error located
        exact valid.connectionError error (placementError_bounded c state row _ error located)
      · split
        · exact valid.connectionError .decompression (by unfold VarInt Error.code; decide)
        · split
          · exact valid.connectionError .decompression
              (by unfold VarInt Error.code; decide)
          · exact valid.putStream id _ stream

theorem EncodingState.receiveSectionPrefix {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    EncodingState (receiveSectionPrefix c state id push pfx) := by
  unfold Http3Engine.receiveSectionPrefix
  split
  · exact valid
  · rename_i row found
    have stream := valid.streams id row found
    split
    · split
      · exact valid
      · split
        · exact valid.connectionError .decompression (by unfold VarInt Error.code; decide)
        · split
          · exact valid.connectionError .decompression (by unfold VarInt Error.code; decide)
          · exact valid.putStream id _ stream
    · exact valid

theorem EncodingState.receiveSectionComplete {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (sec : Section) (duplicates excess repair : Bool) :
    EncodingState (receiveSectionComplete c state id sec duplicates excess repair) := by
  unfold Http3Engine.receiveSectionComplete
  split
  · exact valid
  · rename_i row found
    have stream := valid.streams id row found
    split
    · split
      · exact valid
      · dsimp only
        split
        · exact (valid.putStream id _ stream).oversizedHeaders c id _ stream
        · exact (valid.putStream id _ stream).processFrame c id _ _ duplicates excess repair stream
    · exact valid

theorem EncodingState.receiveSectionTooLarge {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) : EncodingState (receiveSectionTooLarge c state id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact valid
  · rename_i row found
    exact valid.oversizedHeaders c id row (valid.streams id row found)

theorem EncodingState.processFinish {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (row : Stream) (stream : VarInt id) :
    EncodingState (processFinish c state id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind
  case control | encoder | decoder =>
    exact valid.connectionError .closedCritical (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  case «prefix» | pushPrefix | ignored => exact valid.putStream id _ stream
  case request | push =>
    dsimp only
    split
    · exact valid
    · split
      · apply EncodingState.cancelStream (valid.putStream id _ stream)
        split <;> unfold VarInt Error.code Http3Spec.H3Error.code <;> decide
      · split
        · exact (valid.putStream id _ stream).cancelStream c id .message false
            (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
        · apply EncodingState.emitUpper
          first
          | exact valid.putStream id _ stream
          | (split
             · exact valid.putStream id _ stream
             · rename_i stored found
               apply EncodingState.putPush (valid.putStream id _ stream)
               · exact (valid.pushes _ stored found).1
               · exact (valid.pushes _ stored found).2)

theorem EncodingState.receiveFinish {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) : EncodingState (receiveFinish c state id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact valid
  · rename_i row found
    have stream := valid.streams id row found
    split
    · exact valid
    · split
      · exact (valid.putStream id _ stream).connectionError .frame
          (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
      · split
        · exact valid.processFinish c id row stream
        · split
          · exact valid
          · exact valid.putStream id _ stream

theorem EncodingState.resume {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (duplicates excess repair : Bool) :
    EncodingState (resume c state id duplicates excess repair) := by
  unfold Http3Engine.resume
  split
  · exact valid
  · rename_i row found
    have stream := valid.streams id row found
    split
    · exact valid
    · split
      · exact valid
      · dsimp only
        split
        · exact (valid.putStream id _ stream).processFrame c id _ _ duplicates excess repair stream
        · exact (valid.putStream id _ stream).processFinish c id _ stream
        · exact valid
        · exact valid

theorem EncodingState.peerOpen {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (stream : ProviderStreamId id) : EncodingState (peerOpen c state id) := by
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = parity
  split
  · exact valid.connectionError .streamCreation (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  · split
    · exact valid.connectionError .streamCreation (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
    · split
      · split
        · exact (valid.putStream id _ stream).cancelStream c id .requestRejected true
            (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
        · exact valid.putStream id _ stream
      · exact valid.putStream id _ stream

theorem EncodingState.peerPrefix {state : Connection} (valid : EncodingState state)
    (c : Config) (id kind : Nat) (stop : Bool) : EncodingState (peerPrefix c state id kind stop) := by
  unfold Http3Engine.peerPrefix
  split
  · exact valid.connectionError .streamCreation (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  · rename_i row found
    have stream := valid.streams id row found
    split
    · exact valid.connectionError .streamCreation (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
    · split
      · split
        · exact valid.connectionError .streamCreation (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
        · exact { (valid.putStream id { row with kind := .control } stream) with }
      · split
        · exact valid.connectionError .streamCreation (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
        · exact valid.putStream id _ stream
      · split
        · exact valid.connectionError .streamCreation (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
        · exact { (valid.putStream id { row with kind := .encoder } stream) with }
      · split
        · exact valid.connectionError .streamCreation (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
        · exact { (valid.putStream id { row with kind := .decoder } stream) with }
      · apply EncodingState.emit (valid.putStream id _ stream)
        intro maximum _ out member
        split at member
        · simp only [List.mem_singleton] at member
          subst out
          exact encodable_stop maximum id .streamCreation stream
            (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
        · simp at member

theorem EncodingState.peerPushId {state : Connection} (valid : EncodingState state)
    (c : Config) (id push : Nat) : EncodingState (peerPushId c state id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid.connectionError .streamCreation (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  · rename_i row found
    have stream := valid.streams id row found
    split
    · exact valid.connectionError .streamCreation (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
    · split
      · exact valid.connectionError .id (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
      · rename_i permitted
        have pid : VarInt push := by by_contra invalid; exact permitted (Or.inl invalid)
        dsimp only
        generalize previousEq : (state.pushes push).getD { firstSeen := state.now } = previous
        split
        · exact valid.connectionError .id (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
        · have named := valid.putPush push { previous with stream := some id } pid
            (by intro other equal; cases equal; exact stream)
          have opened := (show EncodingState
              { Http3Engine.putPush state push { previous with stream := some id } with } from named).putStream
              id { row with kind := .push push, requestFields := if previous.repaired then repairFields (normalize ((previous.fields.getD []).map fun f => f)) else normalize ((previous.fields.getD []).map fun f => f) } stream
          have counted : EncodingState
              { Http3Engine.putStream (Http3Engine.putPush state push { previous with stream := some id }) id
                { row with kind := .push push, requestFields := if previous.repaired then repairFields (normalize ((previous.fields.getD []).map fun f => f)) else normalize ((previous.fields.getD []).map fun f => f) }
                with pushCount := state.pushCount + if previous.fields = none then 1 else 0 } := { opened with }
          split
          · exact counted.cancelStream c id .requestCancelled false
              (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
          · exact counted

theorem httpError_bounded (error : Http3Spec.H3Error) : VarInt (Error.ofHttpError error).code := by
  cases error <;> unfold VarInt Error.ofHttpError Error.code Http3Spec.H3Error.code <;> decide

theorem peerCode_bounded (c : Config) (row : Stream) (error : Error) : VarInt (peerCode c row error).code := by
  unfold peerCode
  split
  · unfold VarInt Error.code; decide
  · exact httpError_bounded _

theorem EncodingState.receiveReset {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (error : Error) : EncodingState (receiveReset c state id error) := by
  unfold Http3Engine.receiveReset
  split
  · exact valid
  · rename_i row found
    have stream := valid.streams id row found
    cases kind : row.kind
    case control | encoder | decoder =>
      exact valid.connectionError .closedCritical (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
    case «prefix» | pushPrefix | ignored => exact valid.putStream id _ stream
    case request | push =>
      dsimp only
      split
      · exact valid
      · generalize codeEq : peerCode c row error = code
        split
        · exact ((valid.putStream id _ stream).abandon c id).cancelStream c id .connect false
            (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
        · split
          · exact ((valid.putStream id _ stream).abandon c id).emitUpper _
          · split
            · exact (valid.putStream id _ stream).abandon c id
            · have bounded := peerCode_bounded c row error
              rw [codeEq] at bounded
              -- Retain the semantic normalization while selecting fallback delivery.
              split
              · apply EncodingState.emitUpper
                apply EncodingState.cancelStream ((valid.putStream id _ stream).abandon c id)
                exact bounded
              · apply EncodingState.cancelStream ((valid.putStream id _ stream).abandon c id)
                exact bounded

theorem EncodingState.receiveStop {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (error : Error) : EncodingState (receiveStop c state id error) := by
  classical
  unfold Http3Engine.receiveStop
  split
  · exact valid
  · rename_i row found
    have stream := valid.streams id row found
    cases kind : row.kind
    case control | encoder | decoder =>
      exact valid.connectionError .closedCritical (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
    case «prefix» | pushPrefix | ignored => exact valid
    case request | push =>
      dsimp only
      let code := peerCode c row error
      let changed := Http3Engine.putStream state id
        { row with sendingOpen := false, peerAskedRejected := row.peerAskedRejected || code == .requestRejected }
      have named : EncodingState changed := valid.putStream id _ stream
      have sent : EncodingState (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) := by
        apply named.emit
        intro maximum _ out member
        split at member
        · simp only [List.mem_singleton] at member
          subst out
          exact encodable_reset maximum id code stream (peerCode_bounded c row error)
        · simp at member
      split
      · apply EncodingState.cancelStream
        · simpa only [changed, code, kind] using sent
        · unfold VarInt Error.code Http3Spec.H3Error.code; decide
      · split
        · apply EncodingState.cancelStream
          · simpa only [changed, code, kind] using sent
          · unfold VarInt Error.code Http3Spec.H3Error.code; decide
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply EncodingState.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms EncodingState.processFrame
#print axioms EncodingState.receiveFrame
#print axioms EncodingState.receiveSectionComplete
#print axioms EncodingState.receiveFinish
#print axioms EncodingState.receiveStop
#print axioms EncodingState.receiveReset

end Http3Engine
