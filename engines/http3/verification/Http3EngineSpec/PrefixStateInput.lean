import Http3EngineSpec.PrefixStateControl
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

variable {c : Config}

theorem PrefixState.decodeFrameSection {state : Connection} (valid : PrefixState c state)
    (id : Nat) (row : Stream) (frame : Frame) (sec : Section)
    (excess repair : Bool) (routing : PrefixRow c state id row) :
    PrefixState c (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid
  · exact valid.oversizedHeaders id row
  · rename_i fields refs decoded
    split
    · exact valid
    · have acknowledged : PrefixState c (if sec.required = 0 then state else
          { state with qpack := { state.qpack with feedback := state.qpack.feedback ++ [(.sectionAck id, sec.required)] } }) := by
        split <;> exact valid
      dsimp only
      cases frame with
      | headers fieldSection =>
        apply acknowledged.messageHeaders id row fields repair
        by_cases zero : sec.required = 0 <;> simpa [zero, PrefixRow] using routing
      | pushPromise pid fieldSection => exact acknowledged.promiseFields id pid fields repair
      | data _ | settings _ | cancelPush _ | goaway _ | maxPushId _ | unknown _ _ => exact valid

theorem PrefixState.processFrame {state : Connection} (valid : PrefixState c state)
    (id : Nat) (row : Stream) (frame : Frame) (duplicates excess repair : Bool)
    (routing : PrefixRow c state id row) :
    PrefixState c (Http3Engine.processFrame c state id row frame duplicates excess repair) := by
  classical
  unfold Http3Engine.processFrame
  cases kind : row.kind
  case control => exact valid.controlFrame id row frame duplicates routing
  case request | push =>
    cases frame with
    | unknown kind bytes =>
      dsimp only
      split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid (valid.connectionError _)
    | data bytes => exact valid.messageData id row bytes routing
    | headers sec => exact valid.decodeFrameSection id row (.headers sec) sec excess repair routing
    | pushPromise pid sec =>
      dsimp only
      split
      · exact valid
      · split
        · exact valid
        · exact valid.decodeFrameSection id row (.pushPromise pid sec) sec excess repair routing
    | cancelPush _ | settings _ | goaway _ | maxPushId _ => exact valid
  case «prefix» | pushPrefix | encoder | decoder | ignored => exact valid

theorem PrefixState.receiveFrame {state : Connection} (valid : PrefixState c state)
    (id : Nat) (frame : Frame) (duplicates excess repair : Bool) :
    PrefixState c (Http3Engine.receiveFrame c state id frame duplicates excess repair) := by
  classical
  unfold Http3Engine.receiveFrame
  split
  · exact valid
  · rename_i row found
    have routing := valid id row found
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · rename_i checkedPrefix
            split
            · exact valid.oversizedHeaders id row
            · split
              · dsimp only
                split
                · exact valid.connectionError _
                apply valid.putStream
                all_goals
                  intro live pending member
                  rcases List.mem_append.mp member with old | fresh
                  · exact routing live pending old
                  · simp only [List.mem_singleton] at fresh
                    subst pending
                    intro sec same
                    refine ⟨state.qpack.decoding.insertCount, ?_⟩
                    by_contra invalid
                    exact checkedPrefix ⟨sec, same, invalid⟩
              · exact valid.processFrame id row frame duplicates excess repair routing

theorem PrefixState.receiveSectionRequired {state : Connection} (valid : PrefixState c state)
    (id : Nat) (push : Option Nat) (encoded : Nat) :
    PrefixState c (Http3Engine.receiveSectionRequired c state id push encoded) := by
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
        · rename_i required decoded
          split
          · exact valid.connectionError _
          apply valid.putStream
          all_goals
            intro _ pending member
            simp only [List.mem_singleton] at member
            subst pending
            exact decoded

theorem PrefixState.receiveSectionPrefix {state : Connection} (valid : PrefixState c state)
    (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    PrefixState c (Http3Engine.receiveSectionPrefix c state id push pfx) := by
  unfold Http3Engine.receiveSectionPrefix
  split
  · exact valid
  · rename_i row found
    split
    · rename_i count held
      split
      · exact valid
      · rename_i ready
        split
        · exact valid
        · rename_i frozen
          split
          · exact valid
          · rename_i base decoded
            apply valid.putStream
            intro _ pending member
            simp only [List.mem_singleton] at member
            subst pending
            have supplied := Classical.not_not.mp ready
            obtain ⟨other, saved, located, _, pending, _, encoded, _, _⟩ := supplied
            rw [found] at located
            cases located
            rw [held] at pending
            cases pending
            exact ⟨by simpa only [StartedSection.section, ← encoded] using not_ne_iff.mp frozen, decoded⟩
    · exact valid

theorem PrefixState.receiveSectionComplete {state : Connection} (valid : PrefixState c state)
    (id : Nat) (sec : Section) (duplicates excess repair : Bool) :
    PrefixState c (Http3Engine.receiveSectionComplete c state id sec duplicates excess repair) := by
  unfold Http3Engine.receiveSectionComplete
  split
  · exact valid
  · rename_i row found
    have routing := valid id row found
    split
    · split
      · exact valid
      · dsimp only
        have empty : PrefixRow c state id { row with pending := [] } := PrefixRow.empty _ _ _ rfl
        have cleared := valid.putStream id { row with pending := [] } empty
        split
        · exact cleared.oversizedHeaders id _
        · exact cleared.processFrame id _ _ duplicates excess repair empty
    · exact valid

theorem PrefixState.receiveSectionTooLarge {state : Connection} (valid : PrefixState c state)
    (id : Nat) : PrefixState c (Http3Engine.receiveSectionTooLarge c state id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact valid
  · rename_i row found
    exact valid.oversizedHeaders id row

theorem PrefixState.processFinish {state : Connection} (valid : PrefixState c state)
    (id : Nat) (row : Stream) :
    PrefixState c (Http3Engine.processFinish c state id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind
  case control | encoder | decoder => exact valid
  case «prefix» | pushPrefix | ignored =>
    apply valid.putStream
    exact PrefixRow.closed _ _ _ rfl
  case request | push =>
    dsimp only
    split
    · exact valid
    · split
      · apply PrefixState.cancelStream
        apply valid.putStream
        exact PrefixRow.closed _ _ _ rfl
      · split
        · apply PrefixState.cancelStream
          apply valid.putStream
          exact PrefixRow.closed _ _ _ rfl
        · apply PrefixState.emit
          first
          | (apply valid.putStream; exact PrefixRow.closed _ _ _ rfl)
          | (split <;> apply valid.putStream <;> exact PrefixRow.closed _ _ _ rfl)

theorem PrefixState.receiveFinish {state : Connection} (valid : PrefixState c state)
    (id : Nat) : PrefixState c (Http3Engine.receiveFinish c state id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact valid
  · rename_i row found
    have routing := valid id row found
    split
    · exact valid
    · split
      · apply valid.putStream
        exact PrefixRow.closed _ _ _ rfl
      · split
        · exact valid.processFinish id row
        · split
          · exact valid
          · apply valid.putStream
            intro live pending member
            rcases List.mem_append.mp member with old | fresh
            · exact routing live pending old
            · simp only [List.mem_singleton] at fresh
              subst pending
              trivial

theorem PrefixState.resume {state : Connection} (valid : PrefixState c state)
    (id : Nat) (duplicates excess repair : Bool) :
    PrefixState c (Http3Engine.resume c state id duplicates excess repair) := by
  unfold Http3Engine.resume
  split
  · exact valid
  · rename_i row found
    have routing := valid id row found
    split
    · exact valid
    · split
      · exact valid
      · rename_i first rest held
        have restValid : PrefixRow c state id { row with pending := rest } := by
          intro live pending member
          exact routing live pending (by rw [held]; exact List.mem_cons_of_mem _ member)
        have advanced := valid.putStream id { row with pending := rest } restValid
        cases first with
        | frame frame => exact advanced.processFrame id _ frame duplicates excess repair restValid
        | finish => exact advanced.processFinish id _
        | started _ | required _ => exact valid

theorem PrefixState.receiveReset {state : Connection} (valid : PrefixState c state)
    (id : Nat) (error : Error) : PrefixState c (Http3Engine.receiveReset c state id error) := by
  unfold Http3Engine.receiveReset
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid
    case «prefix» | pushPrefix | ignored =>
      apply valid.putStream
      exact PrefixRow.closed _ _ _ rfl
    case request | push =>
      dsimp only
      split
      · exact valid
      · generalize peerCode c row error = code
        split
        · apply PrefixState.cancelStream
          apply PrefixState.abandon
          apply valid.putStream
          exact PrefixRow.closed _ _ _ rfl
        · split
          · apply PrefixState.emit
            apply PrefixState.abandon
            apply valid.putStream
            exact PrefixRow.closed _ _ _ rfl
          · split
            · apply PrefixState.abandon
              apply valid.putStream
              exact PrefixRow.closed _ _ _ rfl
            · split
              · apply PrefixState.emit
                apply PrefixState.cancelStream
                apply PrefixState.abandon
                apply valid.putStream
                exact PrefixRow.closed _ _ _ rfl
              · apply PrefixState.cancelStream
                apply PrefixState.abandon
                apply valid.putStream
                exact PrefixRow.closed _ _ _ rfl

theorem PrefixState.receiveStop {state : Connection} (valid : PrefixState c state)
    (id : Nat) (error : Error) : PrefixState c (Http3Engine.receiveStop c state id error) := by
  classical
  unfold Http3Engine.receiveStop
  split
  · exact valid
  · rename_i row found
    have routing := valid id row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid
    case «prefix» | pushPrefix | ignored => exact valid
    case request | push =>
      dsimp only
      let code := peerCode c row error
      let changed := Http3Engine.putStream state id
        { row with sendingOpen := false, peerAskedRejected := row.peerAskedRejected || code == .requestRejected }
      have sent : PrefixState c (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) := by
        apply valid.putStream
        exact routing
      split
      · apply PrefixState.cancelStream
        simpa only [changed, code, kind] using sent
      · split
        · apply PrefixState.cancelStream
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply PrefixState.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms PrefixState.receiveFrame
#print axioms PrefixState.receiveFinish
#print axioms PrefixState.receiveReset
#print axioms PrefixState.receiveStop

end Http3Engine.Refinement
