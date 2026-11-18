import Http3EngineSpec.DecodingTable
import Http3EngineSpec.Draining

namespace Http3Engine.Memory

/-- The decoder's advertised storage and the unknown-input abuse counter.
This is one component of the connection memory bound. -/
def DecoderWithin (c : Config) (s : Connection) : Prop :=
  s.unknownBytes ≤ c.maximumUnknownBytes ∧
  s.qpack.decoding.Within (settingsValues c.localSettings).table

theorem receiveUnknown_within {c : Config} {s : Connection} (count : Nat)
    (within : DecoderWithin c s) : DecoderWithin c (receiveUnknown c s count) := by
  unfold receiveUnknown
  split
  · exact ⟨by assumption, within.2⟩
  · exact within

private theorem fold_within {α : Type} {c : Config} (items : List α)
    (f : Connection → α → Connection)
    (preserves : ∀ s item, DecoderWithin c s → DecoderWithin c (f s item))
    {s : Connection} (within : DecoderWithin c s) : DecoderWithin c (items.foldl f s) := by
  induction items generalizing s with
  | nil => exact within
  | cons head tail ih => exact ih (preserves s head within)

private theorem emit_within {c : Config} {s : Connection} (lo : List Lower) (up : List Upper)
    (within : DecoderWithin c s) : DecoderWithin c (emit s lo up) := within

private theorem putStream_within {c : Config} {s : Connection} (id : Nat) (r : Stream)
    (within : DecoderWithin c s) : DecoderWithin c (putStream s id r) := within

private theorem putPush_within {c : Config} {s : Connection} (id : Nat) (p : Push)
    (within : DecoderWithin c s) : DecoderWithin c (putPush s id p) := within

private theorem error_within {c : Config} {s : Connection} (e : Error)
    (within : DecoderWithin c s) : DecoderWithin c (connectionError s e) := within

private theorem emitControl_within {c : Config} {s : Connection} (f : Frame)
    (within : DecoderWithin c s) : DecoderWithin c (emitControl s f) := by
  unfold emitControl
  split <;> exact within

private theorem abandon_within {c : Config} {s : Connection} (id : Nat)
    (within : DecoderWithin c s) : DecoderWithin c (abandon c s id) := by
  unfold abandon
  split
  · exact within
  · split <;> exact within

private theorem cancel_within {c : Config} {s : Connection} (id : Nat) (e : Error) (retry : Bool)
    (within : DecoderWithin c s) : DecoderWithin c (cancelStream c s id e retry) := by
  unfold cancelStream
  split
  · exact within
  · apply emit_within
    split
    · split
      · exact abandon_within _ within
      · exact putPush_within _ _ (abandon_within _ within)
    all_goals exact abandon_within _ within

private theorem oversized_within {c : Config} {s : Connection} (id : Nat) (r : Stream)
    (within : DecoderWithin c s) : DecoderWithin c (oversizedHeaders c s id r) := by
  unfold oversizedHeaders
  split
  · exact emit_within _ _ (abandon_within _ within)
  · exact cancel_within _ _ _ within

private theorem data_within {c : Config} {s : Connection} (id : Nat) (r : Stream) (bytes : Bytes)
    (within : DecoderWithin c s) : DecoderWithin c (messageData c s id r bytes) := by
  unfold messageData
  split
  · exact emit_within _ _ within
  · split
    · exact error_within _ within
    · dsimp only
      split
      · exact cancel_within _ _ _ within
      · exact within

private theorem headers_within {c : Config} {s : Connection} (id : Nat) (r : Stream)
    (fs : List FieldLine) (repair : Bool) (within : DecoderWithin c s) :
    DecoderWithin c (messageHeaders c s id r fs repair) := by
  classical
  unfold messageHeaders
  generalize (if repair = true then repairFields (normalize fs) else normalize fs) = normalized
  try dsimp only
  split
  · exact oversized_within _ _ within
  · split
    · exact within
    · split
      · split
        · split
          · exact cancel_within _ _ _ within
          · split
            · exact cancel_within _ _ _ within
            · split <;> exact within
        · split
          · exact within
          · exact cancel_within _ _ _ within
      · split
        · exact within
        · exact cancel_within _ _ _ within
      · exact within

private theorem promise_within {c : Config} {s : Connection} (parent push : Nat)
    (fs : List FieldLine) (repair : Bool) (within : DecoderWithin c s) :
    DecoderWithin c (promiseFields c s parent push fs repair) := by
  classical
  unfold promiseFields
  generalize (if repair = true then repairFields (normalize fs) else normalize fs) = normalized
  try dsimp only
  split
  · exact within
  · split
    · exact within
    · split
      · exact cancel_within _ _ _ within
      · split
        · exact cancel_within _ _ _ within
        · have updates : ∀ next : Connection, DecoderWithin c next →
              DecoderWithin c (match ((s.pushes push).getD { firstSeen := s.now }).stream with
                | none => next
                | some sid => match next.streams sid with
                  | none => next
                  | some r => putStream next sid { r with requestFields := normalized }) := by
            intro next h
            split
            · exact h
            · split <;> exact h
          split
          · exact updates _ within
          · split
            · exact emitControl_within _ within
            · apply cancel_within
              try dsimp only
              split <;> exact within

private theorem decode_within {c : Config} {s : Connection} (id : Nat) (r : Stream)
    (f : Frame) (sec : Section) (excess repair : Bool) (within : DecoderWithin c s) :
    DecoderWithin c (decodeFrameSection c s id r f sec excess repair) := by
  classical
  unfold decodeFrameSection
  split
  · exact within
  · exact oversized_within _ _ within
  · split
    · exact within
    · dsimp only
      split
      · apply headers_within
        split <;> exact within
      · apply promise_within
        split <;> exact within
      · exact within

private theorem goaway_within {c : Config} {s : Connection} (bound id : Nat)
    (within : DecoderWithin c s) : DecoderWithin c (goawayStream c s bound id) := by
  unfold goawayStream
  split
  · exact within
  · split
    · split
      · exact cancel_within _ _ _ within
      · exact within
    · split
      · exact cancel_within _ _ _ within
      · exact within
    · exact within

private theorem reject_within {c : Config} {s : Connection} (id : Nat)
    (within : DecoderWithin c s) : DecoderWithin c (rejectPush c s id) := by
  unfold rejectPush
  split
  · exact within
  · split
    · exact within
    · dsimp only
      split
      · split
        · exact emitControl_within _ within
        · exact within
      · apply cancel_within
        split
        · exact emitControl_within _ within
        · exact within

private theorem control_within {c : Config} {s : Connection} (id : Nat) (r : Stream)
    (f : Frame) (duplicates : Bool) (within : DecoderWithin c s) :
    DecoderWithin c (controlFrame c s id r f duplicates) := by
  classical
  cases f with
  | data bytes => simp only [controlFrame]; split <;> exact within
  | headers sec => simp only [controlFrame]; split <;> exact within
  | pushPromise push sec => simp only [controlFrame]; split <;> exact within
  | settings ss =>
    simp only [controlFrame, Bool.false_eq_true, and_false, ite_false]
    split
    · exact within
    · split
      · exact within
      · split
        · exact within
        · split <;> exact within
  | goaway bound =>
    simp only [controlFrame]
    split
    · exact within
    · split
      · exact within
      · have first := fold_within s.streamIds (fun next sid => goawayStream c next bound sid)
          (fun _ _ h => goaway_within bound _ h)
          (show DecoderWithin c { s with peerGoaway := some bound } from within)
        have both := fold_within s.pushIds
          (fun next push => if bound ≤ push then rejectPush c next push else next)
          (by
            intro st item h
            split
            · exact reject_within _ h
            · exact h) first
        split
        · exact emit_within _ _ both
        · exact emit_within _ _ first
  | maxPushId push =>
    simp only [controlFrame]
    split
    · exact within
    · split
      · exact within
      · split <;> exact within
  | cancelPush push =>
    simp only [controlFrame]
    generalize (if c.role = .server then s.peerMaximumPush else s.sentMaximumPush) = maximum
    split
    · exact within
    · split
      · exact within
      · split
        · exact within
        · split
          · exact within
          · split
            · exact within
            · exact cancel_within _ _ _ within
  | unknown kind bytes =>
    simp only [controlFrame]
    split
    · exact within
    · split
      · exact receiveUnknown_within _ within
      · exact within

private theorem frame_within {c : Config} {s : Connection} (id : Nat) (r : Stream)
    (f : Frame) (duplicates excess repair : Bool) (within : DecoderWithin c s) :
    DecoderWithin c (processFrame c s id r f duplicates excess repair) := by
  classical
  unfold processFrame
  split
  · exact control_within _ _ _ _ within
  · split
    · split
      · exact receiveUnknown_within _ within
      · exact within
    · exact data_within _ _ _ within
    · exact decode_within _ _ _ _ _ _ within
    · split
      · exact within
      · split
        · exact within
        · exact decode_within _ _ _ _ _ _ within
    · exact within
  · split
    · split
      · exact receiveUnknown_within _ within
      · exact within
    · exact data_within _ _ _ within
    · exact decode_within _ _ _ _ _ _ within
    · split
      · exact within
      · split
        · exact within
        · exact decode_within _ _ _ _ _ _ within
    · exact within
  · exact within

private theorem receiveFrame_within {c : Config} {s : Connection} (id : Nat)
    (f : Frame) (duplicates excess repair : Bool) (within : DecoderWithin c s) :
    DecoderWithin c (receiveFrame c s id f duplicates excess repair) := by
  classical
  unfold receiveFrame
  split
  · exact within
  · split
    · exact within
    · split
      · exact within
      · split
        · exact within
        · split
          · exact within
          · split
            · exact oversized_within _ _ within
            · split
              · dsimp only
                split <;> exact within
              · exact frame_within _ _ _ _ _ _ within

private theorem finish_within {c : Config} {s : Connection} (id : Nat) (r : Stream)
    (within : DecoderWithin c s) : DecoderWithin c (processFinish c s id r) := by
  classical
  cases kind : r.kind <;> simp only [processFinish, kind]
  all_goals first
    | exact within
    | (split
       · exact within
       · split
         · exact cancel_within _ _ _ within
         · split
           · exact cancel_within _ _ _ within
           · first
             | exact within
             | (apply emit_within; split <;> exact within))

private theorem receiveFinish_within {c : Config} {s : Connection} (id : Nat)
    (within : DecoderWithin c s) : DecoderWithin c (receiveFinish c s id) := by
  cases found : s.streams id with
  | none => simpa only [receiveFinish, found] using within
  | some row =>
    simp only [receiveFinish, found]
    generalize row.pending.any (fun p => match p with | .started _ | .required _ => true | _ => false) = started
    split
    · exact within
    · split
      · exact within
      · split
        · exact finish_within _ _ within
        · split <;> exact within

private theorem resume_within {c : Config} {s : Connection} (id : Nat)
    (duplicates excess repair : Bool) (within : DecoderWithin c s) :
    DecoderWithin c (resume c s id duplicates excess repair) := by
  classical
  unfold resume
  split
  · exact within
  · split
    · exact within
    · split
      · exact within
      · try dsimp only
        split
        · exact frame_within _ _ _ _ _ _ within
        · exact finish_within _ _ within
        · exact within
        · exact within

private theorem required_within {c : Config} {s : Connection} (id : Nat) (push : Option Nat)
    (encoded : Nat) (within : DecoderWithin c s) :
    DecoderWithin c (receiveSectionRequired c s id push encoded) := by
  classical
  cases push <;> simp only [receiveSectionRequired]
  all_goals
    split
    · exact within
    · split
      · exact within
      · split
        · exact within
        · split
          · exact within
          · split <;> exact within

private theorem prefix_within {c : Config} {s : Connection} (id : Nat) (push : Option Nat)
    (pfx : Qpack.Interface.Prefix) (within : DecoderWithin c s) :
    DecoderWithin c (receiveSectionPrefix c s id push pfx) := by
  classical
  unfold receiveSectionPrefix
  split
  · exact within
  · split
    · split
      · exact within
      · split
        · exact within
        · split <;> exact within
    · exact within

private theorem complete_within {c : Config} {s : Connection} (id : Nat) (sec : Section)
    (duplicates excess repair : Bool) (within : DecoderWithin c s) :
    DecoderWithin c (receiveSectionComplete c s id sec duplicates excess repair) := by
  classical
  unfold receiveSectionComplete
  split
  · exact within
  · split
    · split
      · exact within
      · dsimp only
        split
        · exact oversized_within _ _ within
        · exact frame_within _ _ _ _ _ _ within
    · exact within

private theorem tooLarge_within {c : Config} {s : Connection} (id : Nat)
    (within : DecoderWithin c s) : DecoderWithin c (receiveSectionTooLarge c s id) := by
  unfold receiveSectionTooLarge
  split
  · exact within
  · exact oversized_within _ _ within

private theorem peerOpen_within {c : Config} {s : Connection} (id : Nat)
    (within : DecoderWithin c s) : DecoderWithin c (peerOpen c s id) := by
  classical
  unfold peerOpen
  generalize (if c.role = .client then 0 else 1) = parity
  split
  · exact within
  · split
    · exact within
    · split
      · split
        · exact cancel_within _ _ _ within
        · exact within
      · exact within

private theorem peerPrefix_within {c : Config} {s : Connection} (id kind : Nat) (stop : Bool)
    (within : DecoderWithin c s) : DecoderWithin c (peerPrefix c s id kind stop) := by
  unfold peerPrefix
  split
  · exact within
  · split
    · exact within
    · split
      · split <;> exact within
      · split <;> exact within
      · split <;> exact within
      · split <;> exact within
      · exact within

private theorem peerPushId_within {c : Config} {s : Connection} (id push : Nat)
    (within : DecoderWithin c s) : DecoderWithin c (peerPushId c s id push) := by
  classical
  unfold peerPushId
  split
  · exact within
  · split
    · exact within
    · split
      · exact within
      · dsimp only
        split
        · exact within
        · split
          · exact cancel_within _ _ _ within
          · exact within

private theorem encoder_within {c : Config} {s : Connection} (id : Nat) (i : EncoderInstr)
    (within : DecoderWithin c s) : DecoderWithin c (receiveEncoder c s id i) := by
  refine ⟨?_, receiveEncoder_within c s id i within.2⟩
  unfold receiveEncoder
  split
  · exact within.1
  · split <;> exact within.1

private theorem applyDecoder_keeps_table {q next : QpackState} {i : DecoderInstr}
    (applied : applyDecoder q i = some next) : next.decoding = q.decoding := by
  cases i with
  | sectionAck sid =>
    simp only [applyDecoder, bind, Option.bind] at applied
    split at applied
    · cases applied
    · cases applied; rfl
  | streamCancel sid => cases applied; rfl
  | insertCountIncrement amount =>
    simp only [applyDecoder] at applied
    split at applied
    · cases applied; rfl
    · cases applied

private theorem decoder_within {c : Config} {s : Connection} (id : Nat) (i : DecoderInstr)
    (within : DecoderWithin c s) : DecoderWithin c (receiveDecoder s id i) := by
  unfold receiveDecoder
  split
  · exact within
  · split
    · exact within
    · rename_i next applied
      exact ⟨within.1, (applyDecoder_keeps_table applied).symm ▸ within.2⟩

private theorem reset_within {c : Config} {s : Connection} (id : Nat) (error : Error)
    (within : DecoderWithin c s) : DecoderWithin c (receiveReset c s id error) := by
  cases found : s.streams id with
  | none => simpa only [receiveReset, found] using within
  | some row =>
    cases kind : row.kind <;> simp only [receiveReset, found, kind]
    all_goals first
      | exact within
      | (split
         · exact within
         · split
           · exact cancel_within _ _ _ (abandon_within _ within)
           · split
             · exact emit_within _ _ (abandon_within _ within)
             · split
               · exact abandon_within _ within
               · split
                 · exact emit_within _ _ (cancel_within _ _ _ (abandon_within _ within))
                 · exact cancel_within _ _ _ (abandon_within _ within))

private theorem stop_within {c : Config} {s : Connection} (id : Nat) (error : Error)
    (within : DecoderWithin c s) : DecoderWithin c (receiveStop c s id error) := by
  unfold receiveStop
  split
  · exact within
  · split
    all_goals first
      | exact within
      | (dsimp only
         split
         · exact cancel_within _ _ _ within
         · split
           · exact cancel_within _ _ _ within
           · split
             · split
               · exact reject_within _ within
               · exact within
             · exact within)

private theorem feedback_within {c : Config} {s : Connection}
    (within : DecoderWithin c s) : DecoderWithin c (flushFeedback s) := by
  unfold flushFeedback
  split
  · exact within
  · split
    · dsimp only
      split <;> exact within
    · exact within

private theorem afterSection_within {c : Config} {s : Connection} (id : Nat) (sec : Section)
    (within : DecoderWithin c s) : DecoderWithin c (afterSendSection c s id sec) := by
  unfold afterSendSection
  split
  · exact within
  · split <;> exact within

private theorem headersSend_within {c : Config} {s next : Connection} {id : Nat}
    {fs : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (within : DecoderWithin c s) (sent : sendHeaders c s id fs sec overrideLimit = some next) :
    DecoderWithin c next := by
  classical
  cases found : s.streams id with
  | none => simp [sendHeaders, found] at sent
  | some row =>
    by_cases refused : s.localControl = none ∨ row.sendingOpen = false ∨ row.tunnel = true ∨
        ¬ EncodesFields c s id fs sec ∨ ¬ WithinPeerFieldLimit s fs overrideLimit
    · simp [sendHeaders, found, refused] at sent
    · cases phase : row.sending.phase with
      | initial =>
        cases status : (values fs ":status").head?.bind decimal with
        | none => simp [sendHeaders, found, refused, phase, status] at sent
        | some status' =>
          simp only [sendHeaders, found, status] at sent
          simp only [bind, Option.bind, ite_eq_right refused, phase] at sent
          split at sent
          · cases sent
          · split at sent
            · cases sent
            · split at sent
              · cases sent
              · cases sent
                exact emit_within _ _ (afterSection_within _ _ within)
      | body =>
        simp only [sendHeaders, found, bind, Option.bind, ite_eq_right refused, phase] at sent
        split at sent
        · cases sent
        · split at sent
          · cases sent
          · cases sent
            exact emit_within _ _ (afterSection_within _ _ within)
      | trailers => simp [sendHeaders, found, refused, phase] at sent
      | finished => simp [sendHeaders, found, refused, phase] at sent
      | abandoned => simp [sendHeaders, found, refused, phase] at sent

private theorem dataSend_within {c : Config} {s next : Connection} {id : Nat} {bytes : Bytes}
    (within : DecoderWithin c s) (sent : sendData c s id bytes = some next) : DecoderWithin c next := by
  classical
  unfold sendData at sent
  simp only [bind, Option.bind] at sent
  split at sent
  · cases sent
  · split at sent
    · cases sent
    · dsimp only at sent
      split at sent
      · cases sent
      · split at sent
        · cases sent
        · cases sent; exact within

private theorem finishSend_within {c : Config} {s next : Connection} {id : Nat} {expected : Bool}
    (within : DecoderWithin c s) (sent : finishSending c s id expected = some next) :
    DecoderWithin c next := by
  classical
  unfold finishSending at sent
  simp only [bind, Option.bind] at sent
  split at sent
  · cases sent
  · dsimp only at sent
    split at sent
    · cases sent
    · cases sent
      apply emit_within
      split
      · split <;> exact within
      · exact within

private theorem completeResponse_within {c : Config} {s next : Connection} {id : Nat}
    {fs : List FieldLine} {sec : Section} {body : Bytes}
    (within : DecoderWithin c s) (sent : completeResponse c s id fs sec body = some next) :
    DecoderWithin c next := by
  unfold completeResponse at sent
  cases h : sendHeaders c s id fs sec true with
  | none => simp [h] at sent
  | some headers =>
    have bounded := headersSend_within within h
    simp only [h, bind, Option.bind] at sent
    cases found : headers.streams id with
    | none => simp [found] at sent
    | some row =>
      simp only [found] at sent
      split at sent
      · cases sent
      · split at sent
        · exact finishSend_within bounded sent
        · cases d : sendData c headers id body with
          | none => simp [d] at sent
          | some data =>
            simp only [d] at sent
            exact finishSend_within (dataSend_within bounded d) sent

private theorem stopReading_within {c : Config} {s next : Connection} {id : Nat}
    (within : DecoderWithin c s) (sent : stopReading c s id = some next) : DecoderWithin c next := by
  unfold stopReading at sent
  simp only [bind, Option.bind] at sent
  split at sent
  · cases sent
  · dsimp only at sent
    split at sent
    · cases sent
    · cases sent
      exact emit_within _ _ (abandon_within _ within)

private theorem feedbackOne_within {c : Config} {s next : Connection} {i : DecoderInstr}
    (within : DecoderWithin c s) (sent : feedbackOne s i = some next) : DecoderWithin c next := by
  unfold feedbackOne at sent
  simp only [bind, Option.bind] at sent
  split at sent
  · cases sent
  · dsimp only at sent
    split at sent
    · split at sent
      · cases sent
      · cases sent; exact within
    · split at sent
      · cases sent
      · simp only at sent
        split at sent
        · cases sent
        · cases sent; exact within

private theorem sendGoaway_within {c : Config} {s : Connection} (bound : Nat)
    (within : DecoderWithin c s) : DecoderWithin c (sendGoaway c s bound) := by
  have base : DecoderWithin c (emitControl { s with sentGoaway := some bound } (.goaway bound)) :=
    emitControl_within _ within
  unfold sendGoaway
  try dsimp only
  split
  · apply fold_within s.pushIds _ _ base
    intro st item h
    split
    · exact reject_within _ h
    · exact h
  · apply fold_within s.streamIds _ _ base
    intro st item h
    repeat' first | exact h | exact cancel_within _ _ _ h | split

private theorem restart_within (c : Config) (s : Connection) (epoch : Nat) :
    DecoderWithin c (earlyRestarted c s epoch) :=
  ⟨Nat.zero_le _, initial_decoding_within c s.negotiated _⟩

theorem core_decoderWithin {c : Config} {s next : Connection} {event : Event}
    (within : DecoderWithin c s) (step : CoreStep c s event next) : DecoderWithin c next := by
  classical
  cases step with
  | startup =>
    apply feedback_within
    unfold requestStartup
    split
    · exact within
    · split <;> exact within
  | openQpack => exact within
  | allocate dir valid =>
    unfold allocate
    cases dir <;> exact within
  | abandonAllocation dir id valid =>
    unfold abandonAllocation
    cases dir <;> exact within
  | retireStream => exact within
  | retirePush => exact within
  | allocated request id =>
    unfold allocationComplete
    cases request.direction <;> exact within
  | allocationFailed request reason =>
    unfold Http3Engine.allocationFailed
    cases request.direction <;> exact within
  | opened request kind id =>
    apply feedback_within
    cases kind <;> exact within
  | openFailed request reason => cases reason <;> exact within
  | peerOpen => exact peerOpen_within _ within
  | «prefix» => exact peerPrefix_within _ _ _ within
  | pushId => exact peerPushId_within _ _ within
  | frame => exact receiveFrame_within _ _ _ _ _ within
  | sectionPrefix => exact prefix_within _ _ _ within
  | sectionRequired => exact required_within _ _ _ within
  | sectionComplete => exact complete_within _ _ _ _ _ within
  | sectionTooLarge => exact tooLarge_within _ within
  | dataChunk => exact receiveFrame_within _ _ _ _ _ within
  | encoder => exact encoder_within _ _ within
  | decoder => exact decoder_within _ _ within
  | malformed =>
    unfold faultResult
    split
    · exact within
    · exact cancel_within _ _ _ within
  | finish => exact receiveFinish_within _ within
  | reset => exact reset_within _ _ within
  | stop => exact stop_within _ _ within
  | ignored => exact receiveUnknown_within _ within
  | resume => exact resume_within _ _ _ _ within
  | request => exact emit_within _ _ (afterSection_within _ _ within)
  | headers next id fs sec overrideLimit valid => exact headersSend_within within valid
  | data next id bytes valid => exact dataSend_within within valid
  | finishSending next id expected valid => exact finishSend_within within valid
  | promise => exact emit_within _ _ (afterSection_within _ _ within)
  | openPush => exact within
  | increasePush => exact within
  | cancelPush =>
    unfold Http3Engine.cancelPush
    repeat' first | exact within | exact cancel_within _ _ _ within | (try dsimp only; split <;> simp_all)
  | cancelReceivedPush => exact reject_within _ within
  | cancelRequest => exact cancel_within _ _ _ within
  | stopReading next id valid => exact stopReading_within within valid
  | goaway => exact sendGoaway_within _ within
  | encode => exact within
  | feedbackOne next i valid => exact feedbackOne_within within valid
  | unknownFrame => exact within
  | unknownStream => exact within
  | tick => exact within
  | activity => exact within
  | earlyOutcome =>
    unfold Http3Engine.earlyOutcome
    repeat' first | exact within | split
  | earlyRestarted => exact restart_within _ _ _
  | expirePush =>
    split
    · exact within
    · exact cancel_within _ _ _ within
  | excessive => exact within
  | keepalive => exact within
  | idleClose => exact within
  | gracefulClose => exact within
  | abortConnection => exact within
  | transportClosed => exact within
  | tunnelFailure => exact cancel_within _ _ _ within
  | originInvalid =>
    exact emit_within _ _ (fold_within s.pushIds (rejectPush c) (fun _ _ h => reject_within _ h)
      (show DecoderWithin c { s with originUsable := false } from within))
  | fallback => exact within
  | drain => exact within

theorem result_decoderWithin {c : Config} {s next : Connection} {event : Event}
    (within : DecoderWithin c s) (step : Result c s event next) : DecoderWithin c next := by
  cases step with
  | core next valid => exact core_decoderWithin within valid
  | escalate => exact within
  | errorResponse next id r status fs sec clean valid =>
    have h := core_decoderWithin within valid
    apply emit_within
    apply afterSection_within
    exact h
  | finalInsteadOfContinue next base response id fs sec body valid continued baseState responseValid =>
    subst base
    have h := core_decoderWithin within valid
    exact completeResponse_within (show DecoderWithin c { next with lower := s.lower } from h) responseValid
  | otherOversizedStatus next id r status fs sec added valid =>
    have h := core_decoderWithin within valid
    apply afterSection_within
    exact h
  | cancelAfterReset => exact cancel_within _ _ _ (reset_within _ _ within)

private theorem close_within {c : Config} {s next : Connection}
    (within : DecoderWithin c next) : DecoderWithin c (closeNotifications c s next) := by
  classical
  unfold closeNotifications
  split
  · apply fold_within next.streamIds _ _ within
    intro st item h
    split <;> exact h
  · exact within

theorem step_decoderWithin {c : Config} {s next : Connection} {event : Event}
    (within : DecoderWithin c s) (step : Step c s event next) : DecoderWithin c next := by
  rcases step with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
  · apply close_within
    have bounded := result_decoderWithin within result
    rcases choices with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact bounded
  · exact within

theorem run_decoderWithin {c : Config} {s final : Connection} {events : List Event}
    (within : DecoderWithin c s) (run : Run c s events final) : DecoderWithin c final := by
  induction run with
  | nil => exact within
  | cons s next final event rest step tail ih => exact ih (step_decoderWithin within step)

/-- Any finite spec execution, including malformed input and closure, bounds
the decoder table and unknown-byte counter by configuration alone. -/
theorem initial_run_decoderWithin {c : Config} {n : Negotiated} {final : Connection}
    {events : List Event} (run : Run c (initial c n) events final) : DecoderWithin c final :=
  run_decoderWithin ⟨Nat.zero_le _, initial_decoding_within c n _⟩ run

/-- Entry overhead bounds the number of decoder entries as well as their
stored name and value bytes; the table uses RFC 9204's thirty-two-octet cost. -/
theorem initial_run_decoder_entries {c : Config} {n : Negotiated} {final : Connection}
    {events : List Event} (run : Run c (initial c n) events final) :
    32 * final.qpack.decoding.entries.length ≤ (settingsValues c.localSettings).table :=
  Table.entries_bound (initial_run_decoderWithin run).2

namespace Interface

open Http3Engine.Interface

theorem reachable_decoderWithin {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) {c : Config} {st : σ} (valid : ConfigValid c)
    (reachable : impl.Reachable trust c st) : DecoderWithin c (impl.view st) := by
  induction reachable with
  | start n hc hn source sup =>
    rw [ob.start c n hc hn source sup]
    exact ⟨Nat.zero_le _, initial_decoding_within c n _⟩
  | step event reachable taken ih => exact step_decoderWithin ih (ob.stepSound c _ _ _ valid reachable taken)

/-- The decoder bounds hold alongside the existing queue and outstanding
section bounds, under the capacity fixed at initialization. -/
theorem reachable_decoder_and_output {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) {c : Config} {st : σ} (valid : ConfigValid c)
    (reachable : impl.Reachable trust c st) :
    DecoderWithin c (impl.view st) ∧
      ∃ n, Output.Bounded (impl.capacity (impl.start c n)) (impl.view st) :=
  ⟨reachable_decoderWithin ob valid reachable, ob.reachable_within_start c st valid reachable⟩

end Interface

#print axioms step_decoderWithin
#print axioms initial_run_decoderWithin
#print axioms initial_run_decoder_entries
#print axioms Interface.reachable_decoder_and_output

end Http3Engine.Memory
