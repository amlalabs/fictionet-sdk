import Http3EngineSpec.StepWorkSending

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

/-!
Check 5 over the whole `Step` relation (RFC 9114 sections 4.1.1, 4.1.2, 4.2.2,
5.2, 5.4 and 8): the permitted `Result` alternatives, the wire error-code
choices and the closure notices, composed with the counted core steps of
`StepWorkSending`.

* `escalate` runs the counted core step and replaces its successor by one
  connection error.
* `errorResponse` and `otherOversizedStatus` run the counted core step, then
  check and send a replacement response. Its field list and section are the
  local responder's own inputs, checked against the encoder state after the
  triggering input (the state that writes the section), so their work is
  stated in those terms.
* `finalInsteadOfContinue` runs the counted core step, then the counted
  complete response (`completeResponseW`).
* `cancelAfterReset` is a counted reset followed by a counted cancellation.
* `WireChoices` only replaces error codes of commands the counted
  transition itself appended (RFC 9114 section 8.1). Choosing a permitted
  code for a command is part of writing that command, which `emitW` charges
  once per appended command; it is charged no further work.
* The replacement alternatives walk the core step's freshly appended
  commands, and each walk is charged per command: `errorResponseW` walks
  them for `DetectedStreamError`'s RESET_STREAM and STOP_SENDING and
  discards them, `oversizedStatusW` walks them for the 431 HEADERS and
  rewrites them. The queue position where they start is remembered, one
  operation. On a received message every counted core step appends at most
  as many commands as its work (`message_pays`), so these walks are within
  a constant times the core step's class bound.
* The `escalate` alternative's `DetectedStreamError` guard is charged one
  operation, as before; it is not covered by `message_pays`, which holds
  for received-message events only.
* `closeNotifications` is mirrored (`closeNotificationsW_value`): one walk
  of the rows, which stay within `rowLimit c` (`RowCount.run_rows_bound` on
  the extended run).
-/

namespace Http3Engine.Work

open Http3Engine.RowCount (rowLimit)

/-! ## Closure notices -/

/-- RFC 9114 sections 4.1.1 and 5.4: one row's closure notices. The retry
decision is one `HttpServices` policy call. -/
def closeRowW (c : Config) (t : Connection) (id : Nat) : Connection × Nat := by
  classical
  exact match t.streams id with
  | none => (t, 1)
  | some r =>
    let upper : List Upper := (if r.tunnel then [.tunnelClosed id true] else []) ++
      (if c.role = .client ∧ r.kind = .request ∧ r.receiving.complete = false ∧
        r.cancellationNotified = false then
        [.cancelled id .general (decide (RetrySafe c r
          (decide (∃ bound, t.peerGoaway = some bound ∧ bound ≤ id))))] else [])
    let e := emitW t [] upper
    (e.1, e.2 + 4)

theorem closeRowW_work (c : Config) (t : Connection) (id : Nat) : (closeRowW c t id).2 ≤ 7 := by
  classical
  unfold closeRowW
  split
  · simp
  · simp only [emitW, List.length_nil, List.length_append]
    split_ifs <;> simp

/-- The counted `closeNotifications`. -/
def closeNotificationsW (c : Config) (before after : Connection) : Connection × Nat := by
  classical
  exact if before.closed = false ∧ after.closed = true then
    let x := foldW (closeRowW c) after.streamIds after
    (x.1, x.2 + 1)
  else (after, 1)

theorem closeNotificationsW_value (c : Config) (before after : Connection) :
    (closeNotificationsW c before after).1 = closeNotifications c before after := by
  classical
  unfold closeNotificationsW closeNotifications
  split_ifs
  · refine foldW_value (closeRowW c) _ ?_ _ _
    intro t id
    unfold closeRowW
    dsimp only
    cases t.streams id <;> rfl
  · rfl

theorem closeNotificationsW_work (c : Config) (before after : Connection) :
    (closeNotificationsW c before after).2 ≤ 8 * after.streamIds.length + 2 := by
  classical
  have := foldW_work (closeRowW c) 7 (closeRowW_work c) after.streamIds after
  unfold closeNotificationsW
  split_ifs
  · simp only; omega
  · simp

theorem closeRowW_streamIds (c : Config) (t : Connection) (id : Nat) :
    (closeRowW c t id).1.streamIds = t.streamIds := by
  unfold closeRowW
  cases t.streams id <;> rfl

theorem foldW_streamIds {α : Type} (f : Connection → α → Connection × Nat)
    (same : ∀ t a, (f t a).1.streamIds = t.streamIds) (items : List α) (t : Connection) :
    (foldW f items t).1.streamIds = t.streamIds := by
  induction items generalizing t with
  | nil => rfl
  | cons a rest ih => simp only [foldW, ih, same]

theorem closeNotifications_streamIds (c : Config) (before after : Connection) :
    (closeNotifications c before after).streamIds = after.streamIds := by
  classical
  rw [← closeNotificationsW_value]
  unfold closeNotificationsW
  split_ifs
  · exact foldW_streamIds (closeRowW c) (closeRowW_streamIds c) _ _
  · rfl

/-! ## Appended commands are paid for

A counted transition appends lower-layer commands only through `emitW`
(one per command) and `connectionErrorW` (one command, charged four), so
the commands it appends are at most its work. The replacement alternatives
read and rewrite exactly those commands, and this bounds that walk by the
triggering transition's own work. -/

/-- The queue of lower-layer commands grows by at most the work. -/
def PaysLower (s : Connection) (p : Connection × Nat) : Prop := p.1.lower.length ≤ s.lower.length + p.2

theorem putStream_lower (s : Connection) (id : Nat) (v : Stream) : (putStream s id v).lower = s.lower := rfl
theorem putPush_lower (s : Connection) (id : Nat) (v : Push) : (putPush s id v).lower = s.lower := rfl
theorem emit_lower (s : Connection) (lower : List Lower) (upper : List Upper) :
    (emit s lower upper).lower = s.lower ++ lower := rfl
theorem connectionErrorW_lower (s : Connection) (error : Error) :
    (connectionErrorW s error).1.lower = s.lower ++ [.close error] := rfl

theorem abandonW_lower (c : Config) (s : Connection) (id : Nat) : (abandonW c s id).1.lower = s.lower := by
  unfold abandonW
  split
  · rfl
  · split_ifs <;> rfl

/-- Close a `PaysLower` goal once the counted primitives are unfolded. -/
macro "pays_close" : tactic =>
  `(tactic| first
    | omega
    | (simp only [PaysLower, emitW, emit_lower, putStreamW, putPushW, putStream_lower, putPush_lower,
        connectionErrorW_lower, connectionErrorW_work, abandonW_lower, List.length_append,
        List.length_cons, List.length_nil] at *; omega))

theorem connectionErrorW_pays (s : Connection) (error : Error) : PaysLower s (connectionErrorW s error) := by
  simp [PaysLower, connectionErrorW_lower, connectionErrorW_work]

theorem emitControlW_pays (s : Connection) (frame : Frame) : PaysLower s (emitControlW s frame) := by
  unfold emitControlW
  split <;> pays_close

theorem receiveUnknownW_pays (c : Config) (s : Connection) (count : Nat) :
    PaysLower s (receiveUnknownW c s count) := by
  unfold receiveUnknownW
  split <;> pays_close

theorem cancelStreamW_pays (c : Config) (s : Connection) (id : Nat) (error : Error) (known : Bool) :
    PaysLower s (cancelStreamW c s id error known) := by
  unfold cancelStreamW
  split
  · pays_close
  · simp only [PaysLower, emitW, emit_lower, putStreamW, List.length_append]
    split
    · split
      · simp only [abandonW_lower, putStream_lower]; omega
      · simp only [putPushW, putPush_lower, abandonW_lower, putStream_lower]; omega
    · simp only [abandonW_lower, putStream_lower]; omega

theorem oversizedHeadersW_pays (c : Config) (s : Connection) (id : Nat) (r : Stream) :
    PaysLower s (oversizedHeadersW c s id r) := by
  unfold oversizedHeadersW
  split
  · split <;> pays_close
  · have := cancelStreamW_pays c s id .message false
    pays_close

theorem messageDataW_pays (c : Config) (s : Connection) (id : Nat) (r : Stream) (bytes : Bytes) :
    PaysLower s (messageDataW c s id r bytes) := by
  have := cancelStreamW_pays c s id .message false
  unfold messageDataW
  dsimp only
  split_ifs <;> pays_close

theorem messageHeadersW_pays (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (raw : List FieldLine) (repair : Bool) : PaysLower s (messageHeadersW c s id r raw repair) := by
  classical
  have cancelled := cancelStreamW_pays c s id .message false
  have oversized := oversizedHeadersW_pays c s id r
  unfold messageHeadersW
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fs
  split_ifs <;> (repeat' split) <;> pays_close

theorem promiseFieldsW_pays (c : Config) (s : Connection) (parent push : Nat)
    (raw : List FieldLine) (repair : Bool) : PaysLower s (promiseFieldsW c s parent push raw repair) := by
  classical
  have cancelled := cancelStreamW_pays c s parent .message false
  unfold promiseFieldsW
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fs
  generalize (s.pushes push).getD { firstSeen := s.now } = previous
  split_ifs
  all_goals (repeat' split)
  all_goals first
    | pays_close
    | (generalize hx : emitControlW _ (.cancelPush push) = x
       have := hx ▸ emitControlW_pays _ _
       pays_close)
    | (generalize hy : cancelStreamW c _ _ .requestCancelled false = y
       have := hy ▸ cancelStreamW_pays _ _ _ _ _
       pays_close)

theorem decodeFrameSectionW_pays (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (frame : Frame) (sec : Section) (excess repair : Bool) :
    PaysLower s (decodeFrameSectionW c s id r frame sec excess repair) := by
  classical
  have oversized := oversizedHeadersW_pays c s id r
  unfold decodeFrameSectionW
  dsimp only
  repeat' (first | split_ifs | split)
  all_goals first
    | pays_close
    | (generalize hm : messageHeadersW c _ id r _ repair = m
       have := hm ▸ messageHeadersW_pays _ _ _ _ _ _
       pays_close)
    | (generalize hm : promiseFieldsW c _ id _ _ repair = m
       have := hm ▸ promiseFieldsW_pays _ _ _ _ _ _
       pays_close)

theorem goawayStreamW_pays (c : Config) (s : Connection) (bound id : Nat) :
    PaysLower s (goawayStreamW c s bound id) := by
  have := cancelStreamW_pays c s id .requestCancelled true
  have := cancelStreamW_pays c s id .requestCancelled false
  unfold goawayStreamW
  repeat' (first | split_ifs | split)
  all_goals pays_close

theorem rejectPushW_pays (c : Config) (s : Connection) (push : Nat) : PaysLower s (rejectPushW c s push) := by
  unfold rejectPushW
  split
  · pays_close
  · split
    · pays_close
    · simp only [putPushW]
      split_ifs
      · generalize hx : emitControlW _ (.cancelPush push) = x
        have := hx ▸ emitControlW_pays _ _
        split
        · pays_close
        · generalize hy : cancelStreamW c _ _ .requestCancelled false = y
          have := hy ▸ cancelStreamW_pays _ _ _ _ _
          pays_close
      · split
        · pays_close
        · generalize hy : cancelStreamW c _ _ .requestCancelled false = y
          have := hy ▸ cancelStreamW_pays _ _ _ _ _
          pays_close

theorem foldW_pays {α : Type} (f : Connection → α → Connection × Nat)
    (each : ∀ t a, PaysLower t (f t a)) (items : List α) (s : Connection) : PaysLower s (foldW f items s) := by
  induction items generalizing s with
  | nil => simp [foldW, PaysLower]
  | cons a rest ih =>
    have head := each s a
    have tail := ih (f s a).1
    simp only [PaysLower, foldW] at head tail ⊢
    omega

theorem goawayPushW_pays (c : Config) (bound : Nat) (t : Connection) (push : Nat) :
    PaysLower t (goawayPushW c bound t push) := by
  have := rejectPushW_pays c t push
  unfold goawayPushW
  split_ifs <;> pays_close

theorem peerGoawayW_pays (c : Config) (s : Connection) (n : Nat) : PaysLower s (peerGoawayW c s n) := by
  unfold peerGoawayW
  have rows := foldW_pays (fun t sid => goawayStreamW c t n sid) (fun t sid => goawayStreamW_pays c t n sid)
    s.streamIds { s with peerGoaway := some n }
  generalize foldW (fun t sid => goawayStreamW c t n sid) s.streamIds { s with peerGoaway := some n } = a at rows ⊢
  have pushes := foldW_pays (goawayPushW c n) (goawayPushW_pays c n) s.pushIds a.1
  simp only [PaysLower] at rows pushes
  simp only [PaysLower, emitW, emit_lower, List.length_append, List.length_cons, List.length_nil]
  split <;> (try simp only) <;> omega

theorem controlFrameW_pays (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (f : Frame) (duplicates : Bool) : PaysLower s (controlFrameW c s id r f duplicates) := by
  classical
  unfold controlFrameW
  cases f with
  | goaway n =>
    have := peerGoawayW_pays c s n
    dsimp only
    split_ifs <;> pays_close
  | cancelPush push =>
    simp only [putPushW]
    split_ifs
    all_goals (try split)
    all_goals first
      | pays_close
      | (generalize hx : cancelStreamW c _ _ .requestCancelled false = x
         have := hx ▸ cancelStreamW_pays _ _ _ _ _
         pays_close)
  | unknown kind bytes =>
    have := receiveUnknownW_pays c s bytes.length
    dsimp only
    split_ifs <;> pays_close
  | _ => dsimp only; split_ifs <;> (try split) <;> pays_close

theorem processFrameW_pays (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (f : Frame) (duplicates excess repair : Bool) :
    PaysLower s (processFrameW c s id r f duplicates excess repair) := by
  classical
  unfold processFrameW
  have control := controlFrameW_pays c s id r f duplicates
  generalize r.kind = kind
  cases kind <;> dsimp only
  case control => pays_close
  all_goals first
    | pays_close
    | skip
  all_goals (cases f <;> dsimp only)
  all_goals (try split_ifs)
  all_goals first
    | pays_close
    | (generalize hx : messageDataW c s id r _ = x
       have := hx ▸ messageDataW_pays c s id r _
       pays_close)
    | (generalize hx : decodeFrameSectionW c s id r _ _ excess repair = x
       have := hx ▸ decodeFrameSectionW_pays c s id r _ _ excess repair
       pays_close)
    | (generalize hx : receiveUnknownW c s _ = x
       have := hx ▸ receiveUnknownW_pays c s _
       pays_close)

theorem receiveFrameW_pays (c : Config) (s : Connection) (id : Nat) (f : Frame)
    (duplicates excess repair : Bool) : PaysLower s (receiveFrameW c s id f duplicates excess repair) := by
  classical
  unfold receiveFrameW
  split
  · pays_close
  · rename_i r found
    have processed := processFrameW_pays c s id r f duplicates excess repair
    have oversized := oversizedHeadersW_pays c s id r
    simp only [putStreamW]
    split_ifs <;> pays_close

theorem receiveSectionCompleteW_pays (c : Config) (s : Connection) (id : Nat) (sec : Section)
    (duplicates excess repair : Bool) :
    PaysLower s (receiveSectionCompleteW c s id sec duplicates excess repair) := by
  classical
  unfold receiveSectionCompleteW
  split
  · pays_close
  · rename_i row found
    split
    · rename_i head held
      dsimp only
      have oversized := oversizedHeadersW_pays c (putStream s id { row with pending := [] }) id
        { row with pending := [] }
      have processed := processFrameW_pays c (putStream s id { row with pending := [] }) id
        { row with pending := [] } (head.frame sec) duplicates excess repair
      simp only [putStreamW]
      split_ifs <;> pays_close
    · pays_close

theorem receiveSectionTooLargeW_pays (c : Config) (s : Connection) (id : Nat) :
    PaysLower s (receiveSectionTooLargeW c s id) := by
  unfold receiveSectionTooLargeW
  split
  · pays_close
  · rename_i row _
    have := oversizedHeadersW_pays c s id row
    pays_close

theorem processFinishW_pays (c : Config) (s : Connection) (id : Nat) (r : Stream) :
    PaysLower s (processFinishW c s id r) := by
  classical
  unfold processFinishW
  generalize r.kind = kind
  cases kind <;> dsimp only <;> (try pays_close)
  all_goals
    split_ifs
    all_goals first
      | pays_close
      | (generalize hx : cancelStreamW c _ id _ false = x
         have := hx ▸ cancelStreamW_pays _ _ _ _ _
         pays_close)
      | ((repeat' split) <;> pays_close)

theorem receiveFinishW_pays (c : Config) (s : Connection) (id : Nat) : PaysLower s (receiveFinishW c s id) := by
  unfold receiveFinishW
  split
  · pays_close
  · rename_i r found
    have finished := processFinishW_pays c s id r
    dsimp only
    split_ifs <;> pays_close

theorem resumeW_pays (c : Config) (s : Connection) (id : Nat) (duplicates excess repair : Bool) :
    PaysLower s (resumeW c s id duplicates excess repair) := by
  classical
  unfold resumeW
  split
  · pays_close
  · rename_i r found
    split_ifs
    · pays_close
    · generalize r.pending = items
      cases items with
      | nil => pays_close
      | cons p rest =>
        cases p with
        | frame f =>
          have := processFrameW_pays c (putStream s id { r with pending := rest }) id
            { r with pending := rest } f duplicates excess repair
          pays_close
        | finish =>
          have := processFinishW_pays c (putStream s id { r with pending := rest }) id { r with pending := rest }
          pays_close
        | started _ => pays_close
        | required _ => pays_close

/-- RFC 9114 sections 4.1.2 and 4.2.2: on a received message, the counted
core step appends at most as many lower-layer commands as its work. -/
theorem message_pays {c : Config} {s : Connection} {e : Event} {id : Nat}
    (incoming : MessageReceiveEvent e id) (p : Connection × Nat) (member : p ∈ coreCounted c s e) :
    PaysLower s p := by
  rcases List.mem_append.mp member with inCounted | inSending
  · cases e <;> simp only [MessageReceiveEvent] at incoming <;>
      simp only [counted, List.mem_singleton] at inCounted <;> subst inCounted
    all_goals first
      | exact receiveFrameW_pays _ _ _ _ _ _ _
      | exact receiveSectionCompleteW_pays _ _ _ _ _ _ _
      | exact receiveSectionTooLargeW_pays _ _ _
      | exact receiveFinishW_pays _ _ _
      | exact resumeW_pays _ _ _ _ _ _
  · cases e <;> simp only [MessageReceiveEvent] at incoming <;> simp [sendingCounted] at inSending

/-! ## Runs extend by one step -/

theorem run_snoc {c : Config} {s t u : Connection} {events : List Event} {e : Event}
    (run : Run c s events t) (step : Step c t e u) : Run c s (events ++ [e]) u := by
  induction run with
  | nil => exact Run.cons _ _ _ _ _ step (Run.nil _)
  | cons s next final event rest first tail ih => exact Run.cons _ _ _ _ _ first (ih step)

/-! ## The `Result` alternatives -/

/-- RFC 9114 sections 4.1.2 and 4.2.2: the counted replacement error
response. The encoding check is against the encoder state after the
triggering input; the response grammar, `sendCheck` and the length checks
are shared calls, each reading the request method. The commands the
triggering step appended start at the remembered queue position (one
operation); the guard `DetectedStreamError` walks them for the RESET_STREAM
and for the STOP_SENDING (`memW`, the second walk also decides the
STOP_SENDING to keep), and replacing them discards each one. -/
def errorResponseW (c : Config) (before next : Connection) (id : Nat) (r : Stream)
    (fields : List FieldLine) (sec : Section) (clean : Bool) : Connection × Nat :=
  let added := next.lower.drop before.lower.length
  let reset := memW (Lower.reset id .message) added
  let stop := memW (Lower.stop id .message) added
  let enc := encodesFieldsW c next id fields sec
  let a := afterSendSectionW c { next with lower := before.lower } id sec
  let out : List Lower := [.frame id (.headers sec)] ++
    (if clean then [.finish id] else [.reset id .message]) ++
    (if stop.1 then [.stop id .message] else [])
  let e := emitW a.1 out []
  (e.1, enc.2 + a.2 + e.2 + reset.2 + stop.2 + added.length + 3 * r.requestFields.length + 13)

theorem errorResponseW_value (c : Config) (before next : Connection) (id : Nat) (r : Stream)
    (fields : List FieldLine) (sec : Section) (clean : Bool) :
    (errorResponseW c before next id r fields sec clean).1 =
      emit (afterSendSection c { next with lower := before.lower } id sec)
        ([.frame id (.headers sec)] ++
          (if clean then [.finish id] else [.reset id .message]) ++
          (if .stop id .message ∈ next.lower.drop before.lower.length then
            [.stop id .message] else [])) [] := by
  simp only [errorResponseW, emitW, afterSendSectionW_value, memW_value, decide_eq_true_eq]

/-- The walks are over the commands the triggering step appended. -/
theorem errorResponseW_work (c : Config) (before next : Connection) (id : Nat) (r : Stream)
    (fields : List FieldLine) (sec : Section) (clean : Bool) :
    (errorResponseW c before next id r fields sec clean).2 ≤
      sectionBound c next fields sec + 3 * r.requestFields.length +
        3 * (next.lower.length - before.lower.length) + 25 := by
  have encodes := encodesFieldsW_work c next id fields sec
  have after := afterSendWork_le c.staticTable next.qpack.encoding sec
  have reset := memW_work (Lower.reset id .message) (next.lower.drop before.lower.length)
  have stop := memW_work (Lower.stop id .message) (next.lower.drop before.lower.length)
  rw [List.length_drop] at reset stop
  unfold errorResponseW sectionBound
  simp only [afterSendSectionW_work_eq, emitW, List.length_append, List.length_cons, List.length_nil,
    List.length_drop]
  split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- RFC 9114 sections 4.2.2 and 10.5.1: the counted replacement of the
automatic 431 response by another 4xx response. The guard that the
triggering step appended the 431 HEADERS walks its appended commands
(`memW`), and the substitution rewrites each of them once; comparing a
command with the fixed 431 HEADERS command is one operation. -/
def oversizedStatusW (c : Config) (before next : Connection) (id : Nat) (r : Stream)
    (fields : List FieldLine) (sec : Section) (added : List Lower) : Connection × Nat :=
  let found := memW (Lower.frame id (.headers (literalSection (statusFields 431)))) added
  let enc := encodesFieldsW c next id fields sec
  let a := afterSendSectionW c { next with lower := before.lower ++ added.map (fun out =>
    if out = .frame id (.headers (literalSection (statusFields 431))) then .frame id (.headers sec) else out) }
    id sec
  (a.1, enc.2 + a.2 + found.2 + added.length + 3 * r.requestFields.length + 14)

theorem oversizedStatusW_value (c : Config) (before next : Connection) (id : Nat) (r : Stream)
    (fields : List FieldLine) (sec : Section) (added : List Lower) :
    (oversizedStatusW c before next id r fields sec added).1 =
      afterSendSection c { next with lower := before.lower ++ added.map (fun out =>
        if out = .frame id (.headers (literalSection (statusFields 431))) then
          .frame id (.headers sec) else out) } id sec := by
  simp only [oversizedStatusW, afterSendSectionW_value]

theorem oversizedStatusW_work (c : Config) (before next : Connection) (id : Nat) (r : Stream)
    (fields : List FieldLine) (sec : Section) (added : List Lower) :
    (oversizedStatusW c before next id r fields sec added).2 ≤
      sectionBound c next fields sec + 3 * r.requestFields.length + 2 * added.length + 18 := by
  have encodes := encodesFieldsW_work c next id fields sec
  have after := afterSendWork_le c.staticTable next.qpack.encoding sec
  have found := memW_work (Lower.frame id (.headers (literalSection (statusFields 431)))) added
  unfold oversizedStatusW sectionBound
  simp only [afterSendSectionW_work_eq]
  omega

/-- The counted alternatives of `Result`, each with the work bound its own
inputs add to the core step's class bound. -/
inductive ResultCounted (c : Config) (s : Connection) (e : Event) : Connection × Nat → Nat → Prop where
  | core (p : Connection × Nat) (member : p ∈ coreCounted c s e) : ResultCounted c s e p 0
  | escalate (p : Connection × Nat) (member : p ∈ coreCounted c s e) (error : Error) :
      ResultCounted c s e (connectionError s error, p.2 + 5) 5
  | errorResponse (p : Connection × Nat) (member : p ∈ coreCounted c s e) (id : Nat) (r : Stream)
      (fields : List FieldLine) (sec : Section) (clean : Bool) (incoming : MessageReceiveEvent e id) :
      ResultCounted c s e
        ((errorResponseW c s p.1 id r fields sec clean).1,
          p.2 + (errorResponseW c s p.1 id r fields sec clean).2)
        (sectionBound c p.1 fields sec + 3 * r.requestFields.length + 3 * coreBound c s e + 25)
  | finalInsteadOfContinue (p : Connection × Nat) (member : p ∈ coreCounted c s e) (id : Nat)
      (fields : List FieldLine) (sec : Section) (body : Bytes) (response : Connection)
      (sent : (completeResponseW c { p.1 with lower := s.lower } id fields sec body).1 = some response) :
      ResultCounted c s e
        (response, p.2 + (completeResponseW c { p.1 with lower := s.lower } id fields sec body).2)
        (sectionBound c p.1 fields sec + 2 * fields.length + 7 * requestFieldsOf p.1 id + 85)
  | otherOversizedStatus (p : Connection × Nat) (member : p ∈ coreCounted c s e) (id : Nat) (r : Stream)
      (fields : List FieldLine) (sec : Section) (added : List Lower)
      (produced : p.1.lower = s.lower ++ added) (incoming : MessageReceiveEvent e id) :
      ResultCounted c s e
        ((oversizedStatusW c s p.1 id r fields sec added).1,
          p.2 + (oversizedStatusW c s p.1 id r fields sec added).2)
        (sectionBound c p.1 fields sec + 3 * r.requestFields.length + 2 * coreBound c s e + 18)
  | cancelAfterReset (id : Nat) (error chosen : Error) (known : Bool) :
      ResultCounted c s e
        ((cancelStreamW c (receiveResetW c s id error).1 id chosen known).1,
          (receiveResetW c s id error).2 + (cancelStreamW c (receiveResetW c s id error).1 id chosen known).2 + 2)
        58

/-- Every `Result` is one of the counted alternatives. -/
theorem result_counted {c : Config} {s t : Connection} {e : Event} (result : Result c s e t) :
    ∃ p x, ResultCounted c s e p x ∧ p.1 = t := by
  classical
  cases result with
  | core next core =>
    obtain ⟨p, member, value⟩ := core_counted_all core
    exact ⟨p, 0, .core p member, value⟩
  | escalate next id error core =>
    obtain ⟨p, member, _⟩ := core_counted_all core
    exact ⟨_, 5, .escalate p member error, rfl⟩
  | errorResponse next id r status fields sec clean core _ _ _ _ _ _ _ _ _ _ _ incoming =>
    obtain ⟨p, member, value⟩ := core_counted_all core
    refine ⟨_, _, .errorResponse p member id r fields sec clean incoming, ?_⟩
    subst value
    exact errorResponseW_value c s p.1 id r fields sec clean
  | finalInsteadOfContinue next base _ id fields sec body core continued baseState accepted =>
    obtain ⟨p, member, value⟩ := core_counted_all core
    subst value baseState
    have sent : (completeResponseW c { p.1 with lower := s.lower } id fields sec body).1 = some t := by
      rw [completeResponseW_value]; exact accepted
    exact ⟨_, _, .finalInsteadOfContinue p member id fields sec body t sent, rfl⟩
  | otherOversizedStatus next id r status fields sec added core _ produced _ _ _ _ _ _ incoming =>
    obtain ⟨p, member, value⟩ := core_counted_all core
    subst value
    exact ⟨_, _, .otherOversizedStatus p member id r fields sec added produced incoming,
      oversizedStatusW_value c s p.1 id r fields sec added⟩
  | cancelAfterReset id r error =>
    refine ⟨_, _, .cancelAfterReset id error (if r.processed then .requestCancelled else .requestRejected)
      (!r.processed), ?_⟩
    simp only [cancelStreamW_value, receiveResetW_value]

theorem resultCounted_bound {c : Config} {s : Connection} {e : Event} (reach : Reach c s)
    {p : Connection × Nat} {x : Nat} (counted : ResultCounted c s e p x) : p.2 ≤ coreBound c s e + x := by
  cases counted with
  | core p member => exact Nat.le_trans (core_bound reach e p member) (Nat.le_add_right _ _)
  | escalate p member error =>
    have := core_bound reach e p member
    simp only
    omega
  | errorResponse p member id r fields sec clean incoming =>
    have core := core_bound reach e p member
    have paid := message_pays incoming p member
    have := errorResponseW_work c s p.1 id r fields sec clean
    simp only [PaysLower] at paid
    simp only
    omega
  | finalInsteadOfContinue p member id fields sec body response sent =>
    have core := core_bound reach e p member
    have := completeResponseW_work c { p.1 with lower := s.lower } id fields sec body
    simp only [sectionBound, encodesBound, requestFieldsOf] at this ⊢
    omega
  | otherOversizedStatus p member id r fields sec added produced incoming =>
    have core := core_bound reach e p member
    have paid := message_pays incoming p member
    have := oversizedStatusW_work c s p.1 id r fields sec added
    simp only [PaysLower, produced, List.length_append] at paid
    simp only
    omega
  | cancelAfterReset id error chosen known =>
    have := receiveResetW_work c s id error
    have := cancelStreamW_work c (receiveResetW c s id error).1 id chosen known
    simp only
    omega

/-! ## The step -/

/-- Check 5 for the `Step` relation: from every state reachable by `Run`
from `initial`, a step is either a counted `Result` alternative relabeled by
wire error-code choices and followed by the counted closure notices, whose
total work is within the core step's class bound, the alternative's own
inputs, and one walk of at most `rowLimit c` rows; or a drain of a closed
connection, the counted drain transition. -/
theorem step_work {c : Config} {n : Negotiated} {events : List Event} {s t : Connection} {e : Event}
    (valid : ConfigValid c) (run : Run c (initial c n) events s) (step : Step c s e t) :
    (∃ p x chosen, ResultCounted c s e p x ∧ WireChoices s p.1 chosen ∧
      (closeNotificationsW c s chosen).1 = t ∧
      p.2 + (closeNotificationsW c s chosen).2 + 2 ≤ coreBound c s e + x + 8 * rowLimit c + 4) ∨
    (∃ p ∈ coreCounted c s e, p.1 = t ∧ p.2 ≤ coreBound c s e) := by
  have reach := reach_of_run valid run
  have later := run_snoc run step
  have rows := RowCount.run_rows_bound valid later
  rcases step with ⟨_, _, intermediate, chosen, result, choices, after⟩ |
    ⟨lower, upper, input, lowerBound, upperBound, _, after⟩
  · left
    obtain ⟨p, x, counted, value⟩ := result_counted result
    subst value
    refine ⟨p, x, chosen, counted, choices, by rw [closeNotificationsW_value, after], ?_⟩
    have work := resultCounted_bound reach counted
    have close := closeNotificationsW_work c s chosen
    have same : chosen.streamIds = t.streamIds := by
      rw [after, closeNotifications_streamIds]
    rw [same] at close
    omega
  · right
    subst input after
    refine ⟨_, List.mem_append_left _ (List.mem_singleton_self _), rfl, ?_⟩
    simp only [coreBound, eventBound, sendingBound]
    omega

end Http3Engine.Work

end

#print axioms Http3Engine.Work.closeNotificationsW_value
#print axioms Http3Engine.Work.closeNotificationsW_work
#print axioms Http3Engine.Work.result_counted
#print axioms Http3Engine.Work.resultCounted_bound
#print axioms Http3Engine.Work.step_work
#print axioms Http3Engine.Work.message_pays
#print axioms Http3Engine.Work.errorResponseW_value
#print axioms Http3Engine.Work.errorResponseW_work
#print axioms Http3Engine.Work.oversizedStatusW_value
#print axioms Http3Engine.Work.oversizedStatusW_work
