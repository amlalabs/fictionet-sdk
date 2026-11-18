import Http3EngineSpec.QueueInvariant
import Http3EngineSpec.RowAdmission
import Http3EngineSpec.UnknownInput

set_option autoImplicit false

/-!
The retained stream rows of every reachable state are bounded by
configuration. RFC 9000 section 4.6 and RFC 9114 section 6: a peer row spends
MAX_STREAMS credit the provider granted, and only retirement returns it; a
trusted local row spends the local API budget, with three slots reserved for
the critical streams.

`RowAdmission` proved the admitting transitions. This file proves the
remaining half: no other transition creates a row. Every other `putStream`
in the engine updates a row it has just looked up. The relation `Rows b t`
says `t` holds no row that `b` does not, and records every critical stream
`b` had opened. Combined with the existing catalog invariant (the live index
lists exactly the rows, without duplicates), the counts then carry over.
-/

namespace Http3Engine.RowCount

def Rows (b t : Connection) : Prop :=
  (∀ x, t.streams x ≠ none → b.streams x ≠ none) ∧
  (t.localControl = none → b.localControl = none) ∧
  (t.localEncoder = none → b.localEncoder = none) ∧
  (t.localDecoder = none → b.localDecoder = none)

variable {c : Config} {b : Connection}

theorem Rows.refl (s : Connection) : Rows s s := ⟨fun _ h => h, id, id, id⟩

theorem Rows.trans {a t u : Connection} (first : Rows a t) (second : Rows t u) : Rows a u :=
  ⟨fun x h => first.1 x (second.1 x h), fun h => first.2.1 (second.2.1 h),
    fun h => first.2.2.1 (second.2.2.1 h), fun h => first.2.2.2 (second.2.2.2 h)⟩

theorem Rows.putStream {t : Connection} (valid : Rows b t) (id : Nat) (row : Stream)
    (found : t.streams id ≠ none) : Rows b (Http3Engine.putStream t id row) := by
  refine ⟨?_, valid.2⟩
  intro x present
  simp only [Http3Engine.putStream] at present
  split at present
  · rename_i same
    subst same
    exact valid.1 _ found
  · exact valid.1 x present

theorem Rows.putPush {t : Connection} (valid : Rows b t) (push : Nat) (p : Push) :
    Rows b (Http3Engine.putPush t push p) := valid

theorem Rows.emit {t : Connection} (valid : Rows b t) (lower : List Lower := [])
    (upper : List Upper := []) : Rows b (Http3Engine.emit t lower upper) := valid

theorem Rows.connectionError {t : Connection} (valid : Rows b t) (error : Error) :
    Rows b (Http3Engine.connectionError t error) := valid

theorem Rows.emitControl {t : Connection} (valid : Rows b t) (frame : Frame) :
    Rows b (Http3Engine.emitControl t frame) := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem Rows.receiveUnknown {t : Connection} (valid : Rows b t) (count : Nat) :
    Rows b (Http3Engine.receiveUnknown c t count) :=
  receiveUnknown_preserves (P := Rows b) c t count valid (valid.connectionError _)

theorem Rows.abandon {t : Connection} (valid : Rows b t) (id : Nat) :
    Rows b (Http3Engine.abandon c t id) := by
  unfold Http3Engine.abandon
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · exact valid.putStream id _ (by simp [found])

theorem Rows.cancelStream {t : Connection} (valid : Rows b t) (id : Nat) (error : Error)
    (known : Bool := false) : Rows b (Http3Engine.cancelStream c t id error known) := by
  classical
  unfold Http3Engine.cancelStream
  split
  · exact valid
  · rename_i row found
    have changed : ∀ r : Stream, Rows b (Http3Engine.abandon c (Http3Engine.putStream t id r) id) :=
      fun r => (valid.putStream id r (by simp [found])).abandon id
    dsimp only
    apply Rows.emit
    split
    · split
      · exact changed _
      · exact (changed _).putPush _ _
    · exact changed _

theorem Rows.faultResult {t : Connection} (valid : Rows b t) (id : Nat) (fault : Fault)
    (escalate : Bool) : Rows b (Http3Engine.faultResult c t id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid
  · exact valid.cancelStream id _

theorem Rows.oversizedHeaders {t : Connection} (valid : Rows b t) (id : Nat) (row : Stream)
    (found : t.streams id ≠ none) : Rows b (Http3Engine.oversizedHeaders c t id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · exact ((valid.putStream id _ found).abandon id).emit _ _
  · exact valid.cancelStream id .message

theorem Rows.messageData {t : Connection} (valid : Rows b t) (id : Nat) (row : Stream)
    (bytes : Bytes) (found : t.streams id ≠ none) :
    Rows b (Http3Engine.messageData c t id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid
  · split
    · exact valid.connectionError .frameUnexpected
    · dsimp only
      split
      · exact valid.cancelStream id .message
      · exact (valid.putStream id _ found).emit _ _

theorem Rows.messageHeaders {t : Connection} (valid : Rows b t) (id : Nat) (row : Stream)
    (raw : List FieldLine) (repair : Bool) (found : t.streams id ≠ none) :
    Rows b (Http3Engine.messageHeaders c t id row raw repair) := by
  classical
  unfold Http3Engine.messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  split
  · exact valid.oversizedHeaders id row found
  · split
    · exact valid.connectionError .frameUnexpected
    · split
      · split
        · split
          · exact valid.cancelStream id .message
          · split
            · exact valid.cancelStream id .message
            · split
              · exact valid
              · exact (valid.putStream id _ found).emit _ _
        · split
          · exact (valid.putStream id _ found).emit _ _
          · exact valid.cancelStream id .message
      · split
        · exact (valid.putStream id _ found).emit _ _
        · exact valid.cancelStream id .message
      · exact valid.connectionError .frameUnexpected

theorem Rows.fold {t : Connection} (valid : Rows b t) (step : Connection → Nat → Connection)
    (ids : List Nat) (preserved : ∀ next id, Rows b next → Rows b (step next id)) :
    Rows b (ids.foldl step t) := by
  induction ids generalizing t with
  | nil => exact valid
  | cons id ids ih => exact ih (preserved t id valid)

theorem Rows.goawayStream {t : Connection} (valid : Rows b t) (bound id : Nat) :
    Rows b (Http3Engine.goawayStream c t bound id) := by
  unfold Http3Engine.goawayStream
  split
  · exact valid
  · split
    · split
      · exact valid.cancelStream id .requestCancelled true
      · exact valid
    · split
      · exact valid.cancelStream id .requestCancelled
      · exact valid
    · exact valid

theorem Rows.rejectPush {t : Connection} (valid : Rows b t) (push : Nat) :
    Rows b (Http3Engine.rejectPush c t push) := by
  unfold Http3Engine.rejectPush
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · have named := valid.putPush push { row with cancelled := true }
      have sent : Rows b (if c.role = .server ∨ row.stream = none then
          Http3Engine.emitControl (Http3Engine.putPush t push { row with cancelled := true }) (.cancelPush push)
          else Http3Engine.putPush t push { row with cancelled := true }) := by
        split
        · exact named.emitControl _
        · exact named
      dsimp only
      split
      · exact sent
      · exact sent.cancelStream _ .requestCancelled

theorem Rows.controlFrame {t : Connection} (valid : Rows b t) (id : Nat) (row : Stream)
    (frame : Frame) (duplicates : Bool) (found : t.streams id ≠ none) :
    Rows b (Http3Engine.controlFrame c t id row frame duplicates) := by
  classical
  cases frame <;> simp only [Http3Engine.controlFrame, Bool.false_eq_true,
    and_false, and_true, ite_false]
  case settings entries =>
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · exact valid.putStream id _ found
  case goaway bound =>
    split
    · exact valid
    · split
      · exact valid
      · have cancelled := (show Rows b { t with peerGoaway := some bound } from valid).fold
          (fun next sid => Http3Engine.goawayStream c next bound sid) t.streamIds
          (fun next sid good => good.goawayStream bound sid)
        apply Rows.emit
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
      · split <;> exact valid
  case cancelPush push =>
    split
    · exact valid
    · generalize (if c.role = .server then t.peerMaximumPush else t.sentMaximumPush) = maximum
      split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · split
            · exact valid
            · exact (valid.putPush push _).cancelStream _ .requestCancelled
  case unknown kind bytes =>
    split
    · exact valid
    · split
      · exact valid.receiveUnknown _
      · exact valid.connectionError _
  case data | headers | pushPromise => split <;> exact valid

theorem Rows.attachPushFields {t : Connection} (valid : Rows b t) (push : Push)
    (fields : List FieldLine) :
    Rows b (match push.stream with
      | none => t
      | some id => match t.streams id with
        | none => t
        | some row => Http3Engine.putStream t id { row with requestFields := fields }) := by
  split
  · exact valid
  · split
    · exact valid
    · rename_i row located
      exact valid.putStream _ _ (by simp [located])

theorem Rows.promiseFields {t : Connection} (valid : Rows b t) (parent push : Nat)
    (raw : List FieldLine) (repair : Bool) :
    Rows b (Http3Engine.promiseFields c t parent push raw repair) := by
  classical
  unfold Http3Engine.promiseFields
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  generalize (t.pushes push).getD { firstSeen := t.now } = previous
  split
  · exact valid
  · split
    · exact valid
    · split
      · exact valid.cancelStream parent .message
      · split
        · exact valid.cancelStream parent .message
        · generalize decide (PushRequest c fields ∧
            (∀ maximum, (settingsValues c.localSettings).fields = some maximum → fieldSize raw ≤ maximum) ∧
            ∀ bound, t.sentGoaway = some bound → push < bound) = usable
          let row : Push := { previous with fields := some raw, repaired := repair, usable := usable, cancelled := previous.cancelled || !usable }
          let counted := { Http3Engine.putPush t push row with
            pushCount := t.pushCount + if previous.fields = none ∧ previous.stream = none then 1 else 0 }
          have numbered : Rows b counted := valid
          have attached := numbered.attachPushFields row fields
          split
          · exact attached
          · cases hasStream : previous.stream with
            | none =>
              simpa only [row, counted, hasStream] using attached.emitControl (.cancelPush push)
            | some sid =>
              have cancelled := attached.cancelStream (c := c) sid .requestCancelled
              cases foundRow : t.streams sid <;>
                simpa only [row, counted, hasStream, Http3Engine.putPush, foundRow] using cancelled

theorem Rows.decodeFrameSection {t : Connection} (valid : Rows b t) (id : Nat) (row : Stream)
    (frame : Frame) (sec : Section) (excess repair : Bool) (found : t.streams id ≠ none) :
    Rows b (Http3Engine.decodeFrameSection c t id row frame sec excess repair) := by
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid
  · exact valid.oversizedHeaders id row found
  · split
    · exact valid
    · have acknowledged : Rows b (if sec.required = 0 then t else
          { t with qpack := { t.qpack with feedback := t.qpack.feedback ++ [(.sectionAck id, sec.required)] } }) := by
        split <;> exact valid
      have located : (if sec.required = 0 then t else
          { t with qpack := { t.qpack with feedback := t.qpack.feedback ++ [(.sectionAck id, sec.required)] } }).streams id ≠ none := by
        split <;> exact found
      dsimp only
      cases frame with
      | headers fieldSection => exact acknowledged.messageHeaders id row _ repair located
      | pushPromise pid fieldSection => exact acknowledged.promiseFields id pid _ repair
      | data _ | settings _ | cancelPush _ | goaway _ | maxPushId _ | unknown _ _ =>
        exact valid.connectionError _

theorem Rows.processFrame {t : Connection} (valid : Rows b t) (id : Nat) (row : Stream)
    (frame : Frame) (duplicates excess repair : Bool) (found : t.streams id ≠ none) :
    Rows b (Http3Engine.processFrame c t id row frame duplicates excess repair) := by
  unfold Http3Engine.processFrame
  cases kind : row.kind
  case control => exact valid.controlFrame id row frame duplicates found
  case request | push =>
    cases frame with
    | unknown kind bytes =>
      dsimp only
      split
      · exact valid.receiveUnknown _
      · exact valid.connectionError _
    | data bytes => exact valid.messageData id row bytes found
    | headers sec => exact valid.decodeFrameSection id row (.headers sec) sec excess repair found
    | pushPromise pid sec =>
      dsimp only
      split
      · exact valid
      · split
        · exact valid
        · exact valid.decodeFrameSection id row (.pushPromise pid sec) sec excess repair found
    | cancelPush _ | settings _ | goaway _ | maxPushId _ => exact valid
  case «prefix» | pushPrefix | encoder | decoder | ignored => exact valid

theorem Rows.receiveFrame {t : Connection} (valid : Rows b t) (id : Nat) (frame : Frame)
    (duplicates excess repair : Bool) :
    Rows b (Http3Engine.receiveFrame c t id frame duplicates excess repair) := by
  classical
  unfold Http3Engine.receiveFrame
  split
  · exact valid
  · rename_i row found
    have located : t.streams id ≠ none := by simp [found]
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · split
            · exact valid.oversizedHeaders id row located
            · split
              · dsimp only
                split
                · exact valid.connectionError _
                · exact valid.putStream id _ located
              · exact valid.processFrame id row frame duplicates excess repair located

theorem Rows.receiveSectionRequired {t : Connection} (valid : Rows b t) (id : Nat)
    (push : Option Nat) (encoded : Nat) :
    Rows b (Http3Engine.receiveSectionRequired c t id push encoded) := by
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
        · split
          · exact valid.connectionError _
          · exact valid.putStream id _ (by simp [found])

theorem Rows.receiveSectionPrefix {t : Connection} (valid : Rows b t) (id : Nat)
    (push : Option Nat) (pfx : Qpack.Interface.Prefix) :
    Rows b (Http3Engine.receiveSectionPrefix c t id push pfx) := by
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
          · exact valid.putStream id _ (by simp [found])
    · exact valid

theorem Rows.receiveSectionComplete {t : Connection} (valid : Rows b t) (id : Nat) (sec : Section)
    (duplicates excess repair : Bool) :
    Rows b (Http3Engine.receiveSectionComplete c t id sec duplicates excess repair) := by
  unfold Http3Engine.receiveSectionComplete
  split
  · exact valid
  · rename_i row found
    have located : t.streams id ≠ none := by simp [found]
    split
    · split
      · exact valid
      · dsimp only
        have cleared := valid.putStream id { row with pending := [] } located
        have present : (Http3Engine.putStream t id { row with pending := [] }).streams id ≠ none := by
          simp [Http3Engine.putStream]
        split
        · exact cleared.oversizedHeaders id _ present
        · exact cleared.processFrame id _ _ duplicates excess repair present
    · exact valid

theorem Rows.receiveSectionTooLarge {t : Connection} (valid : Rows b t) (id : Nat) :
    Rows b (Http3Engine.receiveSectionTooLarge c t id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact valid
  · rename_i row found
    exact valid.oversizedHeaders id _ (by simp [found])

theorem Rows.processFinish {t : Connection} (valid : Rows b t) (id : Nat) (row : Stream)
    (found : t.streams id ≠ none) : Rows b (Http3Engine.processFinish c t id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind
  case control | encoder | decoder => exact valid.connectionError _
  case «prefix» | pushPrefix | ignored => exact valid.putStream id _ found
  case request | push =>
    dsimp only
    split
    · exact valid
    · split
      · exact (valid.putStream id _ found).cancelStream id _
      · split
        · exact (valid.putStream id _ found).cancelStream id _
        · apply Rows.emit
          first
          | exact valid.putStream id _ found
          | (split
             · exact valid.putStream id _ found
             · exact (valid.putStream id _ found).putPush _ _)

theorem Rows.receiveFinish {t : Connection} (valid : Rows b t) (id : Nat) :
    Rows b (Http3Engine.receiveFinish c t id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact valid
  · rename_i row found
    have located : t.streams id ≠ none := by simp [found]
    split
    · exact valid
    · split
      · exact (valid.putStream id _ located).connectionError _
      · split
        · exact valid.processFinish id row located
        · split
          · exact valid
          · exact valid.putStream id _ located

theorem Rows.resume {t : Connection} (valid : Rows b t) (id : Nat) (duplicates excess repair : Bool) :
    Rows b (Http3Engine.resume c t id duplicates excess repair) := by
  unfold Http3Engine.resume
  split
  · exact valid
  · rename_i row found
    have located : t.streams id ≠ none := by simp [found]
    split
    · exact valid
    · split
      · exact valid
      · rename_i first rest held
        have advanced := valid.putStream id { row with pending := rest } located
        have present : (Http3Engine.putStream t id { row with pending := rest }).streams id ≠ none := by
          simp [Http3Engine.putStream]
        cases first with
        | frame frame => exact advanced.processFrame id _ frame duplicates excess repair present
        | finish => exact advanced.processFinish id _ present
        | started _ | required _ => exact valid

theorem Rows.receiveReset {t : Connection} (valid : Rows b t) (id : Nat) (error : Error) :
    Rows b (Http3Engine.receiveReset c t id error) := by
  unfold Http3Engine.receiveReset
  split
  · exact valid
  · rename_i row found
    have located : t.streams id ≠ none := by simp [found]
    cases kind : row.kind
    case control | encoder | decoder => exact valid.connectionError _
    case «prefix» | pushPrefix | ignored => exact valid.putStream id _ located
    case request | push =>
      dsimp only
      split
      · exact valid
      · generalize peerCode c row error = code
        have base : ∀ r : Stream, Rows b (Http3Engine.abandon c (Http3Engine.putStream t id r) id) :=
          fun r => (valid.putStream id r located).abandon id
        split
        · exact (base _).cancelStream id _
        · split
          · exact (base _).emit _ _
          · split
            · exact base _
            · split
              · exact ((base _).cancelStream id _ _).emit _ _
              · exact (base _).cancelStream id _ _

theorem Rows.receiveStop {t : Connection} (valid : Rows b t) (id : Nat) (error : Error) :
    Rows b (Http3Engine.receiveStop c t id error) := by
  classical
  unfold Http3Engine.receiveStop
  split
  · exact valid
  · rename_i row found
    have located : t.streams id ≠ none := by simp [found]
    cases kind : row.kind
    case control | encoder | decoder => exact valid.connectionError _
    case «prefix» | pushPrefix | ignored => exact valid
    case request | push =>
      dsimp only
      let code := peerCode c row error
      let changed := Http3Engine.putStream t id
        { row with sendingOpen := false, peerAskedRejected := row.peerAskedRejected || code == .requestRejected }
      have sent : Rows b (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) :=
        (valid.putStream id _ located).emit _ _
      split
      · apply Rows.cancelStream
        simpa only [changed, code, kind] using sent
      · split
        · apply Rows.cancelStream
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply Rows.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

theorem Rows.receiveEncoder {t : Connection} (valid : Rows b t) (id : Nat) (i : EncoderInstr) :
    Rows b (Http3Engine.receiveEncoder c t id i) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid
  · split <;> exact valid

theorem Rows.receiveDecoder {t : Connection} (valid : Rows b t) (id : Nat) (i : DecoderInstr) :
    Rows b (Http3Engine.receiveDecoder t id i) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid
  · split <;> exact valid

theorem Rows.flushFeedback {t : Connection} (valid : Rows b t) :
    Rows b (Http3Engine.flushFeedback t) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split <;> exact valid
    · exact valid

theorem Rows.feedbackOne {t next : Connection} (valid : Rows b t) (instruction : DecoderInstr)
    (accepted : Http3Engine.feedbackOne t instruction = some next) : Rows b next := by
  unfold Http3Engine.feedbackOne at accepted
  cases opened : t.localDecoder with
  | none => simp [opened] at accepted
  | some id =>
    simp only [opened, bind, Option.bind_some] at accepted
    cases instruction
    case insertCountIncrement amount =>
      simp only at accepted
      split at accepted
      · cases accepted
      · cases accepted
        exact valid.trans ⟨fun _ h => h, fun h => h, fun h => h, fun h => by simp [Http3Engine.emit] at h⟩
    all_goals
      simp only [Option.bind] at accepted
      split at accepted
      · cases accepted
      · rename_i item found
        rcases item with ⟨owed, required⟩
        simp only at accepted
        split at accepted
        · cases accepted
        · cases accepted
          exact valid.trans ⟨fun _ h => h, fun h => h, fun h => h, fun h => by simp [Http3Engine.emit] at h⟩

theorem Rows.requestCritical {t : Connection} (valid : Rows b t) (kind : Critical) :
    Rows b (Http3Engine.requestCritical t kind) := valid

theorem Rows.requestStartup {t : Connection} (valid : Rows b t) :
    Rows b (Http3Engine.requestStartup t) := by
  unfold Http3Engine.requestStartup
  split
  · exact valid
  · split <;> exact valid

theorem Rows.startupFailed {t : Connection} (valid : Rows b t) (reason : Http3Stream.OpenFailure) :
    Rows b (Http3Engine.startupFailed t reason) := by
  cases reason <;> exact valid

theorem Rows.allocate {t : Connection} (valid : Rows b t) (direction : Http3Stream.Direction) :
    Rows b (Http3Engine.allocate t direction) := by
  cases direction <;> exact valid

theorem Rows.allocationComplete {t : Connection} (valid : Rows b t)
    (request : Http3Stream.OpenRequest) (id : Nat) :
    Rows b (Http3Engine.allocationComplete t request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact valid

theorem Rows.allocationFailed {t : Connection} (valid : Rows b t)
    (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    Rows b (Http3Engine.allocationFailed t request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact valid

theorem Rows.abandonAllocation {t : Connection} (valid : Rows b t)
    (direction : Http3Stream.Direction) (id : Nat) :
    Rows b (Http3Engine.abandonAllocation t direction id) := by
  cases direction <;> exact valid

theorem Rows.earlyOutcome {t : Connection} (valid : Rows b t) (accepted : Bool) :
    Rows b (Http3Engine.earlyOutcome c t accepted) := by
  unfold Http3Engine.earlyOutcome
  split
  · exact valid
  · split <;> exact valid

theorem Rows.providerClosed {t : Connection} (valid : Rows b t) (cause : Http3Stream.CloseCause) :
    Rows b (Http3Engine.providerClosed c t cause) := valid

theorem Rows.peerPrefix {t : Connection} (valid : Rows b t) (id kind : Nat) (stopUnknown : Bool) :
    Rows b (Http3Engine.peerPrefix c t id kind stopUnknown) := by
  classical
  unfold Http3Engine.peerPrefix
  split
  · exact valid
  · rename_i row found
    have located : t.streams id ≠ none := by simp [found]
    split
    · exact valid
    · split
      · split
        · exact valid
        · exact (show Rows b { t with peerControl := some id } from valid).putStream id _ located
      · split
        · exact valid
        · exact valid.putStream id _ located
      · split
        · exact valid
        · exact (show Rows b { t with peerEncoder := some id } from valid).putStream id _ located
      · split
        · exact valid
        · exact (show Rows b { t with peerDecoder := some id } from valid).putStream id _ located
      · exact (valid.putStream id _ located).emit _ _

theorem Rows.peerPushId {t : Connection} (valid : Rows b t) (id push : Nat) :
    Rows b (Http3Engine.peerPushId c t id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid
  · rename_i row found
    have located : t.streams id ≠ none := by simp [found]
    split
    · exact valid
    · split
      · exact valid
      · dsimp only
        split
        · exact valid
        · have stored : ∀ (p : Push) (r : Stream) (n : Nat),
              Rows b { Http3Engine.putStream (Http3Engine.putPush t push p) id r with pushCount := n } :=
            fun p r n => (valid.putPush push p).putStream id r located
          split
          · exact (stored _ _ _).cancelStream id .requestCancelled
          · exact stored _ _ _

theorem Rows.afterSendSection {t : Connection} (valid : Rows b t) (id : Nat) (sec : Section) :
    Rows b (Http3Engine.afterSendSection c t id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem Rows.sendHeaders {t next : Connection} (valid : Rows b t)
    {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : Http3Engine.sendHeaders c t id fields sec overrideLimit = some next) :
    Rows b next := by
  classical
  cases found : t.streams id with
  | none => simp [Http3Engine.sendHeaders, found] at admitted
  | some row =>
    have located : t.streams id ≠ none := by simp [found]
    simp only [Http3Engine.sendHeaders, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases phase : row.sending.phase with
      | initial =>
        simp only [phase] at admitted
        split at admitted
        · cases admitted
        · cases parsed : (values fields ":status").head?.bind decimal with
          | none => simp [parsed] at admitted
          | some status =>
            simp only [parsed, Option.bind_some] at admitted
            split at admitted
            · cases admitted
            · split at admitted
              · cases admitted
              · cases admitted
                exact ((valid.putStream id _ located).afterSendSection id sec).emit _ _
      | body =>
        simp only [phase] at admitted
        split at admitted
        · cases admitted
        · split at admitted
          · cases admitted
          · cases admitted
            exact ((valid.putStream id _ located).afterSendSection id sec).emit _ _
      | trailers | finished | abandoned => simp [phase] at admitted

theorem Rows.sendData {t next : Connection} (valid : Rows b t) {id : Nat} {bytes : Bytes}
    (admitted : Http3Engine.sendData c t id bytes = some next) : Rows b next := by
  classical
  unfold Http3Engine.sendData at admitted
  split at admitted
  · cases admitted
  · cases found : t.streams id with
    | none => simp [found] at admitted
    | some row =>
      simp only [found, Option.bind_eq_bind, Option.bind_some] at admitted
      split at admitted
      · cases admitted
      · split at admitted
        · cases admitted
        · cases admitted
          exact (valid.putStream id _ (by simp [found])).emit _ _

theorem Rows.finishSending {t next : Connection} (valid : Rows b t) {id : Nat} {expected : Bool}
    (admitted : Http3Engine.finishSending c t id expected = some next) : Rows b next := by
  classical
  cases found : t.streams id with
  | none => simp [Http3Engine.finishSending, found] at admitted
  | some row =>
    have located : t.streams id ≠ none := by simp [found]
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply Rows.emit
      split
      · split
        · exact valid.putStream id _ located
        · exact (valid.putStream id _ located).putPush _ _
      · exact valid.putStream id _ located

theorem Rows.sendPromise {t : Connection} (valid : Rows b t) (parent push : Nat)
    (fields : List FieldLine) (sec : Section) :
    Rows b (Http3Engine.sendPromise c t parent push fields sec) := by
  unfold Http3Engine.sendPromise
  exact (Rows.afterSendSection (show Rows b
    { Http3Engine.putPush t push { (t.pushes push).getD { firstSeen := t.now } with
        fields := some fields, usable := true } with
      pushCount := t.pushCount + if t.pushes push = none then 1 else 0 } from valid) parent sec).emit _ _

theorem Rows.increasePush {t : Connection} (valid : Rows b t) (push : Nat) :
    Rows b (Http3Engine.increasePush t push) := valid

theorem Rows.cancelPush {t : Connection} (valid : Rows b t) (push : Nat) :
    Rows b (Http3Engine.cancelPush c t push) := by
  unfold Http3Engine.cancelPush
  dsimp only
  split
  · exact valid
  · apply Rows.cancelStream
    exact valid

theorem Rows.sendGoaway {t : Connection} (valid : Rows b t) (bound : Nat) :
    Rows b (Http3Engine.sendGoaway c t bound) := by
  classical
  have announced : Rows b (Http3Engine.emitControl { t with sentGoaway := some bound } (.goaway bound)) :=
    Rows.emitControl (t := { t with sentGoaway := some bound }) valid _
  unfold Http3Engine.sendGoaway
  split
  · apply announced.fold
    intro next push holds
    split
    · exact holds.rejectPush push
    · exact holds
  · apply announced.fold
    intro next id holds
    split
    · split
      · exact holds.cancelStream id .requestRejected true
      · exact holds
    · exact holds

theorem Rows.stopReading {t next : Connection} (valid : Rows b t) {id : Nat}
    (admitted : Http3Engine.stopReading c t id = some next) : Rows b next := by
  cases found : t.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      exact ((valid.putStream id _ (by simp [found])).abandon id).emit _ _

theorem Rows.encodeInstruction {t : Connection} (valid : Rows b t) (instruction : EncoderInstr)
    (table : Table) : Rows b (Http3Engine.encodeInstruction t instruction table) := valid

theorem Rows.completeResponse {t next : Connection} (valid : Rows b t)
    {id : Nat} {fields : List FieldLine} {sec : Section} {body : Bytes}
    (accepted : Http3Engine.completeResponse c t id fields sec body = some next) : Rows b next := by
  unfold Http3Engine.completeResponse at accepted
  cases headers : Http3Engine.sendHeaders c t id fields sec true with
  | none => simp [headers] at accepted
  | some headerState =>
    have headerValid := valid.sendHeaders headers
    simp only [headers, Option.bind_eq_bind, Option.bind_some] at accepted
    cases found : headerState.streams id with
    | none => simp [found] at accepted
    | some row =>
      simp only [found, Option.bind_some] at accepted
      split at accepted
      · cases accepted
      · split at accepted
        · exact headerValid.finishSending accepted
        · cases data : Http3Engine.sendData c headerState id body with
          | none => simp [data] at accepted
          | some sent =>
            exact (headerValid.sendData data).finishSending
              (by simpa only [data, Option.bind_some] using accepted)

theorem Rows.closeNotifications {t : Connection} (valid : Rows b t) (before : Connection) :
    Rows b (Http3Engine.closeNotifications c before t) := by
  classical
  unfold Http3Engine.closeNotifications
  split
  · apply valid.fold
    intro next id good
    split
    · exact good
    · exact good.emit _ _
  · exact valid

theorem Rows.wireChoices {before result chosen : Connection} (valid : Rows b result)
    (choices : WireChoices before result chosen) : Rows b chosen := by
  rcases choices with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact valid

/-! ## Counting rows -/

/-- The trusted local API budget plus the three critical slots, and the
peer's bidirectional and unidirectional MAX_STREAMS credit. -/
def RowBudget (c : Config) (s : Connection) : Prop :=
  peerRowCount c s true ≤ c.maxBidirectional ∧ peerRowCount c s false ≤ c.maxUnidirectional ∧
  localRowSlots c s ≤ c.maximumLocalStreams + 3

def rowLimit (c : Config) : Nat := c.maxBidirectional + c.maxUnidirectional + c.maximumLocalStreams + 3

theorem countP_subset {xs ys : List Nat} (distinct : xs.Nodup) (subset : ∀ x ∈ xs, x ∈ ys)
    (p : Nat → Bool) : xs.countP p ≤ ys.countP p := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  apply (distinct.filter p).length_le_of_subset
  intro x member
  rw [List.mem_filter] at member ⊢
  exact ⟨subset x member.1, member.2⟩

theorem countP_subset_insert {xs ys : List Nat} {fresh : Nat} (distinct : xs.Nodup)
    (subset : ∀ x ∈ xs, x ∈ ys ∨ x = fresh) (p : Nat → Bool) :
    xs.countP p ≤ ys.countP p + if p fresh then 1 else 0 := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  split
  · rename_i chosen
    have bound := (distinct.filter p).length_le_of_subset (l₂ := fresh :: ys.filter p) (by
      intro x member
      rw [List.mem_filter] at member
      rcases subset x member.1 with old | rfl
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨old, member.2⟩)
      · exact List.mem_cons_self)
    simpa using bound
  · rename_i skipped
    have bound := (distinct.filter p).length_le_of_subset (l₂ := ys.filter p) (by
      intro x member
      rw [List.mem_filter] at member
      rcases subset x member.1 with old | rfl
      · exact List.mem_filter.mpr ⟨old, member.2⟩
      · exact absurd member.2 skipped)
    simpa using bound

theorem missing_le {b t : Connection} (control : t.localControl = none → b.localControl = none)
    (encoder : t.localEncoder = none → b.localEncoder = none)
    (decoder : t.localDecoder = none → b.localDecoder = none) :
    [t.localControl, t.localEncoder, t.localDecoder].countP Option.isNone ≤
      [b.localControl, b.localEncoder, b.localDecoder].countP Option.isNone := by
  cases hc : t.localControl <;> cases he : t.localEncoder <;> cases hd : t.localDecoder <;>
    simp_all [List.countP_cons] <;> split_ifs <;> simp_all

/-- No new row: every count carries over. -/
theorem RowBudget.transfer {s t : Connection} (budget : RowBudget c s) (before : EncodingState s)
    (after : EncodingState t) (rows : Rows s t) : RowBudget c t := by
  have subset : ∀ x ∈ t.streamIds, x ∈ s.streamIds := by
    intro x member
    obtain ⟨row, found⟩ := (after.streamCatalog x).1 member
    have present := rows.1 x (by simp [found])
    obtain ⟨old, located⟩ := Option.ne_none_iff_exists'.mp present
    exact (before.streamCatalog x).2 ⟨old, located⟩
  have counted := countP_subset after.streamDistinct subset
  have missing := missing_le rows.2.1 rows.2.2.1 rows.2.2.2
  refine ⟨(counted _).trans budget.1, (counted _).trans budget.2.1, ?_⟩
  unfold localRowSlots
  have := counted (localStreamId c)
  have := budget.2.2
  unfold localRowSlots at this
  omega

/-- One new row at `fresh`: each count grows by at most the row's own class. -/
theorem countP_insert {s t : Connection} (before : EncodingState s) (after : EncodingState t)
    (fresh : Nat) (rows : ∀ x, t.streams x ≠ none → s.streams x ≠ none ∨ x = fresh)
    (p : Nat → Bool) : t.streamIds.countP p ≤ s.streamIds.countP p + if p fresh then 1 else 0 := by
  apply countP_subset_insert after.streamDistinct
  intro x member
  obtain ⟨row, found⟩ := (after.streamCatalog x).1 member
  rcases rows x (by simp [found]) with present | same
  · obtain ⟨old, located⟩ := Option.ne_none_iff_exists'.mp present
    exact Or.inl ((before.streamCatalog x).2 ⟨old, located⟩)
  · exact Or.inr same

theorem putStream_insert {t : Connection} (id : Nat) (row : Stream) :
    ∀ x, (Http3Engine.putStream t id row).streams x ≠ none → t.streams x ≠ none ∨ x = id := by
  intro x present
  simp only [Http3Engine.putStream] at present
  split at present
  · exact Or.inr (by assumption)
  · exact Or.inl present

theorem insert_then {s t u : Connection} {fresh : Nat}
    (first : ∀ x, t.streams x ≠ none → s.streams x ≠ none ∨ x = fresh) (second : Rows t u) :
    ∀ x, u.streams x ≠ none → s.streams x ≠ none ∨ x = fresh :=
  fun x present => first x (second.1 x present)

theorem rows_le_limit {s : Connection} (budget : RowBudget c s) :
    s.streamIds.length ≤ rowLimit c := by
  have split : s.streamIds.length =
      s.streamIds.countP (localStreamId c) +
        s.streamIds.countP (fun id => !localStreamId c id && (decide (id % 4 < 2) == true)) +
        s.streamIds.countP (fun id => !localStreamId c id && (decide (id % 4 < 2) == false)) := by
    induction s.streamIds with
    | nil => rfl
    | cons id rest ih =>
      simp only [List.length_cons, List.countP_cons, ih]
      cases localStreamId c id <;> cases decide (id % 4 < 2) <;> simp <;> omega
  have bidi := budget.1
  have uni := budget.2.1
  have local' := budget.2.2
  unfold peerRowCount at bidi uni
  unfold localRowSlots at local'
  unfold rowLimit
  omega

end Http3Engine.RowCount

#print axioms Http3Engine.RowCount.Rows.receiveFrame
#print axioms Http3Engine.RowCount.Rows.controlFrame
#print axioms Http3Engine.RowCount.RowBudget.transfer
#print axioms Http3Engine.RowCount.rows_le_limit
