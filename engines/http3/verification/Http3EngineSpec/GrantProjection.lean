import Http3EngineSpec.PromiseContinuityRun

namespace Http3Engine.Refinement

/-- Local grants, sent GOAWAY, and the encoder table share the same stuttering paths.
Only explicit grant/retirement operations, encoder instructions, or a new
connection epoch change these retained components. -/
def localStateView (state : Connection) : ((Option Nat × List Nat) × Option Nat) × Table :=
  (((state.sentMaximumPush, state.pushPermissions), state.sentGoaway), state.qpack.encoding)

abbrev grantView := localStateView

theorem discarded_grant_view {before after : Connection} (same : grantView after = grantView before)
    (push : Nat) : DiscardedPush after push ↔ DiscardedPush before push := by
  have maximum := congrArg (fun view => view.1.1.1) same
  have permissions := congrArg (fun view => view.1.1.2) same
  simp only [grantView, localStateView] at maximum permissions
  simp only [DiscardedPush, grantedPushes, maximum, permissions]

theorem encoder_local_state {before after : Connection} (same : localStateView after = localStateView before) :
    after.qpack.encoding = before.qpack.encoding := congrArg Prod.snd same

theorem sent_goaway_local_state {before after : Connection} (same : localStateView after = localStateView before) :
    after.sentGoaway = before.sentGoaway := congrArg (fun view => view.1.2) same

@[simp] theorem grants_put_stream (state : Connection) (id : Nat) (row : Stream) :
    grantView (Http3Engine.putStream state id row) = grantView state := rfl

@[simp] theorem grants_put_push (state : Connection) (push : Nat) (promise : Push) :
    grantView (Http3Engine.putPush state push promise) = grantView state := rfl

@[simp] theorem grants_emit (state : Connection) (lower : List Lower) (upper : List Upper) :
    grantView (Http3Engine.emit state lower upper) = grantView state := rfl

@[simp] theorem grants_connection_error (state : Connection) (error : Error) :
    grantView (Http3Engine.connectionError state error) = grantView state := rfl

@[simp] theorem grants_emit_control (state : Connection) (frame : Frame) :
    grantView (Http3Engine.emitControl state frame) = grantView state := by
  unfold Http3Engine.emitControl
  split <;> rfl

@[simp] theorem grants_abandon (c : Config) (state : Connection) (id : Nat) :
    grantView (Http3Engine.abandon c state id) = grantView state := by
  unfold Http3Engine.abandon
  repeat' split
  all_goals rfl

@[simp] theorem grants_cancel_stream (c : Config) (state : Connection) (id : Nat)
    (error : Error) (known : Bool) :
    grantView (Http3Engine.cancelStream c state id error known) = grantView state := by
  unfold Http3Engine.cancelStream
  split
  · rfl
  · dsimp only
    rw [grants_emit]
    repeat' split
    all_goals simp only [grants_put_push, grants_abandon, grants_put_stream]

@[simp] theorem grants_fault_result (c : Config) (state : Connection) (id : Nat)
    (fault : Fault) (escalate : Bool) :
    grantView (Http3Engine.faultResult c state id fault escalate) = grantView state := by
  unfold Http3Engine.faultResult
  split <;> simp only [grants_connection_error, grants_cancel_stream]

theorem grants_fold (state : Connection) (ids : List Nat) (step : Connection → Nat → Connection)
    (same : ∀ next id, grantView (step next id) = grantView next) :
    grantView (ids.foldl step state) = grantView state := by
  induction ids generalizing state with
  | nil => rfl
  | cons id rest ih => exact (ih (step state id)).trans (same state id)

@[simp] theorem grants_promise_fields (c : Config) (state : Connection) (parent push : Nat)
    (raw : List FieldLine) (repair : Bool) :
    grantView (Http3Engine.promiseFields c state parent push raw repair) = grantView state := by
  unfold Http3Engine.promiseFields
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  repeat' first
    | rfl
    | simp only [grants_emit]
    | simp only [grants_emit_control]
    | simp only [grants_cancel_stream]
    | split

@[simp] theorem grants_peer_push_id (c : Config) (state : Connection) (id push : Nat) :
    grantView (Http3Engine.peerPushId c state id push) = grantView state := by
  unfold Http3Engine.peerPushId
  repeat' first
    | rfl
    | simp only [grants_cancel_stream]
    | split

@[simp] theorem grants_oversized_headers (c : Config) (state : Connection) (id : Nat) (row : Stream) :
    grantView (Http3Engine.oversizedHeaders c state id row) = grantView state := by
  unfold Http3Engine.oversizedHeaders
  split <;> simp only [grants_cancel_stream, grants_emit, grants_abandon, grants_put_stream]

@[simp] theorem grants_message_data (c : Config) (state : Connection) (id : Nat) (row : Stream) (bytes : Bytes) :
    grantView (Http3Engine.messageData c state id row bytes) = grantView state := by
  unfold Http3Engine.messageData
  repeat' first
    | rfl
    | simp only [grants_cancel_stream]
    | split

@[simp] theorem grants_message_headers (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (raw : List FieldLine) (repair : Bool) :
    grantView (Http3Engine.messageHeaders c state id row raw repair) = grantView state := by
  unfold Http3Engine.messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  repeat' first
    | rfl
    | simp only [grants_oversized_headers, grants_cancel_stream]
    | split

@[simp] theorem grants_decode_frame_section (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (frame : Frame) (sec : Section) (excess repair : Bool) :
    grantView (Http3Engine.decodeFrameSection c state id row frame sec excess repair) = grantView state := by
  unfold Http3Engine.decodeFrameSection
  repeat' first
    | rfl
    | simp only [grants_oversized_headers]
    | simp only [grants_promise_fields]
    | simp only [grants_message_headers]
    | split

@[simp] theorem grants_process_finish (c : Config) (state : Connection) (id : Nat) (row : Stream) :
    grantView (Http3Engine.processFinish c state id row) = grantView state := by
  unfold Http3Engine.processFinish
  repeat' first
    | rfl
    | simp only [grants_cancel_stream]
    | simp only [grants_emit]
    | split

#print axioms grants_cancel_stream
#print axioms grants_promise_fields
#print axioms grants_message_headers
#print axioms grants_decode_frame_section
#print axioms grants_process_finish

end Http3Engine.Refinement
