import Http2EngineSpec.Capped

/-!
# The kernel commutes with the cap

Every kernel function of `Http2EngineSpec.lean` (namespace `Http2Spec`),
run on a connection whose kept content-lengths are capped (`capConn`),
gives the capped result of the same function run on the uncapped
connection, keeping lengths exactly (`keep := id`). Functions that read a
kept length take `Below c` (the counters of every record are below 2^64)
and, for a message, `Room64 c d id m` (its content stays below 2^64 on its
stream's count). See `Http2EngineSpec/Capped.lean` for the setting.
-/

namespace Http2Spec.Capped

open Http2Spec

/-- What a kernel input needs: a frame's content stays below 2^64. -/
def InputRoom (c : Connection) : Input → Prop
  | .frame d id m => Room64 c d id m
  | _ => True

/-! ## Readers -/

@[simp] theorem seen_capConn (c : Connection) (id : Nat) : Seen (capConn c) id = Seen c id := by
  simp only [Seen, capConn_streams, capRec_peerSaw, capRec_state, capRec_closedAt,
    capConn_settingsAcked]

@[simp] theorem racing_capConn (c : Connection) (id : Nat) :
    Racing (capConn c) id = Racing c id := by
  simp only [Racing, capConn_streams, capRec_racing, seen_capConn]

@[simp] theorem closedPermitted_capConn (c : Connection) (id : Nat) (m : Message)
    (p : ClosedPolicy) : ClosedPermitted (capConn c) id m p = ClosedPermitted c id m p := by
  cases p <;> simp only [ClosedPermitted, racing_capConn, seen_capConn, capConn_streams,
    capRec_resetAt, capConn_rtt, capConn_now]
  rfl

@[simp] theorem closedDefault_capConn (c : Connection) (id : Nat) (m : Message) :
    ClosedDefault (capConn c) id m = ClosedDefault c id m := by
  simp only [ClosedDefault, closedPermitted_capConn]

@[simp] theorem ignored_capConn (c : Connection) (d : Direction) (id : Nat) (m : Message) :
    Ignored (capConn c) d id m = Ignored c d id m := by
  simp only [Ignored, capConn_goawaySent, local_capConn]

@[simp] theorem quiet_capConn (c : Connection) : Quiet (capConn c) = Quiet c := by
  simp only [Quiet, capConn_keys, capConn_localHigh, capConn_remoteHigh, lookup_capConn,
    capRec_state]

@[simp] theorem goawayAllowedCheck_capConn (c : Connection) (last : Nat) :
    goawayAllowedCheck (capConn c) last = goawayAllowedCheck c last := by
  unfold goawayAllowedCheck
  simp only [capConn_goawaySent, local_capConn]
  rw [show (capConn c).streams = capStreams c.streams from rfl]
  rw [capStreams_every _ _ _ (by intro id s; rfl)]
  rfl

@[simp] theorem abandoned_capConn (c : Connection) (last id : Nat) :
    Abandoned (capConn c) last id = Abandoned c last id := by
  simp only [Abandoned, local_capConn, lookup_capConn, capRec_state]

@[simp] theorem windowsFitCheck_capConn (c : Connection) (pending : List Settings) :
    windowsFitCheck (capConn c) pending = windowsFitCheck c pending := by
  unfold windowsFitCheck
  simp only [capConn_localSettings]
  rw [show (capConn c).streams = capStreams c.streams from rfl]
  rw [capStreams_every _ _ _ (by intro id s; rfl)]
  rfl

@[simp] theorem settingsAllowedCheck_capConn (c : Connection) (new : Nat) :
    settingsAllowedCheck (capConn c) new = settingsAllowedCheck c new := by
  unfold settingsAllowedCheck
  simp only [capConn_peerSettings]
  rw [show (capConn c).streams = capStreams c.streams from rfl]
  rw [capStreams_every _ _ _ (by intro id s; rfl)]
  rfl

@[simp] theorem snapshotCompatible_capConn (c : Connection) (v : Settings) :
    SnapshotCompatible (capConn c) v = SnapshotCompatible c v := by
  rfl

/-! ## Transformers that keep no length -/

theorem debitConnection_capConn (c : Connection) (d : Direction) (m : Message) :
    DebitConnection (capConn c) d m = capConn (DebitConnection c d m) := by
  cases m <;> simp only [DebitConnection]
  split <;> rfl

theorem discardData_capConn (c : Connection) (m : Message) :
    DiscardData (capConn c) m = capConn (DiscardData c m) := by
  cases m <;> rfl

theorem settingsWindow_capConn (c : Connection) (new : Nat) :
    SettingsWindow (capConn c) new = capConn (SettingsWindow c new) := by
  unfold SettingsWindow capConn
  congr 1
  apply capStreams_change
  intro id s
  simp only [capRec_state]
  split <;> simp_all only [] <;> rfl

theorem applySetting_capConn (c : Connection) (x : Setting) :
    ApplySetting (capConn c) x = (ApplySetting c x).map capConn := by
  cases x <;> simp only [ApplySetting, settingsAllowedCheck_capConn,
    settingsWindow_capConn]
  all_goals first | rfl | (split <;> simp_all)

theorem applySettings_capConn (c : Connection) (xs : List Setting) :
    ApplySettings (capConn c) xs = (ApplySettings c xs).map capConn := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    simp only [ApplySettings, applySetting_capConn]
    cases h : ApplySetting c x with
    | error e => rfl
    | ok c' => exact ih c'

theorem receiveSettings_capConn (c : Connection) (entries : List Setting) :
    ReceiveSettings (capConn c) entries = capOut (ReceiveSettings c entries) := by
  unfold ReceiveSettings
  rw [applySettings_capConn]
  cases h : ApplySettings c entries with
  | error e => exact fail_capConn c e
  | ok c' => rfl

theorem localWindow_capConn (c : Connection) (delta : Int) :
    LocalWindow (capConn c) delta = capConn (LocalWindow c delta) := by
  unfold LocalWindow capConn
  congr 1
  apply capStreams_change
  intro id s
  simp only [capRec_state]
  split <;> simp_all only [] <;> rfl

theorem receiveAck_capConn (c : Connection) :
    ReceiveAck (capConn c) = capOut (ReceiveAck c) := by
  cases h : c.unacked with
  | nil => simp only [ReceiveAck, capConn_unacked, h, capOut_mk]
  | cons v rest =>
    have hw := localWindow_capConn
      { c with localSettings := v, unacked := rest,
        settingsSentAt := c.settingsSentAt.drop 1,
        unackedEntries := c.unackedEntries.drop 1, settingsAcked := c.settingsAcked + 1 }
      ((v.initialWindowSize : Int) - c.localSettings.initialWindowSize)
    cases waiting : c.waiting <;>
      simp only [ReceiveAck, capConn_unacked, h, capConn_waiting, waiting]
    all_goals simp only [capOut_mk]
    all_goals congr 1
    all_goals first | exact hw | (cases hw; rfl)

set_option maxHeartbeats 800000 in
theorem acceptFrame_capConn (c : Connection) (d : Direction) (id : Nat) (m : Message) :
    AcceptFrame (capConn c) d id m = capOut (AcceptFrame c d id m) := by
  cases m <;> unfold AcceptFrame
  all_goals dsimp only [Id.run, Bind.bind, Pure.pure]
  all_goals simp only [lookup_capConn, capConn_keys, capConn_streams, capRec_state, capRec_recvPhase,
    capRec_sendPhase, capRec_sendWindow, capRec_recvWindow, capRec_closedAt, capRec_passed,
    capConn_localHigh, capConn_remoteHigh, capConn_sendWindow, capConn_recvWindow, capConn_owed,
    capConn_role, capConn_peerSettings, capConn_localSettings, capConn_pings, capConn_pingClosed,
    closeMark_capConn, reset_capConn, debitConnection_capConn, discardData_capConn,
    receiveGoaway_capConn, receiveSettings_capConn, receiveAck_capConn,
    capConn_put, capConn_establish]
  all_goals repeat first | rfl | (split <;> try simp_all only [])

theorem closed_capConn (ch : Choice) (c : Connection) (id : Nat) (m : Message) :
    Closed ch (capConn c) id m = capOut (Closed ch c id m) := by
  unfold Closed
  simp only [closedPermitted_capConn, closedDefault_capConn]
  split <;> simp only [acceptFrame_capConn, fail_capConn, debitConnection_capConn,
    discardData_capConn, lookup_capConn, capConn_now, capOut_mk, capConn_put]
  rfl

theorem shutdown_capConn (c : Connection) (last : Nat) :
    Shutdown (capConn c) last = capOut (Shutdown c last) := by
  have hab : Abandoned (capConn c) last = Abandoned c last := funext (abandoned_capConn c last)
  have hch : (capStreams c.streams).change (fun id stream =>
        if Abandoned c last id then Refused (capRec (Lookup c id)) (CloseMark c) else stream) =
      capStreams (c.streams.change (fun id stream =>
        if Abandoned c last id then Refused (Lookup c id) (CloseMark c) else stream)) :=
    capStreams_change _ _ _ (by intro id s; split <;> rfl)
  unfold Shutdown
  simp only [capConn_keys, capConn_remoteHigh, hab, abandoned_capConn, lookup_capConn,
    undelivered_capRec, closeMark_capConn, capConn_firstGoawayAt, capConn_now, capConn_owed]
  rw [show (capConn c).streams = capStreams c.streams from rfl, hch]
  rfl

theorem transportLost_capConn (c : Connection) :
    TransportLost (capConn c) = capOut (TransportLost c) := by
  let affected := (c.streams.keys (max c.localHigh c.remoteHigh)).filter
    fun id => Active (Lookup c id).state && (Lookup c id).recvPhase != .ended
  have hch : (capStreams c.streams).change (fun id stream =>
        if id ∈ affected then Refused (capRec (Lookup c id)) (CloseMark c)
        else if Active (Lookup c id).state then
          { capRec (Lookup c id) with state := .closed, sendPhase := .ended, closedAt := CloseMark c }
        else stream) =
      capStreams (c.streams.change (fun id stream =>
        if id ∈ affected then Refused (Lookup c id) (CloseMark c)
        else if Active (Lookup c id).state then
          { Lookup c id with state := .closed, sendPhase := .ended, closedAt := CloseMark c }
        else stream)) :=
    capStreams_change _ _ _ (by intro id s; split <;> first | rfl | (split <;> rfl))
  unfold TransportLost
  simp only [capConn_keys, capConn_localHigh, capConn_remoteHigh, lookup_capConn,
    capRec_state, capRec_recvPhase, capRec_tunnel, capConn_role, closeMark_capConn]
  rw [show (capConn c).streams = capStreams c.streams from rfl, hch]
  rfl

/-! ## Transformers that read a kept length -/

theorem handleFrame_capConn (ch : Choice) (c : Connection) (d : Direction) (id : Nat)
    (m : Message) (below : Below c) (room : Room64 c d id m) :
    HandleFrame ch (capConn c) d id m = capOut (HandleFrame ch c d id m) := by
  unfold HandleFrame
  simp only [capConn_recvWindow, ignored_capConn, frameError_capConn c d id m below room,
    lookup_capConn, capRec_state, closed_capConn, acceptFrame_capConn, fail_capConn,
    debitConnection_capConn, discardData_capConn, reset_capConn, capOut]
  repeat first | rfl | (split <;> simp_all only [])

theorem protocolFault_capConn (ch : Choice) (c : Connection) (id : Nat) (e : Bool)
    (below : Below c) :
    ProtocolFault ch (capConn c) id e = capOut (ProtocolFault ch c id e) := by
  unfold ProtocolFault
  simp only [lookup_capConn, capRec_state, closed_capConn, fail_capConn, capConn_peerSettings,
    capConn_localSettings, capConn_establish, reset_capConn, capOut]
  repeat first | rfl | (split <;> simp_all only [])

theorem malformedHeaders_capConn (ch : Choice) (c : Connection) (id : Nat) (e : Bool)
    (below : Below c) :
    MalformedHeaders ch (capConn c) id e = capOut (MalformedHeaders ch c id e) := by
  unfold MalformedHeaders
  simp only [ignored_capConn, frameError_capConn c .receive id (.headers e) below trivial,
    handleFrame_capConn ch c .receive id (.headers e) below trivial,
    protocolFault_capConn ch c id e below]
  split <;> first | rfl | (split <;> rfl)

theorem malformedPromise_capConn (ch : Choice) (c : Connection) (id promised : Nat)
    (below : Below c) :
    MalformedPromise ch (capConn c) id promised = capOut (MalformedPromise ch c id promised) := by
  unfold MalformedPromise
  rw [handleFrame_capConn ch c .receive id (.pushPromise promised) below trivial]
  simp only [capOut, capConn_failure, capConn_streams, capRec_state, fail_capConn, reset_capConn]
  repeat first | rfl | (split <;> simp_all only [])

theorem informational_capConn (ch : Choice) (c : Connection) (id : Nat) (e : Bool)
    (status : Nat) (below : Below c) :
    Informational ch (capConn c) id e status = capOut (Informational ch c id e status) := by
  unfold Informational
  simp only [lookup_capConn, capRec_state, capRec_recvPhase, ignored_capConn, capConn_role,
    malformedHeaders_capConn ch c id e below,
    frameError_capConn c .receive id (.headers false) below trivial,
    handleFrame_capConn ch c .receive id (.headers false) below trivial,
    closed_capConn, capOut_mk, capConn_put]
  repeat first | rfl | (split <;> simp_all only [])

theorem sizeError_capConn (ch : Choice) (c : Connection) (id : Nat) (f : SizeFault)
    (below : Below c) :
    SizeError ch (capConn c) id f = capOut (SizeError ch c id f) := by
  unfold SizeError
  simp only [lookup_capConn, capRec_state, capRec_resetAt, capConn_recvWindow, capConn_now,
    capConn_rtt, ignored_capConn, racing_capConn, debitConnection_capConn, discardData_capConn,
    fail_capConn, reset_capConn, capOut_mk, capConn_put]
  repeat first | rfl | (split <;> simp_all only [])

/-! ## The three places that keep a length, and their callers

The capped side keeps `capLength n`, the exact side keeps `n`; `capRec`
of the exact record is the capped one. -/

theorem sized_capConn (ch : Choice) (c : Connection) (id : Nat) (e : Bool) (n : Nat)
    (below : Below c) :
    Sized ch (capConn c) id e n = capOut (Sized ch c id e n id) := by
  unfold Sized
  simp only [lookup_capConn, capRec_state, capRec_recvPhase,
    handleFrame_capConn ch c .receive id (.headers e) below trivial,
    malformedHeaders_capConn ch c id e below]
  generalize HandleFrame ch c .receive id (.headers e) = result
  rcases result with ⟨o, c'⟩
  simp only [capOut_mk, lookup_capConn, capRec_state, capConn_failure, capConn_put]
  repeat first | rfl | (split <;> try simp_all only [])

theorem semanticHeaders_capConn (ch : Choice) (c : Connection) (id : Nat) (last : Bool)
    (f : Fields) (below : Below c) :
    SemanticHeaders ch (capConn c) id last f = capOut (SemanticHeaders ch c id last f id) := by
  cases f <;> unfold SemanticHeaders
  all_goals simp only [lookup_capConn, capRec_recvPhase, capRec_state, capRec_connectRequested,
    capRec_headRequested, capConn_role, ignored_capConn,
    malformedHeaders_capConn ch c id last below,
    informational_capConn ch c id last _ below,
    handleFrame_capConn ch c .receive id (.headers last) below trivial,
    sized_capConn ch c id last _ below, capOut, capConn_failure, lookup_capConn,
    capRec_failed, capRec_state, capConn_put]
  all_goals repeat first | rfl | (split <;> try simp_all only [])

theorem sendHeaders_capConn (c : Connection) (id : Nat) (last : Bool) (f : Fields)
    (below : Below c) :
    SendHeaders (capConn c) id last f = capOut (SendHeaders c id last f id) := by
  cases f <;> unfold SendHeaders
  all_goals simp only [lookup_capConn, capRec_state, capRec_sendPhase, capRec_connectRequested,
    capRec_headRequested, capRec_connectReady, capConn_role,
    handleFrame_capConn {} c .send id (.headers last) below trivial,
    handleFrame_capConn {} c .send id (.interim _) below trivial,
    capOut, lookup_capConn, capConn_put]
  all_goals repeat first | rfl | (split <;> try simp_all only [])

theorem complete_capConn (ch : Choice) (c : Connection) (id : Nat) (b : Block) (f : Fields)
    (below : Below c) :
    Complete ch (capConn c) id b f = capOut (Complete ch c id b f id) := by
  cases b <;> cases f <;> unfold Complete
  all_goals simp only [handleFrame_capConn ch c .receive id _ below trivial,
    sized_capConn ch c id _ _ below, informational_capConn ch c id _ _ below,
    malformedHeaders_capConn ch c id _ below, malformedPromise_capConn ch c id _ below,
    semanticHeaders_capConn ch c id _ _ below, capOut, capConn_failure, capConn_streams,
    capConn_put]
  all_goals repeat first | rfl | (split <;> try simp_all only [])

theorem assemble_capConn (ch : Choice) (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (below : Below c) (room : Room64 c d id m) :
    Assemble ch (capConn c) d id m = capOut (Assemble ch c d id m id) := by
  have hc (b : Block) (f : Fields) :
      Complete ch { capConn c with block := none } id b f =
        capOut (Complete ch { c with block := none } id b f id) :=
    complete_capConn ch { c with block := none } id b f below
  cases d
  · simpa only [Assemble, show (Direction.send == Direction.send) = true from rfl,
      ite_true] using handleFrame_capConn {} c .send id m below room
  · unfold Assemble
    simp only [show (Direction.receive == Direction.send) = false from rfl, Bool.false_eq_true,
      ite_false, capConn_block, lookup_capConn, capRec_tunnel, capRec_state, fail_capConn,
      reset_capConn, informational_capConn ch c id false _ below,
      handleFrame_capConn ch c .receive id m below room, complete_capConn ch c id _ _ below, hc]
    cases hb : c.block <;> cases m
    all_goals repeat first | rfl | (split <;> try simp_all only [])

/-- The kernel step: the capped spec's `Advance` is the exact one read
through the cap, while the counters stay below 2^64. -/
theorem advance_capConn (ch : Choice) (c : Connection) (i : Input)
    (below : Below c) (room : InputRoom c i) :
    Advance ch (capConn c) i = capOut (Advance ch c i id) := by
  have ha (d : Direction) (sid : Nat) (m : Message) (hm : Room64 c d sid m) :
      Assemble ch { capConn c with prefaceReceived := true } d sid m =
        capOut (Assemble ch { c with prefaceReceived := true } d sid m id) :=
    assemble_capConn ch { c with prefaceReceived := true } d sid m below hm
  cases i <;> unfold Advance
  all_goals simp only [capConn_failure, capConn_transportClosed, capConn_prefaceReceived,
    capConn_block, capConn_unacked, capConn_waiting, capConn_unackedEntries, capConn_role,
    capConn_owed, capConn_goawaySent, capConn_goawayReceived, capConn_now,
    capConn_settingsSentAt, capConn_rtt, capConn_settingsDelay, lastProcessed_capConn,
    quiet_capConn, goawayAllowedCheck_capConn, snapshotCompatible_capConn, windowsFitCheck_capConn,
    lookup_capConn, capRec_failed, capRec_delivered, capRec_received, capRec_tunnel,
    capRec_endDelivered, capRec_recvPhase, capRec_closedDelivered, capRec_state,
    capRec_connectRequested, fail_capConn, shutdown_capConn, transportLost_capConn,
    reset_capConn, capOut_mk, capConn_put]
  all_goals try simp only [sizeError_capConn ch c _ _ below, sendHeaders_capConn c _ _ _ below]
  all_goals try simp only [assemble_capConn ch c _ _ _ below room, ha _ _ _ room]
  all_goals repeat first | rfl | (split <;> try simp_all only [])

end Http2Spec.Capped
