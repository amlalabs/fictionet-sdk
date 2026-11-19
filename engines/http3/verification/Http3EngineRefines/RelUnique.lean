import Http3EngineRefines.Model

/-! # The engine fixes the spec state

`core_unique` and `rel_unique`: two spec connections related to one translated engine, with
the same negotiated facts, are equal. Every field of `Http3Engine.Connection`
is a function of the engine's fields: the queues, the rows, the pushes and
the owed feedback through the uniqueness of what a deque or a table holds,
and the fields no event of this engine changes yet through `Unfilled`. -/

open Aeneas Aeneas.Std Result

namespace Http3EngineRefines

theorem core_unique {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {a a' : Http3Engine.Connection} (h : Core c s a) (h' : Core c s a')
    (n : a.negotiated = a'.negotiated) : a = a' := by
  -- the rows
  obtain ⟨rs, hrs, _, hids, hst⟩ := h.rowsHeld
  obtain ⟨rs', hrs', _, hids', hst'⟩ := h'.rowsHeld
  have er := Http3Rows.holds_unique s.rows rs rs' hrs hrs'
  subst er
  have eIds : a.streamIds = a'.streamIds := by rw [hids, hids']
  have eStreams : a.streams = a'.streams := funext fun id => by rw [hst, hst']
  -- the pushes
  obtain ⟨ps, hps, _, pids, pst⟩ := h.pushesHeld
  obtain ⟨ps', hps', _, pids', pst'⟩ := h'.pushesHeld
  have ep := Http3Rows.holds_unique s.pushes ps ps' hps hps'
  subst ep
  have ePushIds : a.pushIds = a'.pushIds := by rw [pids, pids']
  have ePushes : a.pushes = a'.pushes := funext fun id => by rw [pst, pst']
  have eMax : a.sentMaximumPush = a'.sentMaximumPush := by rw [h.sentMaximumPush, h'.sentMaximumPush]
  have ePerm : a.pushPermissions = a'.pushPermissions := by
    rw [h.pushPermissions, h'.pushPermissions]
    unfold Http3Engine.grantedPushes
    rw [eMax]
  -- the queues and the owed feedback
  obtain ⟨xs, hxs, hxa⟩ := h.lowerHeld
  obtain ⟨xs', hxs', hxa'⟩ := h'.lowerHeld
  have ex := DequeProofs.holds_unique s.lower xs xs' hxs hxs'
  subst ex
  have eLower : a.lower = a'.lower := by rw [hxa, hxa']
  obtain ⟨ys, hys, hya⟩ := h.upperHeld
  obtain ⟨ys', hys', hya'⟩ := h'.upperHeld
  have ey := DequeProofs.holds_unique s.upper ys ys' hys hys'
  subst ey
  have eUpper : a.upper = a'.upper := by rw [hya, hya']
  obtain ⟨fs, hfs, hfa⟩ := h.feedbackHeld
  obtain ⟨fs', hfs', hfa'⟩ := h'.feedbackHeld
  have ef := DequeProofs.holds_unique s.feedback fs fs' hfs hfs'
  subst ef
  have eQpack : a.qpack = a'.qpack := by
    rw [h.unfilled.qpack, h'.unfilled.qpack, hfa, hfa', h.insertCount, h'.insertCount, h.decoderCapacity,
      h'.decoderCapacity, h.encoderCapacity, h'.encoderCapacity]
  -- the fields related one to one
  have eEpoch : a.epoch = a'.epoch := by rw [h.epoch, h'.epoch]
  have eOpening : a.opening = a'.opening := by rw [h.opening, h'.opening]
  have eAppBidi : a.applicationBidi = a'.applicationBidi := by rw [h.applicationBidi, h'.applicationBidi]
  have eAppUni : a.applicationUni = a'.applicationUni := by rw [h.applicationUni, h'.applicationUni]
  have eAvBidi : a.availableBidi = a'.availableBidi := by rw [h.availableBidi, h'.availableBidi]
  have eAvUni : a.availableUni = a'.availableUni := by rw [h.availableUni, h'.availableUni]
  have eTicket : a.nextOpenTicket = a'.nextOpenTicket := by rw [h.ticket, h'.ticket]
  have ePeerSettings : a.peerSettings = a'.peerSettings := by rw [h.peerSettings, h'.peerSettings]
  have eReceived : a.settingsReceived = a'.settingsReceived := by
    rw [h.settingsReceived, h'.settingsReceived]
  have eLC : a.localControl = a'.localControl := by rw [h.localControl, h'.localControl]
  have eLE : a.localEncoder = a'.localEncoder := by rw [h.localEncoder, h'.localEncoder]
  have eLD : a.localDecoder = a'.localDecoder := by rw [h.localDecoder, h'.localDecoder]
  have ePC : a.peerControl = a'.peerControl := by rw [h.peerControl, h'.peerControl]
  have ePE : a.peerEncoder = a'.peerEncoder := by rw [h.peerEncoder, h'.peerEncoder]
  have ePD : a.peerDecoder = a'.peerDecoder := by rw [h.peerDecoder, h'.peerDecoder]
  have eSG : a.sentGoaway = a'.sentGoaway := by rw [h.sentGoaway, h'.sentGoaway]
  have eFloor : a.goawayFloor = a'.goawayFloor := by rw [h.unfilled.goawayFloor, h'.unfilled.goawayFloor]
  have ePG : a.peerGoaway = a'.peerGoaway := by rw [h.peerGoaway, h'.peerGoaway]
  have eEarly : a.earlyPending = a'.earlyPending := by rw [h.early, h'.early]
  have eRestart : a.restartPending = a'.restartPending := by rw [h.restart, h'.restart]
  have eDeferred : a.deferredControl = a'.deferredControl := by
    rw [h.unfilled.deferred, h'.unfilled.deferred]
  have eOrigin : a.originUsable = a'.originUsable := by rw [h.originUsable, h'.originUsable]
  have ePMax : a.peerMaximumPush = a'.peerMaximumPush := by rw [h.peerMaximumPush, h'.peerMaximumPush]
  have eNow : a.now = a'.now := by rw [h.now, h'.now]
  have eLast : a.lastActivity = a'.lastActivity := by rw [h.lastActivity, h'.lastActivity]
  have eUnknown : a.unknownBytes = a'.unknownBytes := by rw [h.unknownBytes, h'.unknownBytes]
  have eCount : a.pushCount = a'.pushCount := by rw [h.unfilled.pushCount, h'.unfilled.pushCount]
  have eClosed : a.closed = a'.closed := by rw [h.closed, h'.closed]
  cases a
  cases a'
  simp only [Http3Engine.Connection.mk.injEq]
  exact ⟨n, eEpoch, eOpening, eAppBidi, eAppUni, eAvBidi, eAvUni, eTicket, eIds, ePushIds, ePerm, eStreams,
    ePushes, ePeerSettings, eReceived, eLC, eLE, eLD, ePC, ePE, ePD, eSG, eFloor, ePG, eEarly, eRestart,
    eDeferred, eOrigin, eMax, ePMax, eQpack, eNow, eLast, eUnknown, eCount, eClosed, eLower, eUpper⟩

/-- The brief's full-state check, over `Rel`. -/
theorem rel_unique {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {a a' : Http3Engine.Connection} (h : Rel c s a) (h' : Rel c s a')
    (n : a.negotiated = a'.negotiated) : a = a' :=
  core_unique h.toCore h'.toCore n

#print axioms core_unique
#print axioms rel_unique

end Http3EngineRefines
