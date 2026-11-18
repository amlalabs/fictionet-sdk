import Http3EngineSpec

/-!
HTTP/3 row retirement leaves owned output values intact. Unlike HTTP/2, HTTP/3
does not parse late frames on a forgotten transport stream: QUIC's closed
stream state and monotone identities own that duty (RFC 9000 sections 2 and 3).
Push IDs are separate HTTP identities. The complement of live/unused push
permissions keeps their consumed status after the row leaves (RFC 9114
sections 6.2.2 and 7.2.5).

QPACK entries retire through capacity-driven eviction, as proved in
DecodingTable.lean and the run invariant in Memory.lean. They do not need a
stream-close handshake or a separate lifetime table.
-/

namespace Http3Engine

/-- The provider may forget an HTTP row after both halves terminate without
losing the queued RESET, STOP_SENDING, completion or cancellation values. -/
theorem retireStream_keeps_notifications (s : Connection) (id : Nat) :
    (retireStream s id).lower = s.lower ∧ (retireStream s id).upper = s.upper :=
  retireStream_outputs s id

/-- Completion can still be queued when a consumed push retires. -/
theorem consumed_push_ready {c : Config} {s : Connection} {push id : Nat} {p : Push}
    (client : c.role = .client) (found : s.pushes push = some p)
    (delivered : p.delivered = true) (stream : p.stream = some id)
    (retired : s.streams id = none) (member : push ∈ s.pushIds) :
    PushRetirable c s push := by
  refine ⟨p, found, ?_, member⟩
  simp only [client, ite_true]
  exact ⟨delivered, id, stream, retired⟩

theorem retirePush_keeps_notifications (s : Connection) (push : Nat) :
    (retirePush s push).lower = s.lower ∧ (retirePush s push).upper = s.upper :=
  retirePush_outputs s push

/-- Erasing a consumed row does not erase its identity's consumed status. -/
theorem retirePush_discarded {s : Connection} {push : Nat}
    (granted : push < grantedPushes s) : DiscardedPush (retirePush s push) push := by
  exact ⟨granted, (retirePush_absent s push).2.2⟩

theorem retirePush_preserves_discarded {s : Connection} {push other : Nat}
    (discarded : DiscardedPush s other) : DiscardedPush (retirePush s push) other := by
  refine ⟨discarded.1, ?_⟩
  intro member
  exact discarded.2 (Admission.eraseKey_subset id push s.pushPermissions member)

/-- A delayed duplicate promise for a consumed push is ignored even after
its row has left. Its original queued application values remain available. -/
theorem retired_push_late_promise {c : Config} {s : Connection} {push : Nat}
    (client : c.role = .client) (granted : push < grantedPushes s)
    (parent : Nat) (fields : List FieldLine) (repair : Bool) :
    promiseFields c (retirePush s push) parent push fields repair = retirePush s push :=
  discarded_promise_ignored c _ parent push fields repair client (retirePush_discarded granted)

/-- A second stream bearing a consumed push ID is still H3_ID_ERROR. The
HTTP push-ID rule survives stream-row and push-row retirement. -/
theorem retired_push_duplicate_stream {c : Config} {s : Connection} {push id : Nat} {row : Stream}
    (client : c.role = .client) (granted : push < grantedPushes s)
    (found : s.streams id = some row) (kind : row.kind = .pushPrefix) :
    peerPushId c (retirePush s push) id push = connectionError (retirePush s push) .id := by
  classical
  have discarded := retirePush_discarded granted
  have still : (retirePush s push).streams id = some row := found
  simp only [peerPushId, still, kind, client, ne_eq, not_true_eq_false,
    or_self, ite_false, discarded, or_true, ite_true]

/-- An unseen cancelled push cannot return its permission. A first push
stream can still arrive after CANCEL_PUSH (RFC 9114 section 7.2.3). -/
theorem cancelled_unseen_not_retirable {c : Config} {s : Connection} {push : Nat} {p : Push}
    (client : c.role = .client) (found : s.pushes push = some p) (unseen : p.stream = none) :
    ¬ PushRetirable c s push := by
  rintro ⟨other, same, ready, _⟩
  rw [found] at same
  cases same
  simp only [client, ite_true] at ready
  obtain ⟨_, id, stream, _⟩ := ready
  rw [unseen] at stream
  cases stream

#print axioms consumed_push_ready
#print axioms retired_push_late_promise
#print axioms retired_push_duplicate_stream
#print axioms cancelled_unseen_not_retirable

end Http3Engine
