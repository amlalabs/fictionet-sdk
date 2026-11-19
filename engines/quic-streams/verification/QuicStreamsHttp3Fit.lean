module
public import QuicStreamsWork
@[expose] public section

/-!
# QUIC streams: what HTTP/3 needs from the stream provider

HTTP/3 (RFC 9114) uses the stream engine as its provider. Its lane listed the
facts it needs from QUIC ("Required QUIC fit"). This file proves the ones that
are statements about this engine's own outputs:

* every stream ID the engine reports to the application (opened, readable,
  write-blocked, data, end, reset, peer stop, closed) is below 2^62, so HTTP/3
  can encode it in decoder feedback (RFC 9000 section 2.1:
  `reachable_event_id_bound`);
* MAX_STREAMS above 2^60 is FRAME_ENCODING_ERROR before any callback: the
  frame closes the connection, and the only effects are the close request and
  the connection-closed notice (RFC 9000 sections 4.6 and 19.11:
  `max_streams_overflow_closes`).

The peer's live-stream bound is `stream_count_bound` with `peer_step_limits`
(QuicStreamsMemory); cumulative MAX_DATA charge including retired streams is
`FlowControl.receivedLimit` and `connection_buffer_bound`; final sizes are
`final_size_consistent` and `reset_releases_credit` (QuicStreamsEngineSpec).
-/

namespace QuicStreamSpec

open scoped Classical

noncomputable section

/-- RFC 9000 section 2.4: the stream an application event names, if any. -/
def Event.streamId? : Event → Option Nat
  | .opened id _ | .readable id | .writeBlocked id | .data id _ _ | .«end» id
  | .reset id _ _ | .peerStopped id _ | .closed id => some id
  | .blocked _ | .connectionClosed _ => none

/-- The application events of an output queue all name streams below `limit`. -/
def NamesBelow (limit : Nat) (e : List Effect) : Prop :=
  ∀ ev j, Effect.deliver ev ∈ e → ev.streamId? = some j → j < limit

theorem namesBelow_append {limit : Nat} {a b : List Effect}
    (ha : NamesBelow limit a) (hb : NamesBelow limit b) : NamesBelow limit (a ++ b) := by
  intro ev j mem named
  rcases List.mem_append.mp mem with h | h
  · exact ha ev j h named
  · exact hb ev j h named

theorem namesBelow_nil (limit : Nat) : NamesBelow limit [] := by
  intro ev j mem; simp at mem

theorem namesBelow_one {limit : Nat} {ev : Event} (h : ∀ j, ev.streamId? = some j → j < limit) :
    NamesBelow limit [.deliver ev] := by
  intro e j mem named
  simp only [List.mem_singleton, Effect.deliver.injEq] at mem
  subst mem
  exact h j named

theorem namesBelow_wire {limit : Nat} (f : Frame) : NamesBelow limit [.wire f] := by
  intro e j mem; simp at mem

/-- RFC 9000 sections 2.1 and 3.2: the names opened through `id` are at most `id`. -/
theorem opened_names (m : Machine) (id : Nat) : NamesBelow (id + 1) (opened m id) := by
  intro ev j mem named
  simp only [opened, List.mem_map] at mem
  obtain ⟨k, created, same⟩ := mem
  simp only [Effect.deliver.injEq] at same
  subst same
  simp only [Event.streamId?, Option.some.injEq] at named
  subst named
  simp only [createdIds, List.mem_filter, List.mem_map, List.mem_range] at created
  obtain ⟨⟨n, below, rfl⟩, _⟩ := created
  omega

theorem prepare_names {m p : Machine} {id : Nat} {sending : Bool} {s : Stream}
    {events : List Effect} (h : prepare m id sending = .ok (p, s, events)) :
    id < bound ∧ NamesBelow bound events := by
  unfold prepare at h
  split at h
  · cases h
  · rename_i small
    refine ⟨by omega, ?_⟩
    split at h
    · cases h
    split at h
    · cases h; exact namesBelow_nil _
    · split at h
      · cases h
      split at h
      · cases h
      · cases h
        intro ev j mem named
        have := opened_names m id ev j mem named
        omega

theorem commit_events {p m' : Machine} {id : Nat} {events e : List Effect}
    {r : Except Error Stream} (h : commit p id events r = .ok (m', e)) : e = events :=
  (commit_work h).1

/-- Every event of an accepted frame names a stream below 2^62. -/
theorem receiveFrame_names {c : Choice} {m m' : Machine} {f : Frame} {e : List Effect}
    (h : receiveFrame c m f = .ok (m', e)) : NamesBelow bound e := by
  cases f with
  | stream id offset bytes fin =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      exact namesBelow_nil _
    by_cases invalid : offset + bytes.length ≥ bound
    · simp [receiveFrame, invalid] at h
    simp only [receiveFrame, ite_eq_right retired, ite_eq_right invalid] at h
    split at h
    · cases h
    · rename_i p s events prepared
      rw [commit_events h]
      exact (prepare_names prepared).2
  | resetStream id error size =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h <;> cases h <;> exact namesBelow_nil _
    by_cases invalid : error ≥ bound ∨ size ≥ bound
    · simp [receiveFrame, invalid] at h
    simp only [receiveFrame, ite_eq_right retired, ite_eq_right invalid] at h
    split at h
    · cases h; exact namesBelow_nil _
    · split at h
      · cases h
      · rename_i p s events prepared
        rw [commit_events h]
        exact (prepare_names prepared).2
  | stopSending id error =>
    by_cases retired : RetiredName m id true
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      exact namesBelow_nil _
    simp only [receiveFrame, ite_eq_right retired] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i p s events prepared
        obtain ⟨small, named⟩ := prepare_names prepared
        have stop : NamesBelow bound (events ++
            (if s.peerStop = none then [Effect.deliver (.peerStopped id error)] else [])) := by
          refine namesBelow_append named ?_
          split
          · exact namesBelow_one (by intro j hj; simp [Event.streamId?] at hj; omega)
          · exact namesBelow_nil _
        split at h
        · cases h
          refine namesBelow_append stop (namesBelow_append (namesBelow_wire _) ?_)
          exact namesBelow_one (by intro j hj; simp [Event.streamId?] at hj; omega)
        · split at h
          · cases h; exact stop
          · cases h; exact stop
  | maxStreamData id maximum =>
    by_cases retired : RetiredName m id true
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      exact namesBelow_nil _
    simp only [receiveFrame, ite_eq_right retired] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i p s events prepared
        cases h
        exact (prepare_names prepared).2
  | streamDataBlocked id maximum =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h <;> cases h <;> exact namesBelow_nil _
    simp only [receiveFrame, ite_eq_right retired] at h
    split at h
    · cases h
    · split at h
      · cases h; exact namesBelow_nil _
      · split at h
        · cases h
        · rename_i p s events prepared
          cases h
          exact (prepare_names prepared).2
  | maxData maximum =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · cases h; exact namesBelow_nil _
  | maxStreams dir maximum =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · cases h; exact namesBelow_nil _
  | dataBlocked maximum =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · cases h; exact namesBelow_nil _
  | streamsBlocked dir maximum =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · cases h; exact namesBelow_nil _

theorem input_names (c : Choice) (m : Machine) (f : Frame) : NamesBelow bound (input c m f).2 := by
  unfold input
  split
  · exact namesBelow_nil _
  · split
    · rename_i result h
      exact receiveFrame_names h
    · split
      · exact namesBelow_nil _
      · intro ev j mem named
        simp only [closeWith, List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq,
          false_or, Effect.deliver.injEq] at mem
        subst mem
        simp [Event.streamId?] at named

theorem streamStep_names {s t : Stream} {a : Action} {e : List Effect}
    (h : StreamStep s a e t) : NamesBelow (s.id + 1) e := by
  intro ev j mem named
  cases h <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq, false_or,
      Effect.deliver.injEq] at mem <;>
    subst mem <;> simp [Event.streamId?] at named <;> omega

theorem lose_names {m : Machine} (b : Bounded m) (f : Frame) : NamesBelow bound (lose m f).2 := by
  unfold lose
  split
  · exact namesBelow_nil _
  · cases f with
    | stream id offset bytes fin =>
      simp only
      cases member : m.streams id with
      | none => exact namesBelow_nil _
      | some s =>
        simp only
        split
        · refine namesBelow_append (namesBelow_wire _) (namesBelow_one ?_)
          intro j hj
          simp only [Event.streamId?, Option.some.injEq] at hj
          have := (b.names.keyed id s member).2.1
          omega
        · exact namesBelow_nil _
    | _ => exact namesBelow_nil _

/-- RFC 9000 section 2.1: every stream ID the engine reports to the
application, in every step from every reachable state, is below 2^62. -/
theorem reachable_event_id_bound {m m' : Machine} {a : Action} {e : List Effect}
    (r : Reachable m) (h : MachineStep m a e m') : NamesBelow bound e := by
  have b := reachable_bounded r
  cases h with
  | receive valid => exact input_names _ _ _
  | stream live member step =>
    intro ev j mem named
    have := streamStep_names step ev j mem named
    have := (b.names.keyed _ _ member).2.1
    have := (b.names.keyed _ _ member).1
    omega
  | «open» live kind credit name =>
    rename_i k dir sid
    refine namesBelow_one ?_
    intro j hj
    simp only [Event.streamId?, Option.some.injEq] at hj
    have : k < 4 := by rw [kind]; split <;> split <;> omega
    norm_num [streamBound] at credit
    norm_num [bound]
    omega
  | blocked =>
    exact namesBelow_append (namesBelow_wire _) (namesBelow_one (by simp [Event.streamId?]))
  | cancelOpen => exact namesBelow_nil _
  | notifyWriteBlocked live member =>
    refine namesBelow_one ?_
    intro j hj
    simp only [Event.streamId?, Option.some.injEq] at hj
    have := (b.names.keyed _ _ member).2.1
    have := (b.names.keyed _ _ member).1
    omega
  | accept => exact namesBelow_nil _
  | maxData => exact namesBelow_wire _
  | maxStreams => exact namesBelow_wire _
  | dataBlocked => exact namesBelow_wire _
  | streamsBlocked => exact namesBelow_wire _
  | retire live member =>
    refine namesBelow_one ?_
    intro j hj
    simp only [Event.streamId?, Option.some.injEq] at hj
    have := (b.names.keyed _ _ member).2.1
    omega
  | closed =>
    split
    · exact namesBelow_nil _
    · exact namesBelow_one (by simp [Event.streamId?])
  | acknowledge => exact namesBelow_nil _
  | lost => exact lose_names b _
  | tick => exact namesBelow_nil _

/-- RFC 9000 sections 4.6 and 19.11: "If a max_streams transport parameter or
a MAX_STREAMS frame is received with a value greater than 2^60 ... the
connection MUST be closed immediately with a connection error of type
FRAME_ENCODING_ERROR". On a live connection such a frame closes it with
FRAME_ENCODING_ERROR (or a generic code the receiver chose, RFC 9000 section
11), changes no stream limit, and raises no other callback. -/
theorem max_streams_overflow_closes (c : Choice) (m : Machine) (dir : Dir) (maximum : Nat)
    (live : m.closed = false) (tooMany : streamBound < maximum) :
    ∃ code, Applicable m (.maxStreams dir maximum) code ∧
      input c m (.maxStreams dir maximum) =
        ({ m with closed := true },
          [.fail code (.maxStreams dir maximum), .deliver (.connectionClosed (some code))]) := by
  have failed := excessive_stream_count_rejected (c := c) (m := m) (dir := dir) tooMany
  have only : ¬ (Error.encoding = .finalSize ∧ c.reportFinalSize = false ∧
      ∀ e', Violation m (.maxStreams dir maximum) e' → e' = .finalSize) := by
    intro h; cases h.1
  refine ⟨closeCodeFor c m (.maxStreams dir maximum) .encoding, ?_, ?_⟩
  · unfold closeCodeFor
    split
    · assumption
    · exact Or.inl ⟨rfl, tooMany⟩
  · simp only [input, live, Bool.false_eq_true, ↓reduceIte, failed, only, closeWith]

#print axioms reachable_event_id_bound
#print axioms max_streams_overflow_closes

end

end QuicStreamSpec
