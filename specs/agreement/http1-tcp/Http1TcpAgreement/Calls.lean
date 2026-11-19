import Http1TcpAgreement.Death
import TcpEngineSpec.ByteStream

/-!
# The byte-stream commands, one by one, and where the two sides differ

What TCP does with each command `callOf` gives it, and the places where
the byte-stream service (`ByteStream.Service`) and TCP (`TcpSpec`) say
different things. Each difference is a theorem here, with who changes.

## Write

* `write_taken`: with room in the send buffer (`TcpSpec.Owned.writeRoom`)
  a write is queued whole, in order, and TCP says nothing.
* `write_refused`, `error_is_an_answer`: without room TCP answers
  `.error .resources`, queues nothing and stays as it was. RFC 9293
  section 3.10.2, SEND call: "error: insufficient resources" when the
  buffer cannot be remembered.

**Difference 1 (open; owners H1 for the TCP engine spec, Q1 for
`Http1Host`).** The service refuses a write by handing it back
(`ByteStream.Service.refused_write_unchanged`: `.submitted false`, state
unchanged) and takes every write offered with room
(`roomWrite_accepts`). TCP's machine room (`TcpSpec.shell`'s `roomAbove`)
is room for results, not for octets: a write taken with machine room and
no send-buffer room is answered `.error .resources` and its octets are
gone (`write_refused`), and a write that was taken gets no answer at all
(`write_taken`), so from above "taken" and "not answered yet" look the
same. Two ways to close it, neither in a protocol spec:

1. the TCP engine spec answers a taken write with `.ok` (RFC 9293 section
   3.9.1.2 lets SEND return an immediate local acknowledgment); then every
   write has exactly one answer, in order, and the `Http1Host` row keeps a
   span until its answer; or
2. the TCP host does not step a row with a write unless
   `Owned.engineWriteRoom` holds for that row, and parks the call
   otherwise, as it parks a call the row has no machine room for.

Until one of them lands, `writes_taken` of the plan holds in this form:
`write_taken` for a write given with send-buffer room, `write_refused`
otherwise.

## FinishWrite and Close

* `close_keeps_receiving`: after CLOSE in ESTABLISHED the connection still
  delivers what it holds (RFC 9293 section 3.6: the user who CLOSEs "may
  continue to RECEIVE").
* `write_after_close`: a write after CLOSE is answered with an error and
  queues nothing.

**Difference 2 (settled; `Http1Host` changes, TCP does not).** The
service's `close` is "finish writing and dispose of the connection"; TCP
has CLOSE and ABORT and no call that discards what arrives from now on.
`callOf .close` is CLOSE, and the `Http1Host` row drops the `.data` and
`.ended` it is given after it took `close` from its `Http1`. HTTP/1.1
gives `Write`, `FinishWrite` and `Close` only (`engines/http1/src/rules.rs`,
the `Source` of `StreamCommand`).

## Abort

* `abort_told`: ABORT on a connection that is not CLOSED tells the last
  event in the same step and leaves the connection gone.

## Events TCP never gives

* `stream_events`: a TCP notice is one of `.data`, `.ended .normal`,
  `.failed gone`, `.closed`.

**Difference 3 (settled; nothing changes).** The service has
`writeFinished` ("the accepted writes and their end left the send queue").
TCP reports no such moment. HTTP/1.1 ignores the event
(`Http1EngineProofs.take_write_finished`: `take_below s .WriteFinished =
ok s`), so a TCP history is a service history with `writeFinished` left
out, and `Legal` has no place for it.

**Difference 4 (stated for `Http1Host`; the TCP host engine's choice).**
Room is per machine. A host that parks one refused call for all its rows
makes every connection's commands wait for one connection's room. That is
the TCP host's choice (per-connection parking) and waits for its top
theorem; nothing here depends on it.

## Reuse of a TIME-WAIT pair

**Difference 5 (stated; the machine already chooses against it).** With
the optional reuse of a TIME-WAIT pair (RFC 9293 section 3.6, RFC 6191
section 2; `Choice.reopenTimeWait`) a new SYN replaces the old connection
under the same name and tells the application nothing: the reported end is
forgotten and no `.closed` is given (`reuse_forgets_end`). The new
connection's octets would then follow an `.ended` with no last event in
between, which no byte-stream user expects. `TcpSpec.shell` keeps
`choice.reopenTimeWait = false` in its invariant, and every theorem here
is for that choice. A host that turns reuse on must give the old
connection's `.closed` first.
-/

namespace Http1Tcp

open TcpSpec

set_option pp.structureInstances false

/-! ## The events of the commands -/

theorem callOf_write (span : ByteStream.Service.Range) (iss : Int) :
    (callOf (.write span)).event iss = .write span false := rfl

theorem callOf_finishWrite (iss : Int) : (callOf .finishWrite).event iss = .close := rfl

theorem callOf_close (iss : Int) : (callOf .close).event iss = .close := rfl

theorem callOf_abort (iss : Int) : (callOf .abort).event iss = .reset := rfl

/-- No byte-stream command is the engine's own work or a reviver, so the
machine takes each as one event of `TcpSpec.step`. -/
theorem callOf_commandEvent (call : Call) (iss : Int) :
    commandEvent ((callOf call).event iss) = true := by
  cases call <;> rfl

/-! ## Write -/

/-- With room in the send buffer a write is queued whole behind what is
already queued, and TCP gives no notice (RFC 9293 section 3.9.1.2). -/
theorem write_taken {limits : Owned.Limits} {t : Tcb} {span : Owned.Range}
    (room : Owned.writeRoom limits t) (valid : span.footprint.Fits limits) (c : Choice)
    (iss : Int) :
    (step t c t.now ((callOf (.write span)).event iss)).1.unsent = t.unsent ++ span.bytes ∧
      (step t c t.now ((callOf (.write span)).event iss)).2 = [] :=
  ⟨(Owned.step_write_taken room valid c false).1,
    (Owned.step_write_taken room valid c false).2.2.2.2.2.2.2⟩

/-- Without room in the send buffer a write is answered "insufficient
resources" and the TCB is as it was (RFC 9293 section 3.10.2). -/
theorem write_refused (t : Tcb) (c : Choice) (span : ByteStream.Service.Range)
    (live : writable t.state = true) (unsealed : t.closeQueued = false)
    (some : span.bytes ≠ [])
    (full : t.sendCapacity <
      t.unsent.length + (t.sndNext - t.sndUna).toNat + span.bytes.length) :
    stepCore t c (.write span false) = (t, [.error .resources], false) := by
  have phase : t.state ≠ .listen ∧ t.state ≠ .pending := by
    cases h : t.state <;> simp_all [writable]
  have over : ¬ (t.unsent.length + (t.sndNext - t.sndUna).toNat + span.bytes.length ≤
      t.sendCapacity) := by omega
  simp [stepCore, phase.1, phase.2, live, unsealed, some, over]

theorem finishEffects_unsent (before t : Tcb) (effects : List Effect) :
    (finishEffects before t effects).1.unsent = t.unsent := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.unsent = t.unsent)
  · intro acc effect kept
    cases effect <;> exact kept
  · rfl

theorem finalize_unsent (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) : (finalize before c refresh after effects).1.unsent = after.unsent := by
  unfold finalize
  dsimp only
  exact finishEffects_unsent _ _ _

/-- **An `.error` is the answer to one call, not the end of the
connection.** A write refused for room gives no byte-stream event, and the
connection keeps its state and its send queue. So `eventOf` gives `.error`
no event; every end of a connection gives `.reset` or `.closed`
(`death_is_told`). -/
theorem error_is_an_answer (t : Tcb) (c : Choice) (time : Tick)
    (span : ByteStream.Service.Range) (live : writable t.state = true)
    (unsealed : t.closeQueued = false) (some : span.bytes ≠ [])
    (full : t.sendCapacity <
      t.unsent.length + (t.sndNext - t.sndUna).toNat + span.bytes.length) :
    stream (step t c time (.write span false)).2 = [] ∧
      (step t c time (.write span false)).1.state = t.state ∧
      (step t c time (.write span false)).1.unsent = t.unsent := by
  have core := write_refused (advance t time) c span live unsealed some full
  have open_ : quietBlocked (advance t time) (.write span false) = false := rfl
  unfold step
  dsimp only
  simp only [open_, Bool.false_eq_true, ↓reduceIte, core]
  exact ⟨by rw [finalize_stream]; rfl, (finalize_same _ c _ _ _).1, finalize_unsent _ c _ _ _⟩

/-- A write after CLOSE, or in a state that takes no text, is answered
with an error and queues nothing (RFC 9293 section 3.10.2: "error:
connection closing"). -/
theorem write_after_close (t : Tcb) (c : Choice) (span : ByteStream.Service.Range)
    (sealed : writable t.state = false ∨ t.closeQueued = true) (bound : t.state ≠ .listen)
    (taken : t.state ≠ .pending) :
    ∃ reason, stepCore t c (.write span false) = (t, [.error reason], false) := by
  refine ⟨if t.state = .closed then .nonexistent else .closing, ?_⟩
  rcases sealed with h | h
  · simp [stepCore, bound, taken, h]
  · simp [stepCore, bound, taken, h]

/-! ## FinishWrite and Close -/

theorem sendFin_ready (t : Tcb) : (sendFin t).1.ready = t.ready := by
  unfold sendFin
  split <;> rfl

/-- CLOSE in ESTABLISHED keeps the text held and a state that reads. -/
theorem close_core (t : Tcb) (c : Choice) (est : t.state = .established) :
    (stepCore t c .close).1.ready = t.ready := by
  simp only [stepCore, est, quiet]
  exact sendFin_ready _

theorem step_close_ready (t : Tcb) (c : Choice) (time : Tick) (est : t.state = .established) :
    (step t c time .close).1.ready = t.ready := by
  have open_ : quietBlocked (advance t time) .close = false := rfl
  unfold step
  dsimp only
  simp only [open_, Bool.false_eq_true, ↓reduceIte]
  rw [(finalize_same _ c _ _ _).2.1]
  exact close_core (advance t time) c est

/-- A delivery with text held gives its first octets, at most the
delivery limit. -/
theorem deliver_gives (t : Tcb) (held : t.ready ≠ []) (limit : 0 < t.deliveryLimit.toNat) :
    stream (deliver t).2 = [.data (Owned.readyRange t)] := by
  have pos : ¬ (min t.deliveryLimit.toNat t.ready.length = 0) := by
    have := List.length_pos_iff.mpr held
    omega
  have text : ∀ span : ByteStream.Service.Range, ∀ urgent ack : List Effect,
      stream urgent = [] → stream ack = [] →
      stream ([Effect.data span] ++ urgent ++ ack) = [.data span] := by
    intro span urgent ack hu ha
    rw [stream_append, stream_append, hu, ha]
    rfl
  unfold deliver
  dsimp only
  split
  · rename_i zero
    exact absurd zero pos
  · rw [text]
    · rfl
    · cases t.rcvUp with
      | none => rfl
      | some up =>
        dsimp only
        repeat' split
        all_goals rfl
    · split <;> rfl

theorem readyRange_bytes (t : Tcb) (held : t.ready ≠ []) (limit : 0 < t.deliveryLimit.toNat) :
    (Owned.readyRange t).bytes ≠ [] ∧ (Owned.readyRange t).bytes <+: t.ready := by
  refine ⟨fun e => ?_, List.take_prefix _ _⟩
  have eq : (Owned.readyRange t).bytes.length = min t.deliveryLimit.toNat t.ready.length := by
    show (t.ready.take (min t.deliveryLimit.toNat t.ready.length)).length = _
    rw [List.length_take]
    omega
  have len : (Owned.readyRange t).bytes.length = 0 := by
    rw [e]
    rfl
  have := List.length_pos_iff.mpr held
  omega

/-- What a delivery step tells is what `deliver` gives at the step's time. -/
theorem step_deliver_stream (u : Tcb) (c : Choice) (time : Tick) :
    stream (step u c time .deliver).2 = stream (deliver (advance u time)).2 := by
  have open_ : quietBlocked (advance u time) .deliver = false := rfl
  unfold step
  dsimp only
  rw [finalize_stream]
  simp only [open_, Bool.false_eq_true, ↓reduceIte, stepCore, quiet]

/-- **After CLOSE the connection still delivers.** The service's `close`
disposes of the connection; TCP's CLOSE only ends sending (RFC 9293
section 3.6). An `Http1Host` row that took `close` drops what TCP
gives it afterwards. -/
theorem close_keeps_receiving (t : Tcb) (c c' : Choice) (time time' : Tick)
    (est : t.state = .established) (held : t.ready ≠ [])
    (limit : 0 < t.deliveryLimit.toNat) :
    ∃ span : ByteStream.Service.Range, span.bytes ≠ [] ∧ span.bytes <+: t.ready ∧
      stream (step (step t c time .close).1 c' time' .deliver).2 = [.data span] := by
  have ready := step_close_ready t c time est
  have same := (step_framed t c time .close).2.2
  have held' : (advance (step t c time .close).1 time').ready ≠ [] := by
    show (step t c time .close).1.ready ≠ []
    rw [ready]
    exact held
  have limit' : 0 < (advance (step t c time .close).1 time').deliveryLimit.toNat := by
    show 0 < (step t c time .close).1.deliveryLimit.toNat
    rw [same]
    exact limit
  have bytes := readyRange_bytes _ held' limit'
  refine ⟨Owned.readyRange (advance (step t c time .close).1 time'), bytes.1, ?_, ?_⟩
  · have pre := bytes.2
    have eq : (advance (step t c time .close).1 time').ready = t.ready := ready
    rw [eq] at pre
    exact pre
  · rw [step_deliver_stream]
    exact deliver_gives _ held' limit'

/-! ## Abort -/

/-- ABORT on a connection that is not CLOSED tells the last event at once
and leaves the connection gone (RFC 9293 section 3.10.5). -/
theorem abort_told (t : Tcb) (alive : t.state ≠ .closed) :
    Last (stream (abort t).2) ∧ Dormant (abort t).1 := by
  unfold abort
  repeat' split
  all_goals first
    | exact absurd ‹t.state = State.closed› alive
    | (rw [reject_stream]
       exact ⟨⟨_, List.mem_singleton.mpr rfl, rfl⟩, flush_dormant t⟩)
    | exact ⟨⟨.failed gone, List.mem_singleton.mpr rfl, rfl⟩, flush_dormant t⟩
    | exact ⟨⟨.closed, List.mem_singleton.mpr rfl, rfl⟩, flush_dormant t⟩

/-- The same through a whole step. -/
theorem abort_ends (t : Tcb) (c : Choice) (time : Tick) (alive : t.state ≠ .closed) (iss : Int) :
    Last (stream (step t c time ((callOf .abort).event iss)).2) := by
  have open_ : quietBlocked (advance t time) .reset = false := rfl
  have told := (abort_told (advance t time) alive).1
  show Last (stream (step t c time .reset).2)
  unfold step
  dsimp only
  simp only [open_, Bool.false_eq_true, ↓reduceIte]
  rw [finalize_stream]
  exact told

/-! ## Reuse of a TIME-WAIT pair -/

/-- With TIME-WAIT reuse chosen, the SYN that reopens a pair forgets the
end the old connection reported and tells the application nothing. -/
theorem reuse_forgets_end (t : Tcb) (c : Choice) (p : Segment) (iss : Int)
    (waiting : t.state = .timeWait) (syn : p.syn = true) (on : c.reopenTimeWait = true)
    (can : canReopen t p iss = true) :
    (receiveSegment t c p iss).1.state = .synReceived ∧
      (receiveSegment t c p iss).1.endSent = false ∧
      stream (receiveSegment t c p iss).2.1 = [] := by
  unfold receiveSegment
  rw [ite_eq_left ⟨waiting, syn, on⟩, ite_eq_left can]
  exact ⟨rfl, rfl, rfl⟩

/-! ## Events TCP never gives -/

/-- A TCP notice, as a byte-stream event, is one of four: octets, the
normal end, the one failure, or closed. TCP gives no `readFailed`,
`writeFailed` or `writeFinished`, and never a truncated end. -/
theorem stream_events (es : List Effect) : ∀ e ∈ stream es,
    (∃ span, e = .data span) ∨ e = .ended .normal ∨ e = .failed gone ∨ e = .closed := by
  intro e m
  obtain ⟨x, -, h⟩ := List.mem_filterMap.mp m
  cases x <;> simp [eventOf] at h
  · exact Or.inl ⟨_, h.symm⟩
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr h.symm))

#print axioms write_taken
#print axioms error_is_an_answer
#print axioms close_keeps_receiving
#print axioms abort_ends
#print axioms stream_events

end Http1Tcp
