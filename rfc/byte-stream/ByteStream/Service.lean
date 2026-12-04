module

public import ByteStream.Transfer

@[expose] public section

/-!
The owned duplex service. The live state contains two bounded directions
and a fixed number of notices. Histories are proof state, outside the live
provider. Commands and events carry values, never reusable buffer names.

The lower boundary transfers ordered bytes to and from the transport.
It is not a TCP packet boundary, a QUIC STREAM frame boundary, or a TLS
record boundary. Those protocols retain their own retransmission, credit,
final-size and authentication state after this transfer. In particular,
`writeFinished` is local completion, not acknowledgment.

The service is a reference endpoint, not the protocol engine. A transport
must prove that its actual projection supplies ordered bytes and justified
ends. A build alone does not establish that agreement.

RFC 9293 sections 2.2 and 3.6 give the ordered bytes and independent send
close. RFC 8446 section 6.1 supplies authenticated close_notify: underlying
EOF alone maps to truncated. RFC 9000 sections 3.1, 3.2 and 4.5 require
independent direction failures and final-size accounting; neither reset
nor a known final size maps to normal completion. The lower dispose
operation leaves the corresponding protocol actions to the transport.

| Service law | Definition or theorem |
| --- | --- |
| Whole owned ranges; no stale release or grant identifiers | Command, Event, Range |
| Refused writes retain the caller's ownership | refused_write_unchanged |
| Item-independent admission before pulling | roomWrite_accepts, roomReceive_accepts |
| Finish and close do not need a data descriptor | control_total |
| Send close and half failures leave the other direction alone | finishWrite_independent, readFailure_independent, writeFailure_independent |
| Accepted bytes are conserved, in order, including abandoned suffixes | Traced.conserves, delivered_prefix |
| An emitted end follows all accepted bytes, including after later failure | observed_end_complete, ended_complete |
| Data observations extend exactly the delivered history | observed_data_history |
| Full backing allocations and all range descriptors are bounded | memory |
| Blocked open directions have actual output to transfer | read_blocked_has_output, write_blocked_has_output |
| Scheduled drains and sends terminate on actual output events | finite_drain, finite_flush |
| End-to-end completion requires the ordered link's end guarantee | paired_cleanEnd |
| Closed is terminal; retirement leaves no provider-owned range | closed_terminal, retirement_empty |

The buffer world's contract justifies a range's backing charge and the
lifetime of transferred storage. The service has no authority to revoke a
range once moved to the next owner. Its witness stores no ghost histories.
The reference endpoint passes whole ranges at each local boundary; the
transport between endpoints may split and join ranges. Only concatenated
bytes, not write boundaries, occur in the paired completion law.
-/

namespace ByteStream.Service

abbrev Range := Transfer.Range UInt8

inductive ReceiveEnd where
  | normal
  | truncated
deriving DecidableEq, Repr

structure Failure where
  code : UInt64
deriving DecidableEq, Repr

inductive Command where
  | write (span : Range)
  | finishWrite
  | close
  | abort
deriving DecidableEq, Repr

inductive Event where
  | data (span : Range)
  | ended (why : ReceiveEnd)
  | readFailed (why : Failure)
  | writeFailed (why : Failure)
  | failed (why : Failure)
  | writeFinished
  | closed
deriving DecidableEq, Repr

inductive Arrival where
  | data (span : Range)
  | ended (why : ReceiveEnd)
  | readFailed (why : Failure)
  | writeFailed (why : Failure)
  | failed (why : Failure)
deriving DecidableEq, Repr

/-- Disposal is a request to the transport owner. It must implement its
own cancellation and protocol-lifetime rules; Closed is not permission to
forget TCP TIME-WAIT or QUIC final-size accounting. -/
inductive Wire where
  | data (span : Range)
  | finishWrite
  | dispose
deriving DecidableEq, Repr

structure Config where
  send : Ownership.Limits
  recv : Ownership.Limits
deriving DecidableEq, Repr

structure Notices where
  readFailure : Option Failure := none
  writeFailure : Option Failure := none
  failure : Option Failure := none
  writeReported : Bool := false
  closing : Bool := false
  closed : Bool := false
  disposal : Bool := false
deriving DecidableEq, Repr

structure State where
  send : Transfer.State UInt8 Unit := {}
  recv : Transfer.State UInt8 ReceiveEnd := {}
  notices : Notices := {}
deriving DecidableEq, Repr

inductive Input where
  | submit (command : Command)
  | receive (arrival : Arrival)
  | pull
  | transmit
deriving DecidableEq, Repr

inductive Output where
  /-- False returns ownership to the submitter. -/
  | submitted (accepted : Bool)
  /-- False leaves the arrival with the transport. -/
  | received (accepted : Bool)
  | event (value : Option Event)
  | wire (value : Option Wire)
deriving DecidableEq, Repr

/-- Each call performs at most one operation on each direction. This is
also the projection used by the history proof, not an extra live log. -/
structure Plan where
  send : Option (Transfer.Action UInt8 Unit) := none
  recv : Option (Transfer.Action UInt8 ReceiveEnd) := none
  notices : Notices
  output : Output

def optionalCall (c : Ownership.Limits) (s : Transfer.State α E)
    (a : Option (Transfer.Action α E)) : Transfer.State α E :=
  match a with
  | none => s
  | some a => (Transfer.call c s a).2

def Plan.apply (c : Config) (s : State) (p : Plan) : State :=
  ⟨optionalCall c.send s.send p.send, optionalCall c.recv s.recv p.recv, p.notices⟩

def accepted (r : Transfer.Result α E) : Bool :=
  match r with
  | .accepted => true
  | _ => false

def receiveEvent : Transfer.Result UInt8 ReceiveEnd → Option Event
  | .data span => some (.data span)
  | .ended why => some (.ended why)
  | _ => none

def sendWire : Transfer.Result UInt8 Unit → Option Wire
  | .data span => some (.data span)
  | .ended _ => some .finishWrite
  | _ => none

def plan (c : Config) (s : State) : Input → Plan
  | .submit command =>
    match command with
    | .write span =>
      if s.notices.closed then
        ⟨none, none, s.notices, .submitted false⟩
      else
        ⟨some (.offer span), none, s.notices,
          .submitted (accepted (Transfer.call c.send s.send (.offer span)).1)⟩
    | .finishWrite =>
      ⟨if s.notices.closed then none else some (.finish ()), none,
        s.notices, .submitted true⟩
    | .close =>
      if s.notices.closed then
        ⟨none, none, s.notices, .submitted true⟩
      else
        ⟨some (.finish ()), none, { s.notices with closing := true }, .submitted true⟩
    | .abort =>
      if s.notices.closed then
        ⟨none, none, s.notices, .submitted true⟩
      else
        ⟨some .fail, some .fail, { s.notices with closing := true }, .submitted true⟩
  | .receive arrival =>
    if s.notices.closed then
      ⟨none, none, s.notices, .received false⟩
    else
      match arrival with
      | .data span =>
        ⟨none, some (.offer span), s.notices,
          .received (accepted (Transfer.call c.recv s.recv (.offer span)).1)⟩
      | .ended why =>
        ⟨none, some (.finish why), s.notices, .received true⟩
      | .readFailed why =>
        ⟨none, some .fail,
          if s.recv.failed then s.notices else { s.notices with readFailure := some why },
          .received true⟩
      | .writeFailed why =>
        ⟨some .fail, none,
          if s.send.failed then s.notices else { s.notices with writeFailure := some why },
          .received true⟩
      | .failed why =>
        ⟨some .fail, some .fail,
          if s.send.failed && s.recv.failed then s.notices
          else { s.notices with failure := some why }, .received true⟩
  | .transmit =>
    if s.notices.disposal then
      ⟨none, none, { s.notices with disposal := false }, .wire (some .dispose)⟩
    else if s.notices.closed then
      ⟨none, none, s.notices, .wire none⟩
    else
      ⟨some .pull, none, s.notices, .wire (sendWire (Transfer.call c.send s.send .pull).1)⟩
  | .pull =>
    if s.notices.closed then
      ⟨none, none, s.notices, .event none⟩
    else if let some why := s.notices.failure then
      ⟨none, none, { s.notices with failure := none }, .event (some (.failed why))⟩
    else if let some why := s.notices.readFailure then
      ⟨none, none, { s.notices with readFailure := none }, .event (some (.readFailed why))⟩
    else if let some why := s.notices.writeFailure then
      ⟨none, none, { s.notices with writeFailure := none }, .event (some (.writeFailed why))⟩
    else if s.send.ended && !s.send.failed && !s.notices.writeReported then
      ⟨none, none, { s.notices with writeReported := true }, .event (some .writeFinished)⟩
    else if s.notices.closing && (s.send.ended || s.send.failed) then
      ⟨none, some .fail, { s.notices with closed := true, disposal := true },
        .event (some .closed)⟩
    else
      ⟨none, some .pull, s.notices, .event (receiveEvent (Transfer.call c.recv s.recv .pull).1)⟩

def call (c : Config) (s : State) (i : Input) : Output × State :=
  let p := plan c s i
  (p.output, p.apply c s)

def roomWrite (c : Config) (s : State) : Prop :=
  s.notices.closed = false ∧ Transfer.room c.send s.send

def roomReceive (c : Config) (s : State) : Prop :=
  s.notices.closed = false ∧ Transfer.room c.recv s.recv

/-- Control never reserves a data descriptor. A finish orders only the
writes already accepted, including when the data queues are full. -/
theorem control_total (c : Config) (s : State) :
    (call c s (.submit .finishWrite)).1 = .submitted true ∧
    (call c s (.submit .close)).1 = .submitted true ∧
    (call c s (.submit .abort)).1 = .submitted true := by
  simp only [call, plan]
  cases s.notices.closed <;> simp

theorem roomWrite_accepts {c : Config} {s : State} {r : Range}
    (hr : roomWrite c s) (fit : r.footprint.Fits c.send) :
    (call c s (.submit (.write r))).1 = .submitted true := by
  simp [call, plan, hr.1, Transfer.room_accepts hr.2 fit, accepted]

theorem roomReceive_accepts {c : Config} {s : State} {r : Range}
    (hr : roomReceive c s) (fit : r.footprint.Fits c.recv) :
    (call c s (.receive (.data r))).1 = .received true := by
  simp [call, plan, hr.1, Transfer.room_accepts hr.2 fit, accepted]

theorem finishWrite_independent (c : Config) (s : State) :
    (call c s (.submit .finishWrite)).2.recv = s.recv := by
  simp [call, plan, Plan.apply, optionalCall]

theorem readFailure_independent (c : Config) (s : State) (why : Failure) :
    (call c s (.receive (.readFailed why))).2.send = s.send := by
  simp only [call, plan]
  split <;> simp [Plan.apply, optionalCall]

theorem writeFailure_independent (c : Config) (s : State) (why : Failure) :
    (call c s (.receive (.writeFailed why))).2.recv = s.recv := by
  simp only [call, plan]
  split <;> simp [Plan.apply, optionalCall]

structure History where
  send : Transfer.History UInt8 := {}
  recv : Transfer.History UInt8 := {}
deriving DecidableEq, Repr

def optionalHistory (c : Ownership.Limits) (s : Transfer.State α E)
    (h : Transfer.History α) : Option (Transfer.Action α E) → Transfer.History α
  | none => h
  | some a => h.advance s a (Transfer.call c s a).1

def History.advance (c : Config) (s : State) (h : History) (p : Plan) : History :=
  ⟨optionalHistory c.send s.send h.send p.send,
    optionalHistory c.recv s.recv h.recv p.recv⟩

inductive Traced (c : Config) : State → History → Prop
  | initial : Traced c {} {}
  | step {s h} (i : Input) : Traced c s h →
      Traced c (call c s i).2 (h.advance c s (plan c s i))

theorem optionalTraced {c : Ownership.Limits} {s : Transfer.State α E}
    {h : Transfer.History α} (hr : Transfer.Traced c s h)
    (a : Option (Transfer.Action α E)) :
    Transfer.Traced c (optionalCall c s a) (optionalHistory c s h a) := by
  cases a with
  | none => exact hr
  | some a => exact .step a hr

theorem Traced.directions {c : Config} {s : State} {h : History}
    (hr : Traced c s h) :
    Transfer.Traced c.send s.send h.send ∧ Transfer.Traced c.recv s.recv h.recv := by
  induction hr with
  | initial => exact ⟨.initial, .initial⟩
  | step i _ ih => exact ⟨optionalTraced ih.1 _, optionalTraced ih.2 _⟩

/-- Every prefix of a run conserves each direction independently,
including the suffix explicitly abandoned on failure or disposal. -/
theorem Traced.conserves {c : Config} {s : State} {h : History}
    (hr : Traced c s h) :
    Transfer.Conserves s.send h.send ∧ Transfer.Conserves s.recv h.recv :=
  ⟨hr.directions.1.invariant.2, hr.directions.2.invariant.2⟩

theorem delivered_prefix {c : Config} {s : State} {h : History}
    (hr : Traced c s h) :
    h.send.delivered <+: h.send.accepted ∧ h.recv.delivered <+: h.recv.accepted :=
  ⟨Transfer.delivered_prefix hr.directions.1, Transfer.delivered_prefix hr.directions.2⟩

theorem ended_complete {c : Config} {s : State} {h : History}
    (hr : Traced c s h) :
    (s.send.ended = true → h.send.delivered = h.send.accepted) ∧
    (s.recv.ended = true → h.recv.delivered = h.recv.accepted) :=
  ⟨Transfer.ended_complete hr.directions.1, Transfer.ended_complete hr.directions.2⟩

def Bounded (c : Ownership.Limits) (s : Transfer.State α E) : Prop :=
  s.queue.length ≤ c.slots ∧
  Ownership.visible (Transfer.footprints s.queue) ≤ c.bytes ∧
  Ownership.pinned (Transfer.footprints s.queue) ≤ c.slots * c.backing

theorem memory {c : Config} {s : State} {h : History} (hr : Traced c s h) :
    Bounded c.send s.send ∧ Bounded c.recv s.recv := by
  have hs := Ownership.memory hr.directions.1.invariant.1.1
  have hr := Ownership.memory hr.directions.2.invariant.1.1
  simpa [Bounded, Transfer.footprints] using And.intro hs hr

/-- A normal end at the receiver means exactly the sending user's bytes
under an ordered, non-inventing link whose end follows the sender's end.
No local completion alone asserts a remote acknowledgment. -/
theorem paired_cleanEnd {a b : Config} {s t : State} {h k : History}
    (ha : Traced a s h) (hb : Traced b t k)
    (endSeen : t.recv.ended = true) (normal : t.recv.ending = some .normal)
    (link : t.recv.ended = true → t.recv.ending = some .normal →
      s.send.ended = true ∧ k.recv.accepted = h.send.delivered) :
    k.recv.delivered = h.send.accepted := by
  obtain ⟨sent, bytes⟩ := link endSeen normal
  rw [(ended_complete hb).2 endSeen, bytes, (ended_complete ha).1 sent]

theorem refused_write_unchanged (c : Config) (s : State) (r : Range)
    (refused : (call c s (.submit (.write r))).1 = .submitted false) :
    (call c s (.submit (.write r))).2 = s := by
  simp only [call, plan] at refused ⊢
  split
  · cases s; rfl
  · rename_i hopen
    simp only [hopen, Bool.false_eq_true, ↓reduceIte, Output.submitted.injEq] at refused
    have hr : (Transfer.call c.send s.send (.offer r)).1 = .refused := by
      simp only [Transfer.call] at refused ⊢
      split <;> simp_all [accepted]
    simp only [Plan.apply, optionalCall, Transfer.refused_unchanged c.send s.send _ hr]

theorem received_data (c : Config) (s : State) (r : Range)
    (taken : (call c s (.receive (.data r))).1 = .received true) :
    (plan c s (.receive (.data r))).recv = some (.offer r) ∧
    (Transfer.call c.recv s.recv (.offer r)).1 = .accepted := by
  simp only [call, plan] at taken ⊢
  split at taken
  · simp at taken
  · rename_i hopen
    simp only [hopen]
    refine ⟨rfl, ?_⟩
    cases hr : (Transfer.call c.recv s.recv (.offer r)).1 <;> simp_all [accepted]

theorem submitted_data (c : Config) (s : State) (r : Range)
    (taken : (call c s (.submit (.write r))).1 = .submitted true) :
    (plan c s (.submit (.write r))).send = some (.offer r) ∧
    (Transfer.call c.send s.send (.offer r)).1 = .accepted := by
  simp only [call, plan] at taken ⊢
  split at taken
  · simp at taken
  · rename_i hopen
    simp only [hopen]
    refine ⟨rfl, ?_⟩
    cases hr : (Transfer.call c.send s.send (.offer r)).1 <;> simp_all [accepted]

theorem pulled_data (c : Config) (s : State) (r : Range)
    (out : (call c s .pull).1 = .event (some (.data r))) :
    (plan c s .pull).recv = some .pull ∧
    (Transfer.call c.recv s.recv .pull).1 = .data r := by
  simp only [call, plan] at out ⊢
  repeat' split at out
  all_goals try simp_all
  all_goals cases hr : (Transfer.call c.recv s.recv .pull).1 <;> simp_all [receiveEvent]
  all_goals repeat' split
  all_goals simp_all

theorem pulled_end (c : Config) (s : State) (why : ReceiveEnd)
    (out : (call c s .pull).1 = .event (some (.ended why))) :
    (plan c s .pull).recv = some .pull ∧
    (Transfer.call c.recv s.recv .pull).1 = .ended why := by
  simp only [call, plan] at out ⊢
  repeat' split at out
  all_goals try simp_all
  all_goals cases hr : (Transfer.call c.recv s.recv .pull).1 <;> simp_all [receiveEvent]
  all_goals repeat' split
  all_goals simp_all

theorem transferred_end {c : Ownership.Limits} {s : Transfer.State α E} {why : E}
    (out : (Transfer.call c s .pull).1 = .ended why) :
    (Transfer.call c s .pull).2.ended = true ∧
    (Transfer.call c s .pull).2.ending = some why := by
  simp only [Transfer.call] at out ⊢
  repeat' split at out
  all_goals simp_all

/-- This theorem connects the actual emitted end event to the byte
history, rather than merely checking an internal completion flag. -/
theorem observed_end_complete {c : Config} {s : State} {h : History} {why : ReceiveEnd}
    (run : Traced c s h) (out : (call c s .pull).1 = .event (some (.ended why))) :
    let h' := h.advance c s (plan c s .pull)
    h'.recv.delivered = h'.recv.accepted := by
  have next := Traced.step .pull run
  apply (ended_complete next).2
  have hp := pulled_end c s why out
  simpa [call, Plan.apply, hp.1, optionalCall] using (transferred_end hp.2).1

theorem observed_data_history (c : Config) (s : State) (h : History) (r : Range)
    (out : (call c s .pull).1 = .event (some (.data r))) :
    (h.advance c s (plan c s .pull)).recv.delivered = h.recv.delivered ++ r.bytes := by
  have hp := pulled_data c s r out
  simp [History.advance, hp.1, optionalHistory, hp.2, Transfer.History.advance]

theorem accepted_write_history (c : Config) (s : State) (h : History) (r : Range)
    (taken : (call c s (.submit (.write r))).1 = .submitted true) :
    (h.advance c s (plan c s (.submit (.write r)))).send.accepted =
      h.send.accepted ++ r.bytes := by
  have hp := submitted_data c s r taken
  simp [History.advance, hp.1, optionalHistory, hp.2, Transfer.History.advance]

theorem closed_terminal (c : Config) (s : State) (closed : s.notices.closed = true) :
    (call c s .pull).1 = .event none ∧
    (∀ r, (call c s (.submit (.write r))).1 = .submitted false) ∧
    (∀ a, (call c s (.receive a)).1 = .received false) := by
  simp [call, plan, closed]

/-- No event can consume an unbounded queue of notices: there are three
failure cells, one send-completion bit and one disposal bit. Data and end
events consume the receiving direction's finite pending work. -/
def State.pending (s : State) : Nat :=
  Transfer.pending s.recv +
  (if s.notices.failure.isSome then 1 else 0) +
  (if s.notices.readFailure.isSome then 1 else 0) +
  (if s.notices.writeFailure.isSome then 1 else 0) +
  (if s.notices.writeReported then 0 else 1) +
  (if s.notices.closed then 0 else 1)

theorem pull_decreases {c : Config} {s : State} {e : Event}
    (out : (call c s .pull).1 = .event (some e)) :
    (call c s .pull).2.pending < s.pending := by
  simp only [call, plan] at out ⊢
  split
  · simp_all
  · rename_i hopen
    split
    · rename_i why hf
      dsimp only [State.pending, Plan.apply, optionalCall]
      simp only [hf, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
      omega
    · split
      · rename_i why hf
        dsimp only [State.pending, Plan.apply, optionalCall]
        simp only [hf, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
        omega
      · split
        · rename_i why hf
          dsimp only [State.pending, Plan.apply, optionalCall]
          simp only [hf, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
          omega
        · split
          · rename_i ready
            have hw : s.notices.writeReported = false := by
              have hh : (s.send.ended = true ∧ s.send.failed = false) ∧
                  s.notices.writeReported = false := by simpa using ready
              exact hh.2
            dsimp only [State.pending, Plan.apply, optionalCall]
            simp only [hw, Bool.false_eq_true, ↓reduceIte]
            omega
          · split
            · have hc : s.notices.closed = false := by simpa using hopen
              dsimp only [State.pending, Plan.apply, optionalCall, Transfer.call, Transfer.pending]
              simp only [hc, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_add]
              omega
            · have hn : (Transfer.call c.recv s.recv .pull).1 ≠ .idle := by
                intro hi
                simp_all [receiveEvent]
              have hd := Transfer.pull_decreases hn
              dsimp only [State.pending, Plan.apply, optionalCall]
              omega

inductive Run (c : Config) : State → List (Input × Output) → State → Prop
  | nil {s} : Run c s [] s
  | cons {s i o next rest last} : call c s i = (o, next) →
      Run c next rest last → Run c s ((i, o) :: rest) last

def holds (c : Config) (s : State) : Bool :=
  match (call c s .pull).1 with
  | .event (some _) => true
  | _ => false

theorem pull_output (c : Config) (s : State) :
    ∃ e, (call c s .pull).1 = .event e := by
  simp only [call, plan]
  repeat' first | split | exact ⟨_, rfl⟩

theorem finite_drain (c : Config) (s : State) :
    ∃ (es : List Event) (t : State), Run c s (es.map fun e => (.pull, .event (some e))) t ∧
      es.length ≤ s.pending ∧ holds c t = false := by
  obtain ⟨ev, he⟩ := pull_output c s
  cases ev with
  | none => exact ⟨[], s, .nil, Nat.zero_le _, by simp [holds, he]⟩
  | some e =>
    obtain ⟨es, t, run, length, empty⟩ := finite_drain c (call c s .pull).2
    refine ⟨e :: es, t, .cons ?_ run, ?_, empty⟩
    · exact Prod.ext he rfl
    · have := pull_decreases he
      simp only [List.length_cons]; omega
termination_by s.pending
decreasing_by exact pull_decreases he

def State.sendPending (s : State) : Nat :=
  Transfer.pending s.send + if s.notices.disposal then 1 else 0

theorem transmit_decreases {c : Config} {s : State} {w : Wire}
    (out : (call c s .transmit).1 = .wire (some w)) :
    (call c s .transmit).2.sendPending < s.sendPending := by
  simp only [call, plan] at out ⊢
  split
  · rename_i disposing
    simp [State.sendPending, Plan.apply, optionalCall, disposing]
  · split
    · simp_all
    · have hn : (Transfer.call c.send s.send .pull).1 ≠ .idle := by
        intro hi
        simp_all [sendWire]
      have hd := Transfer.pull_decreases hn
      dsimp only [State.sendPending, Plan.apply, optionalCall]
      omega

def holdsWire (c : Config) (s : State) : Bool :=
  match (call c s .transmit).1 with
  | .wire (some _) => true
  | _ => false

theorem transmit_output (c : Config) (s : State) :
    ∃ w, (call c s .transmit).1 = .wire w := by
  simp only [call, plan]
  repeat' first | split | exact ⟨_, rfl⟩

theorem finite_flush (c : Config) (s : State) :
    ∃ (ws : List Wire) (t : State), Run c s (ws.map fun w => (.transmit, .wire (some w))) t ∧
      ws.length ≤ s.sendPending ∧ holdsWire c t = false := by
  obtain ⟨ev, he⟩ := transmit_output c s
  cases ev with
  | none => exact ⟨[], s, .nil, Nat.zero_le _, by simp [holdsWire, he]⟩
  | some w =>
    obtain ⟨ws, t, run, length, empty⟩ := finite_flush c (call c s .transmit).2
    refine ⟨w :: ws, t, .cons ?_ run, ?_, empty⟩
    · exact Prod.ext he rfl
    · have := transmit_decreases he
      simp only [List.length_cons]; omega
termination_by s.sendPending
decreasing_by exact transmit_decreases he

/-- A live sender blocked by its local storage has bytes available to
the transport. There is no request/grant handshake to wait for. The
transport must separately supply Room before taking those bytes. -/
theorem write_blocked_has_output {c : Config} {s : State}
    (valid : c.send.Valid) (notClosed : s.notices.closed = false)
    (notFinished : s.send.ending = none) (notFailed : s.send.failed = false)
    (blocked : ¬ roomWrite c s) : holdsWire c s = true := by
  have hb : ¬ Ownership.room c.send (Transfer.footprints s.send.queue) := by
    intro hr
    exact blocked ⟨notClosed, notFinished, notFailed, hr⟩
  obtain ⟨r, rest, hq⟩ := Ownership.blocked_has_output valid hb
  cases hqueue : s.send.queue with
  | nil => simp [Transfer.footprints, hqueue] at hq
  | cons span tail =>
    cases hd : s.notices.disposal <;>
      simp [holdsWire, call, plan, notClosed, Transfer.call, hqueue, sendWire, hd]

/-- Receive storage refusal also has an enabled event. Failure and close
notices may precede it; each is bounded and the drain proof covers them. -/
theorem read_blocked_has_output {c : Config} {s : State}
    (valid : c.recv.Valid) (notClosed : s.notices.closed = false)
    (notFinished : s.recv.ending = none) (notFailed : s.recv.failed = false)
    (blocked : ¬ roomReceive c s) : holds c s = true := by
  have hb : ¬ Ownership.room c.recv (Transfer.footprints s.recv.queue) := by
    intro hr
    exact blocked ⟨notClosed, notFinished, notFailed, hr⟩
  obtain ⟨r, rest, hq⟩ := Ownership.blocked_has_output valid hb
  cases hqueue : s.recv.queue with
  | nil => simp [Transfer.footprints, hqueue] at hq
  | cons span tail =>
    have he : ∃ e, (call c s .pull).1 = .event (some e) := by
      simp only [call, plan, notClosed, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      all_goals first | exact ⟨_, rfl⟩ | simp [Transfer.call, hqueue, receiveEvent]
    obtain ⟨e, he⟩ := he
    simp [holds, he]

def State.ClosedEmpty (s : State) : Prop :=
  s.notices.closed = true → s.send.queue = [] ∧ s.recv.queue = []

theorem call_closed_empty {c : Config} {s : State}
    (hs : Transfer.Fits c.send s.send) (hc : s.ClosedEmpty) (i : Input) :
    (call c s i).2.ClosedEmpty := by
  cases i with
  | submit command =>
    cases command <;> simp only [call, plan]
    all_goals repeat' split
    all_goals simp_all [State.ClosedEmpty, Plan.apply, optionalCall]
  | receive arrival =>
    simp only [call, plan]
    split
    · exact hc
    · cases arrival <;> simp [Plan.apply, State.ClosedEmpty, optionalCall]
      all_goals repeat' split
      all_goals simp_all
  | transmit =>
    simp only [call, plan]
    split
    · exact hc
    · split
      · exact hc
      · simp_all [State.ClosedEmpty, Plan.apply, optionalCall]
  | pull =>
    simp only [call, plan]
    split
    · exact hc
    · repeat' split
      all_goals simp_all [State.ClosedEmpty, Plan.apply, optionalCall, Transfer.call]
      rename_i ready
      rcases ready.2 with ended | failed
      · exact (hs.2.2 ended).1
      · exact hs.2.1 failed

theorem Traced.closed_empty {c : Config} {s : State} {h : History}
    (run : Traced c s h) : s.ClosedEmpty := by
  induction run with
  | initial => simp [State.ClosedEmpty]
  | step i prev ih => exact call_closed_empty prev.directions.1.invariant.1 ih i

/-- Owned ranges already handed to the user impose no retirement debt.
The remaining lower disposal request must still be handed to the transport
owner. Its protocol-specific lifetime can outlive this service instance. -/
def State.retirable (s : State) : Bool := s.notices.closed && !s.notices.disposal

theorem retirement_empty {c : Config} {s : State} {h : History}
    (run : Traced c s h) (retire : s.retirable = true) :
    s.send.queue = [] ∧ s.recv.queue = [] := by
  have closed : s.notices.closed = true := by
    have hh : s.notices.closed = true ∧ s.notices.disposal = false := by
      simpa [State.retirable] using retire
    exact hh.1
  exact run.closed_empty closed

#print axioms memory
#print axioms delivered_prefix
#print axioms ended_complete
#print axioms paired_cleanEnd
#print axioms refused_write_unchanged
#print axioms finite_drain
#print axioms finite_flush
#print axioms observed_end_complete
#print axioms read_blocked_has_output
#print axioms write_blocked_has_output
#print axioms retirement_empty

end ByteStream.Service
