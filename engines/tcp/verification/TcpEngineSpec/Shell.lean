import TcpEngineSpec.Room
import TcpEngineSpec.EStamp
import TcpEngineSpec.Carried
import Machine

/-!
The TCP machine (Fable's completion plan, "The machine"): one connection
as core's two-way machine (`Machines.Spec`), over spec-level items, in the
order the Rust engine runs a step (`engines/tcp/src/lib.rs`, `SM::step`):

1. read whether the step has room for input (`roomBelow`, `roomAbove`);
2. bring the clock to the caller's time, never past `horizon - 1`, polling
   each due timer while the engine's own work has room, at most `polls`
   times (`Clock`);
3. take inputs, the first with the room read in 1, each later one with room
   after the one before (`TakeBelow`, `TakeAbove`);
4. if a poll ran or an input was taken, or a settle is owed and has room,
   settle: end a pending batch, send, deliver (`Settle`), and answer that
   the step did something.

`Spec.ofTransitions` does not fit: it runs the tick after the takes.

Only the definitions are here. `ShellLaws.lean` (open) proves `Laws` and
`Progress`; see HANDOFF.md. A blocked timer is no step at all
(`Clock.stall`): the spec's `TimerAdvance.blocked`, which moves the clock,
is not used (plan, spec issue E2).
-/

namespace TcpSpec

open Machines Aeneas.Std

/-- What IP gives (`types::Below`), as spec items. -/
inductive Below where
  | segment (a : Arrival)
  | icmp (e : IcmpError)
  | pathMtu (mtu : Nat)
  | probePath (mtu : Nat)
  | illegalOptions

/-- What the application asks (`types::Command`), as spec items. -/
inductive Command where
  | activeOpen (broadcastRemote : Bool)
  | passiveOpen
  | request (syn : Arrival) (wait : Tick)
  | accept
  | reject
  | write (span : ByteStream.Service.Range) (urgent : Bool)
  | close
  | abort
  | setNagle (on : Bool)
  | setThresholds (r1 : Nat) (r2 : Option Tick)
  | setSynTimeout (d : Tick)
  | setUserTimeout (d : Tick)
  | holdWindow (on : Bool)
  | setKeepAlive (on : Bool) (idle interval : Tick) (limit : Nat)
  | setReports (on : Bool)
  | setDiffserv (v : UInt8)
  | setTtl (v : UInt8)
  | setSourceRoute (route : List Nat)
  | status
  | urgentStatus
  | recover

/-- The spec event of an input from IP, with the ISS the engine draws. -/
def Below.event (iss : Int) : Below → Event
  | .segment a => .segment a iss
  | .icmp e => .icmp e
  | .pathMtu mtu => .pathMtu mtu
  | .probePath mtu => .probePath mtu
  | .illegalOptions => .illegalOptions

/-- Whether an input from IP is a segment. -/
def Below.isSegment : Below → Bool
  | .segment _ => true
  | _ => false

/-- The spec event of a command, with the ISS the engine draws. -/
def Command.event (iss : Int) : Command → Event
  | .activeOpen b => .activeOpen iss b
  | .passiveOpen => .passiveOpen
  | .request syn wait => .request syn wait
  | .accept => .accept iss
  | .reject => .reject
  | .write span urgent => .write span urgent
  | .close => .close
  | .abort => .reset
  | .setNagle on => .setNagle on
  | .setThresholds r1 r2 => .setThresholds r1 r2
  | .setSynTimeout d => .setSynTimeout d
  | .setUserTimeout d => .setUserTimeout d
  | .holdWindow on => .holdWindow on
  | .setKeepAlive on idle interval limit => .setKeepAlive on idle interval limit
  | .setReports on => .setReports on
  | .setDiffserv v => .setDiffserv v
  | .setTtl v => .setTtl v
  | .setSourceRoute route => .setSourceRoute route
  | .status => .status
  | .urgentStatus => .urgentStatus
  | .recover => .recover

/-- The machine state: the engine, the choices it was built with (they
never change), whether a settle is owed, and the ghost trace of what it
took and gave. -/
structure Shell where
  engine : Engine
  choice : Choice
  owed : Bool := false
  trace : Trace Below Effect Command IpOutput := ⟨[], [], [], []⟩

/-- The clock's target for a step at `now`: never behind the clock, never
past the last value inside the domain (the Rust `control::LAST`). -/
def target (clock now : Tick) : Tick := min (max clock now) (horizon - 1)

/-- Decision 1, fail closed: whatever time the caller gives, the target is
inside the domain. -/
theorem target_lt_horizon (clock now : Tick) : target clock now < horizon :=
  Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_one_lt (by unfold horizon; decide))

/-- The clock never runs backwards while it is inside the domain. -/
theorem le_target {clock : Tick} (now : Tick) (inside : clock < horizon) :
    clock ≤ target clock now :=
  Nat.le_min.mpr ⟨Nat.le_max_left _ _, Nat.le_sub_one_of_lt inside⟩

/-- Inside the domain, the target is the caller's time or the clock. -/
theorem target_eq {clock now : Tick} (inside : clock < horizon) (caller : now < horizon) :
    target clock now = max clock now :=
  Nat.min_eq_left (Nat.le_sub_one_of_lt (Nat.max_lt.mpr ⟨inside, caller⟩))

/-- The clock part of a step: up to `n` polls at `target`, each with room
for the engine's own work. -/
inductive Clock (k : Reserve) (c : Choice) : Nat → Engine → Tick → Bool → Engine → Prop
  | rest {n s target} (clear : ∀ d ∈ deadlines s.tcb, target < d) :
      Clock k c (n + 1) s target false { s with tcb := advance s.tcb target }
  | stall {n s target d} (earliest : nextDeadline s.tcb = some d) (due : d ≤ target)
      (full : ¬ s.WorkRoom k) : Clock k c (n + 1) s target false s
  | service {n s target d did s'} (earliest : nextDeadline s.tcb = some d) (due : d ≤ target)
      (room : s.WorkRoom k)
      (more : Clock k c n (enqueue s (step s.tcb c target .poll)) target did s') :
      Clock k c (n + 1) s target true s'
  | out {s target} : Clock k c 0 s target false s

/-- One input from below at the engine's clock. Anything but a segment
first ends a pending batch (the Rust `below_event`). -/
def TakeBelow (src : IssSource) (c : Choice) (a : Engine) (x : Below) (a' : Engine) : Prop :=
  ∃ iss, (x.event iss).freshIss (src.forPair a.pair) a.tcb.now ∧
    (x.event iss).IssInCycle ∧
    let a₁ := if a.tcb.batchPending && !x.isSegment
      then enqueue a (step a.tcb c a.tcb.now .finishBatch) else a
    a' = enqueue a₁ (step a₁.tcb c a₁.tcb.now (x.event iss))

/-- One command at the engine's clock (the Rust `command_event`). -/
def TakeAbove (src : IssSource) (c : Choice) (a : Engine) (x : Command) (a' : Engine) : Prop :=
  ∃ iss, (x.event iss).freshIss (src.forPair a.pair) a.tcb.now ∧
    (x.event iss).IssInCycle ∧
    a' = enqueue a (step a.tcb c a.tcb.now (x.event iss))

/-- The congestion state a send starts from (`dispatch`'s idle restart). -/
def restarted (t : Tcb) (c : Choice) : Tcb :=
  { t with congestion := idleRestart t.congestion c (t.now - t.lastSentAt) t.rtt.rto }

/-- The count the engine dispatches: as much as both windows and one
segment allow (the Rust `dispatch_count`; the same expression as `poll`'s
override branch). -/
def ownCount (t : Tcb) (c : Choice) : Nat :=
  let u := restarted t c
  min (u.sndUna + ((min u.sndWindow (u.congestion.cwnd + limitedTransmit u.congestion) : Nat) : Int)
      - u.sndNext).toNat (min u.unsent.length (payloadLimit u))

/-- Whether that dispatch would send text or the FIN (the Rust
`dispatch_would`). -/
def ownWould (t : Tcb) (c : Choice) : Prop :=
  finReady t = true ∨ (sending (restarted t c) = true ∧ mayDispatch (restarted t c) (ownCount t c))

/-- Dispatches while the engine's count would send and its own work has
room; a dispatch that does not move SND.NXT ends the loop. -/
inductive Sends (k : Reserve) (c : Choice) : Engine → Engine → Prop
  | stop {s} (idle : ¬ (s.WorkRoom k ∧ ownWould s.tcb c)) : Sends k c s s
  | grew {s s'} (room : s.WorkRoom k) (would : ownWould s.tcb c)
      (grew : s.tcb.sndNext < (enqueue s (step s.tcb c s.tcb.now (.dispatch (ownCount s.tcb c)))).tcb.sndNext)
      (more : Sends k c (enqueue s (step s.tcb c s.tcb.now (.dispatch (ownCount s.tcb c)))) s') :
      Sends k c s s'
  | flat {s} (room : s.WorkRoom k) (would : ownWould s.tcb c)
      (flat : ¬ s.tcb.sndNext <
        (enqueue s (step s.tcb c s.tcb.now (.dispatch (ownCount s.tcb c)))).tcb.sndNext) :
      Sends k c s (enqueue s (step s.tcb c s.tcb.now (.dispatch (ownCount s.tcb c))))

/-- Deliveries while `Deliverable` and the engine's own work has room. -/
inductive Delivers (k : Reserve) (c : Choice) : Engine → Engine → Prop
  | stop {s} (idle : ¬ (Deliverable s.tcb ∧ s.WorkRoom k)) : Delivers k c s s
  | deliver {s s'} (ready : Deliverable s.tcb) (room : s.WorkRoom k)
      (more : Delivers k c (enqueue s (step s.tcb c s.tcb.now .deliver)) s') : Delivers k c s s'

/-- `finishBatch` if pending, then `Sends` unless quiet (RFC 9293 section
3.4.3), then `Delivers`. `owed` afterwards says it stopped for room with
work left. -/
def Settle (k : Reserve) (s s' : Shell) : Prop :=
  let c := s.choice
  let e₁ := if s.engine.tcb.batchPending = true
    then enqueue s.engine (step s.engine.tcb c s.engine.tcb.now .finishBatch) else s.engine
  let quiet := e₁.tcb.quietUntil.any (fun d => decide (e₁.tcb.now < d))
  ∃ e₂ e₃, (if quiet then e₂ = e₁ else Sends k c e₁ e₂) ∧ Delivers k c e₂ e₃ ∧
    s'.engine = e₃ ∧ s'.choice = s.choice ∧ s'.trace = s.trace ∧
    (s'.owed = true ↔ ¬ e₃.WorkRoom k ∧
      (e₃.tcb.unsent ≠ [] ∨ finReady e₃.tcb = true ∨ Deliverable e₃.tcb))

/-- Inputs taken one after another, each with room for input before it. -/
inductive Takes {X : Type} (k : Reserve) (T : Engine → X → Engine → Prop) :
    Engine → List X → Engine → Prop
  | nil {s} : Takes k T s [] s
  | cons {s s₁ s' x xs} (room : ¬ s.Spent ∧ s.Room k) (take : T s x s₁)
      (more : Takes k T s₁ xs s') : Takes k T s (x :: xs) s'

/-- A step: the clock, then the inputs (the first with the room read
before the clock moved), then the settle when anything ran or one is owed.
`room` is the room for the first input as read at the step's start. -/
def StepWith {X : Type} (k : Reserve) (room : Shell → Prop) (T : Engine → X → Engine → Prop)
    (s : Shell) (now : U64) (xs : List X) (did : Bool) (s' : Shell) : Prop :=
  ∃ ticked e₁ e₂, Clock k s.choice k.polls s.engine (target s.engine.tcb.now now.val) ticked e₁ ∧
    (match xs with
      | [] => e₂ = e₁
      | x :: rest => room s ∧ ∃ m, T e₁ x m ∧ Takes k T m rest e₂) ∧
    let mid := { s with engine := e₂ }
    let ran := ticked = true ∨ xs ≠ [] ∨ (s.owed = true ∧ e₂.WorkRoom k)
    (ran → did = true ∧ Settle k mid s') ∧ (¬ ran → did = false ∧ s' = mid)

/-- The machine's wake, as the Rust `wake_at` answers it: none without
room for its own work (which includes a spent machine); now when a settle
is owed or a deadline
is at or before the clock; the deadline when it is inside the domain;
none for a deadline that never comes. -/
noncomputable def wake (k : Reserve) (s : Shell) : Option U64 := by
  classical
  exact if ¬ s.engine.WorkRoom k then none
    else if s.owed = true then some 0#u64
    else match nextDeadline s.engine.tcb with
      | none => none
      | some d => if d ≤ s.engine.tcb.now then some 0#u64
          else if d < horizon then some ⟨BitVec.ofNat 64 d⟩ else none

/-- A pull of the application's notices: `drainUser`. -/
def upOut : Outlet Shell Effect where
  K := Nat
  rank := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩
  measure s := s.engine.userQueue.length
  give s o s' := o = s.engine.userQueue.head? ∧
    s' = { s with engine := { s.engine with userQueue := s.engine.userQueue.drop 1 },
                  trace := { s.trace with up := s.trace.up ++ o.toList } }
  holds s := s.engine.userQueue ≠ []
  some_lt := by
    rintro ⟨e, c, owed, tr⟩ _ x ⟨h, rfl⟩
    cases q : e.userQueue with
    | nil => simp [q] at h
    | cons y ys => simp
  some_holds := by
    rintro ⟨e, c, owed, tr⟩ _ x ⟨h, -⟩
    cases q : e.userQueue with
    | nil => simp [q] at h
    | cons y ys => simp
  none_same := by
    rintro ⟨⟨pair, tcb, ipq, uq, prev, ic, uc, br⟩, c, owed, tr⟩ _ ⟨h, rfl⟩
    cases uq with
    | nil => simp
    | cons y ys => simp at h

/-- A pull of the requests for IP: `drainIp`. -/
def downOut : Outlet Shell IpOutput where
  K := Nat
  rank := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩
  measure s := s.engine.ipQueue.length
  give s o s' := o = s.engine.ipQueue.head? ∧
    s' = { s with engine := { s.engine with ipQueue := s.engine.ipQueue.drop 1 },
                  trace := { s.trace with down := s.trace.down ++ o.toList } }
  holds s := s.engine.ipQueue ≠ []
  some_lt := by
    rintro ⟨e, c, owed, tr⟩ _ x ⟨h, rfl⟩
    cases q : e.ipQueue with
    | nil => simp [q] at h
    | cons y ys => simp
  some_holds := by
    rintro ⟨e, c, owed, tr⟩ _ x ⟨h, -⟩
    cases q : e.ipQueue with
    | nil => simp [q] at h
    | cons y ys => simp
  none_same := by
    rintro ⟨⟨pair, tcb, ipq, uq, prev, ic, uc, br⟩, c, owed, tr⟩ _ ⟨h, rfl⟩
    cases ipq with
    | nil => simp
    | cons y ys => simp at h

/-- The socket pair a request for IP names. -/
def IpOutput.pairOf : IpOutput → SocketPair
  | .send p => p.pair
  | .negativeAdvice pair => pair
  | .discoverPath pair => pair
  | .pathAck pair _ => pair

/-- What the machine promises of each request it gives IP: it names the
connection's socket pair, and a send forbids fragmentation (RFC 9293
section 3.9.2, RFC 7323 section 5.7, RFC 1191 section 3; the spec's
`enqueue` sets both). -/
def IpOutput.Promised (pair : SocketPair) (o : IpOutput) : Prop :=
  o.pairOf = pair ∧ ∀ p, o = .send p → p.dontFragment = true

/-- What the machine promises of each result it gives the application: a
range of received text is nonempty, at most the delivery limit, and owns
exactly its octets (RFC 9293 section 3.9.1.3, the shared byte-stream
ownership limits; `Owned.delivered_range_bound` is the per-delivery form).
Other results carry no octets. -/
def Effect.Promised (limit : UInt64) : Effect → Prop
  | .data span => 0 < span.bytes.length ∧ span.bytes.length ≤ limit.toNat ∧
      span.backing = span.bytes.length
  | _ => True

/-- The clauses of the machine's invariant that a TIME-WAIT TCB saved for
reuse (RFC 9293 section 3.6, `Engine.previousTimeWait`) meets, for the
delivery limit `L` and the choice `c`, so that restoring it when the reused
pair goes back to LISTEN keeps them. -/
structure SavedOk (L : UInt64) (c : Choice) (old : Tcb) : Prop where
  timeWait : old.state = .timeWait
  allowed : Allowed old c
  limit : old.deliveryLimit = L
  carried : old.Carried
  limits : PositionLimits old
  within : old.Within 3
  sendSize : old.sendCapacity < 2 ^ 40
  receiveSize : old.receiveCapacity < 2 ^ 32
  words : old.WordsNear

/-- The TCP machine. `start` is the configured engine a run begins from.
Every step records what it took in the ghost trace.

`GuaranteesDown`: every request given to IP names the connection's pair
and, for a send, forbids fragmentation. `GuaranteesUp`: every range of
text given to the application fits the delivery limit it was configured
with. The stronger byte-stream promise (the text given up is the peer's
stream in order) needs the receive-stream invariant and is not stated
here yet; see HANDOFF.md.

A TIME-WAIT TCB saved for reuse (RFC 9293 section 3.6) is held only while
the connection is in SYN-RECEIVED, and it meets the invariant's TCB clauses
(`SavedOk`), so restoring it keeps them.

`Inv` ends with E10 (`EStamp`, RFC 7323 section 4): the timestamp history
holds no record at or below SND.UNA while data is in flight, and each
record above it is an entry end. It is kept by every step
(`StepWith.stamp`, `ShellStamps.lean`), and the engine's poll, which
moves `Rel.stale` forward, needs it. Last come the invariants the cores
read (`Tcb.Carried`, including segment counts, ISS range and SACK safety), which
`Mid` carries through every part of a step, and the machine's two buffer
limits with the counting words near their limit (`Tcb.WordsNear`): one
step grows each word by a bounded amount (`step_grows`, `WordsStep.lean`),
which needs the flight below `sendCapacity + 2` and the ready text below
`receiveCapacity`, and the machine stops when a word nears its limit
(`Engine.Spent`). The limits are those the Rust `valid` refuses past
(`send_capacity >= 1 << 40`, `receive_capacity >= CYCLE`); `init` states
them, and no step writes either capacity. -/
noncomputable def shell (src : IssSource) (k : Reserve) (start : Shell) :
    Machines.Spec Shell Below Effect Command IpOutput where
  init s := s = start ∧ (∃ cfg recovery, s.engine.tcb = initial cfg recovery) ∧
    ValidConfig s.engine.tcb ∧ Allowed s.engine.tcb s.choice ∧ s.engine.Sized k ∧
    s.engine.ipQueue = [] ∧ s.engine.userQueue = [] ∧ s.engine.previousTimeWait = none ∧
    s.owed = false ∧ s.trace = ⟨[], [], [], []⟩ ∧
    s.engine.tcb.sendCapacity < 2 ^ 40 ∧ s.engine.tcb.receiveCapacity < 2 ^ 32
  Inv s := s.engine.Wf ∧ s.engine.Fits ∧ s.engine.Sized k ∧ Allowed s.engine.tcb s.choice ∧
    (∀ old, s.engine.previousTimeWait = some old → s.engine.tcb.state = .synReceived) ∧
    (∀ old, s.engine.previousTimeWait = some old →
      SavedOk start.engine.tcb.deliveryLimit s.choice old) ∧
    s.engine.tcb.batchPending = false ∧
    s.engine.tcb.deferredSegments = [] ∧ s.engine.tcb.now < horizon ∧
    s.engine.pair = start.engine.pair ∧
    s.engine.tcb.deliveryLimit = start.engine.tcb.deliveryLimit ∧
    (∀ o ∈ s.engine.ipQueue ++ s.trace.down, o.Promised start.engine.pair) ∧
    (∀ u ∈ s.engine.userQueue ++ s.trace.up, u.Promised start.engine.tcb.deliveryLimit) ∧
    EStamp s.engine ∧ s.engine.tcb.Carried ∧ PositionLimits s.engine.tcb ∧ s.engine.tcb.Within 3 ∧
    s.engine.tcb.sendCapacity < 2 ^ 40 ∧ s.engine.tcb.receiveCapacity < 2 ^ 32 ∧
    s.engine.tcb.WordsNear
  takeBelow s now xs did s' :=
    ∃ s₁, StepWith k (fun s => ¬ s.engine.Spent ∧ s.engine.Room k) (TakeBelow src s.choice)
      s now xs did s₁ ∧ s' = { s₁ with trace := { s.trace with below := s.trace.below ++ xs } }
  takeAbove s now ws did s' :=
    ∃ s₁, StepWith k (fun s => ¬ s.engine.Spent ∧ s.engine.tcb.batchPending = false ∧
        s.engine.Room k) (TakeAbove src s.choice) s now ws did s₁ ∧
      s' = { s₁ with trace := { s.trace with above := s.trace.above ++ ws } }
  roomBelow s := ¬ s.engine.Spent ∧ s.engine.Room k
  roomAbove s := ¬ s.engine.Spent ∧ s.engine.tcb.batchPending = false ∧ s.engine.Room k
  wake s := wake k s
  spent s := s.engine.Spent
  up := upOut
  down := downOut
  trace s := s.trace
  AssumesBelow _ := True
  AssumesAbove _ := True
  GuaranteesUp us := ∀ u ∈ us, u.Promised start.engine.tcb.deliveryLimit
  GuaranteesDown ds := ∀ d ∈ ds, d.Promised start.engine.pair

end TcpSpec
