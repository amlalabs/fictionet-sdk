import TcpEngineSpec
import TcpEngineSpec.ShellBounds
import TcpEngineSpec.Timers

/-!
# The host engine: `TcpSpec.Host` with a backlog per listener

`TcpSpec.Host` follows RFC 9293 section 3.9.1.1 as written: a passive OPEN
is one listener record, and a SYN turns that record into the SYN-RECEIVED
connection. The host engine keeps a listening endpoint bound across SYNs,
up to a backlog of connections still in SYN-RECEIVED. RFC 9293 section
3.9.1.1 leaves how a listening endpoint waits for its connections to the
implementation, and a SYN that finds no listener with room is processed as
for a closed port (section 3.10.7.1). That choice is stated here, in the
engine spec; the protocol spec stays as written.

Keeping a listener is a receive followed by a passive OPEN of the same
endpoint under a fresh name, the spec's own two steps: the OPEN's `.ok` for
that name is in the user queue, as `Host.open` puts it there. A listener
whose backlog is full is parked: it is not a spec listener record, so a SYN
to its endpoint finds none, and it is opened again (a passive OPEN) once
one of its connections leaves SYN-RECEIVED.

A SYN the host has no room for (no free connection row, or the pair's last
connection still holding what its application has not read) is not taken:
to TCP it is a segment lost on the way, and no step at all.

`HostEngineStep.refines`: every step of the host engine is a finite
sequence of `HostStep`s of the spec host it carries.
-/

namespace TcpSpec

/-- A listening endpoint whose backlog is full: its binding and the
settings it is opened again with. -/
structure Parked where
  binding : Binding
  config : Tcb

/-- The host engine: the spec host, each endpoint's backlog and listening
settings, and the endpoints parked at a full backlog. -/
structure HostEngine where
  host : Host
  backlog : Binding → Nat
  config : Binding → Tcb
  parked : List Parked

/-- The connections a listener on `b` made that are still in
SYN-RECEIVED. -/
def Host.halfOpen (h : Host) (b : Binding) : Nat :=
  (h.connections.filter (fun c =>
    decide (c.listener = some b) && decide (c.engine.tcb.state = .synReceived))).length

/-- A finite sequence of spec host steps, in order. -/
inductive HostSteps (src : IssSource) : Host → Host → Prop where
  | refl (h : Host) : HostSteps src h h
  | step {h h₁ h₂ : Host} (first : HostStep src h h₁) (rest : HostSteps src h₁ h₂) :
      HostSteps src h h₂

theorem HostSteps.trans {src : IssSource} {a b c : Host} (x : HostSteps src a b)
    (y : HostSteps src b c) : HostSteps src a c := by
  induction x with
  | refl => exact y
  | step first _ ih => exact .step first (ih y)

/-- Whether the spec's receive kept a listener on `b`: no connection was
made from it. -/
def Host.listens (h : Host) (b : Binding) : Prop := ∃ l ∈ h.listeners, l.binding = b

/-- Abort the listener's half-open children in their connection-list order. -/
def Host.abortChildren (h : Host) (b : Binding) (choice : Choice) : Host :=
  (h.connections.filter (fun c =>
    decide (c.listener = some b) && decide (c.engine.tcb.state = .synReceived))).foldl
      (fun next c => next.command c.name .reset (2 ^ 32) choice) h

private theorem reset_closed (t : Tcb) (choice : Choice) (now : Tick) :
    (step t choice now .reset).1.state = .closed := by
  simp only [step, quietBlocked, Bool.false_eq_true, ↓reduceIte, stepCore, quiet]
  rw [finalize_state]
  cases state : t.state <;> simp [abort, reject, advance, state, flush]

private theorem enqueue_closed (e : Engine) (result : Tcb × List Effect)
    (closed : result.1.state = .closed) : (enqueue e result).tcb.state = .closed := by
  unfold enqueue
  simp only [closed, reduceCtorEq, and_false, ↓reduceIte]
  apply foldl_keeps (fun out : Engine => out.tcb.state = .closed)
  · intro out effect kept
    cases effect <;> exact kept
  · exact closed

/-- ABORT removes records; it never returns a passive child to LISTEN. -/
theorem Host.command_reset_records (h : Host) (n : Nat) (iss : Int)
    (choice : Choice) :
    (∀ c ∈ (h.command n .reset iss choice).connections, c ∈ h.connections) ∧
    (∀ l ∈ (h.command n .reset iss choice).listeners, l ∈ h.listeners) := by
  unfold Host.command
  split
  next c found =>
    have closed := enqueue_closed c.engine _ (reset_closed c.engine.tcb choice c.engine.tcb.now)
    simp only [Host.collect, closed, reduceCtorEq, decide_true, decide_false,
      Bool.true_or, ↓reduceIte]
    unfold Host.pendIp Host.pendUser
    repeat' split
    all_goals exact ⟨fun _ member => (List.mem_filter.mp member).1, fun _ member => member⟩
  next =>
    split
    · exact ⟨fun _ member => member, fun _ member => member⟩
    next l found =>
      simp only [reset_closed, ↓reduceIte, List.append_nil]
      unfold Host.pendUser
      split <;> exact ⟨fun _ member => member, fun _ member => (List.mem_filter.mp member).1⟩

private theorem reset_keeps_connection (h : Host) (n : Nat) (iss : Int)
    (choice : Choice) (d : Connection) (member : d ∈ h.connections)
    (different : d.name ≠ n) : d ∈ (h.command n .reset iss choice).connections := by
  unfold Host.command
  split
  next c found =>
    have hit : c.name = n := by simpa using List.find?_some found
    have closed := enqueue_closed c.engine _ (reset_closed c.engine.tcb choice c.engine.tcb.now)
    simp only [Host.collect, closed, reduceCtorEq, decide_true, decide_false,
      Bool.true_or, ↓reduceIte]
    unfold Host.pendIp Host.pendUser
    repeat' split
    all_goals exact List.mem_filter.mpr ⟨member, by simpa [hit] using different⟩
  next =>
    split
    · exact member
    next l found =>
      simp only [reset_closed, ↓reduceIte, List.append_nil]
      unfold Host.pendUser
      split <;> exact member

/-- An unrelated connection remains exactly the same through every abort. -/
theorem Host.abortChildren_keeps (h : Host) (binding : Binding)
    (choice : Choice) (d : Connection) (member : d ∈ h.connections)
    (unique : ∀ c ∈ h.connections, c.name = d.name → c = d)
    (past : d.listener ≠ some binding ∨ d.engine.tcb.state ≠ .synReceived) :
    d ∈ (h.abortChildren binding choice).connections := by
  have different : ∀ c ∈ h.connections.filter (fun c =>
      decide (c.listener = some binding) && decide (c.engine.tcb.state = .synReceived)),
      d.name ≠ c.name := by
    intro c selected same
    obtain ⟨inHost, selected⟩ := List.mem_filter.mp selected
    have eq := unique c inHost same.symm
    subst c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at selected
    exact past.elim (fun absent => absent selected.1) (fun absent => absent selected.2)
  unfold Host.abortChildren
  generalize h.connections.filter (fun c =>
      decide (c.listener = some binding) && decide (c.engine.tcb.state = .synReceived)) = cs at *
  clear unique past
  induction cs generalizing h with
  | nil => exact member
  | cons c cs ih =>
    exact ih _ (reset_keeps_connection h c.name (2 ^ 32) choice d member
      (different c (by simp))) (fun x hx => different x (by simp [hx]))

private theorem abortChildren_steps (src : IssSource) (choice : Choice)
    (cs : List Connection) (h : Host) (allowed : HostChoice h choice)
    (batch : ∀ c ∈ h.connections, c.engine.tcb.batchPending = false) :
    HostSteps src h (cs.foldl (fun next c => next.command c.name .reset (2 ^ 32) choice) h) ∧
    HostChoice (cs.foldl (fun next c => next.command c.name .reset (2 ^ 32) choice) h) choice ∧
    (∀ c ∈ (cs.foldl (fun next c => next.command c.name .reset (2 ^ 32) choice) h).connections,
      c.engine.tcb.batchPending = false) := by
  induction cs generalizing h with
  | nil => exact ⟨.refl _, allowed, batch⟩
  | cons c cs ih =>
    have subset := h.command_reset_records c.name (2 ^ 32) choice
    have nextAllowed : HostChoice (h.command c.name .reset (2 ^ 32) choice) choice :=
      ⟨fun d member => allowed.1 d (subset.1 d member),
        fun l member => allowed.2 l (subset.2 l member)⟩
    have nextBatch := fun d member => batch d (subset.1 d member)
    obtain ⟨rest, lastAllowed, lastBatch⟩ := ih _ nextAllowed nextBatch
    exact ⟨.step (.command _ c.name .reset (2 ^ 32) choice rfl allowed
      (by intros; trivial) (fun d member => Or.inl (batch d member))
      (by rintro l _ _ ⟨span, urgent, impossible⟩; cases impossible) trivial
      (by rintro l _ _ ⟨span, urgent, impossible⟩; cases impossible)) rest,
      lastAllowed, lastBatch⟩

/-- The host engine's steps. -/
inductive HostEngineStep (src : IssSource) : HostEngine → HostEngine → Prop where
  /-- A segment that makes no connection from a listener: the spec's
  receive as it is (a connection's segment; a closed port; a segment the
  spec drops for its destination, envelope or quiet time; a reset, an
  acknowledgment or other text LISTEN answers and stays listening). -/
  | receive (e : HostEngine) (i : Incoming) (iss : Int) (choice : Choice)
      (allowed : HostChoice e.host choice)
      (freshIss : e.host.ReceiveFresh src i iss)
      (cycle : (Event.segment i.arrival iss).IssInCycle)
      (keeps : ∀ l, e.host.connectionFor i = none → e.host.listenerFor i = some l →
        (e.host.receive i iss choice).listens l.binding) :
      HostEngineStep src e { e with host := e.host.receive i iss choice }
  /-- RFC 9293 sections 3.9.1.1 and 3.10.7.2: a SYN to a listener whose
  backlog still has room after it: the spec's receive makes the connection,
  and a passive OPEN under the fresh name `fresh` keeps the endpoint
  listening. -/
  | accept (e : HostEngine) (i : Incoming) (iss : Int) (choice : Choice) (l : Listener) (fresh : Nat)
      (allowed : HostChoice e.host choice)
      (freshIss : e.host.ReceiveFresh src i iss)
      (cycle : (Event.segment i.arrival iss).IssInCycle)
      (noConn : e.host.connectionFor i = none) (found : e.host.listenerFor i = some l)
      (made : ¬ (e.host.receive i iss choice).listens l.binding)
      (room : (e.host.receive i iss choice).halfOpen l.binding < e.backlog l.binding)
      (settings : ValidConfig (e.config l.binding))
      (openAllowed : Allowed (e.config l.binding) choice) :
      HostEngineStep src e { e with
        host := (e.host.receive i iss choice).open fresh l.binding false
          (e.config l.binding) (2 ^ 32) choice }
  /-- The same SYN when it fills the backlog: the endpoint is parked. -/
  | fill (e : HostEngine) (i : Incoming) (iss : Int) (choice : Choice) (l : Listener)
      (allowed : HostChoice e.host choice)
      (freshIss : e.host.ReceiveFresh src i iss)
      (cycle : (Event.segment i.arrival iss).IssInCycle)
      (noConn : e.host.connectionFor i = none) (found : e.host.listenerFor i = some l)
      (made : ¬ (e.host.receive i iss choice).listens l.binding)
      (full : e.backlog l.binding ≤ (e.host.receive i iss choice).halfOpen l.binding) :
      HostEngineStep src e { e with
        host := e.host.receive i iss choice,
        parked := e.parked ++ [⟨l.binding, e.config l.binding⟩] }
  /-- A parked endpoint whose backlog has room again listens again: a
  passive OPEN under the fresh name `fresh`. -/
  | unpark (e : HostEngine) (p : Parked) (fresh : Nat) (choice : Choice)
      (member : p ∈ e.parked) (room : e.host.halfOpen p.binding < e.backlog p.binding)
      (settings : ValidConfig p.config) (openAllowed : Allowed p.config choice) :
      HostEngineStep src e { e with
        host := e.host.open fresh p.binding false p.config (2 ^ 32) choice,
        parked := e.parked.filter (fun q => q.binding != p.binding) }
  /-- RFC 9293 section 3.10.7.3: a passive connection reset in SYN-RECEIVED
  returns to LISTEN, and `Host.collect` restores its listener record while
  the endpoint already listens under another name. The host engine keeps
  one record an endpoint: the other is closed, a CLOSE in LISTEN (its
  `.error .closing` and `.closed` are in the user queue, as `Host.command`
  puts them there). -/
  | release (e : HostEngine) (l : Listener) (choice : Choice)
      (member : l ∈ e.host.listeners)
      (other : ∃ l' ∈ e.host.listeners, l'.name ≠ l.name ∧ l'.binding = l.binding)
      (allowed : HostChoice e.host choice)
      (batch : ∀ c ∈ e.host.connections, c.engine.tcb.batchPending = false) :
      HostEngineStep src e { e with host := e.host.command l.name .close (2 ^ 32) choice }
  /-- A restored listener record on a parked endpoint: the endpoint listens
  again, so it is no longer parked. No spec step. -/
  | adopt (e : HostEngine) (p : Parked) (member : p ∈ e.parked)
      (listens : e.host.listens p.binding) :
      HostEngineStep src e { e with parked := e.parked.filter (fun q => q.binding != p.binding) }
  /-- ABORT each half-open child, then CLOSE the listening record and
  forget the parked binding. -/
  | unbind (e : HostEngine) (l : Listener) (choice : Choice)
      (member : l ∈ e.host.listeners)
      (allowed : HostChoice e.host choice)
      (batch : ∀ c ∈ e.host.connections, c.engine.tcb.batchPending = false) :
      HostEngineStep src e { e with
        host := (e.host.abortChildren l.binding choice).command l.name .close (2 ^ 32) choice,
        parked := e.parked.filter (fun p => p.binding != l.binding) }
  /-- At a parked endpoint there is no listening record left to close. -/
  | unbindParked (e : HostEngine) (p : Parked) (choice : Choice)
      (member : p ∈ e.parked) (absent : ¬ e.host.listens p.binding)
      (allowed : HostChoice e.host choice)
      (batch : ∀ c ∈ e.host.connections, c.engine.tcb.batchPending = false) :
      HostEngineStep src e { e with
        host := e.host.abortChildren p.binding choice,
        parked := e.parked.filter (fun q => q.binding != p.binding) }
  /-- An unbind that waits: the half-open children in `cs`, in their
  connection-list order, take their ABORT; the others had no room for it
  yet, so the endpoint stays bound and the unbind is offered again on a
  later step, where `unbind` or `unbindParked` ends it (the Rust
  `TcpHost::unbinding`, T0 04:52). -/
  | unbindWaiting (e : HostEngine) (b : Binding) (cs : List Connection) (choice : Choice)
      (bound : e.host.listens b ∨ ∃ p ∈ e.parked, p.binding = b)
      (children : cs.Sublist (e.host.connections.filter (fun c =>
        decide (c.listener = some b) && decide (c.engine.tcb.state = .synReceived))))
      (allowed : HostChoice e.host choice)
      (batch : ∀ c ∈ e.host.connections, c.engine.tcb.batchPending = false) :
      HostEngineStep src e { e with
        host := cs.foldl (fun next c => next.command c.name .reset (2 ^ 32) choice) e.host }
  /-- `HostStep.open`, at the host the engine carries. -/
  | «open» (e : HostEngine) («name» : Nat) (binding : Binding) (active : Bool) (config : Tcb)
      (iss : Int) (choice : Choice)
      (settings : ValidConfig config) (allowed : Allowed config choice)
      (fresh : e.host.OpenFresh src binding active iss)
      (cycle : active = true → (Event.activeOpen iss false).IssInCycle) :
      HostEngineStep src e { e with host := e.host.open «name» binding active config iss choice }
  /-- `HostStep.command`, at the host the engine carries. -/
  | command (e : HostEngine) («name» : Nat) (ev : Event) (iss : Int) (choice : Choice)
      (kind : commandEvent ev = true) (allowed : HostChoice e.host choice)
      (eventFresh : ∀ c ∈ e.host.connections, c.name = «name» →
        ev.freshIss (src.forPair c.engine.pair) c.engine.tcb.now)
      (batch : ∀ c ∈ e.host.connections, c.engine.tcb.batchPending = false ∨ ev = .finishBatch)
      (fresh : e.host.CommandFresh src «name» ev iss) (cycle : ev.IssInCycle)
      (openCycle : ∀ l, e.host.connections.find? (fun c => c.name == «name») = none →
        e.host.listeners.find? (fun old => old.name == «name») = some l →
        (∃ span urgent, ev = .write span urgent) →
        (Event.activeOpen iss false).IssInCycle) :
      HostEngineStep src e { e with host := e.host.command «name» ev iss choice }
  /-- `HostStep.icmp`, at the host the engine carries. -/
  | icmp (e : HostEngine) (pair : SocketPair) (error : IcmpError) (choice : Choice)
      (allowed : HostChoice e.host choice)
      (batch : ∀ c ∈ e.host.connections, c.engine.tcb.batchPending = false) :
      HostEngineStep src e { e with host := e.host.icmp pair error choice }
  /-- `HostStep.pathMtu`, at the host the engine carries. -/
  | pathMtu (e : HostEngine) (pair : SocketPair) (mtu : Nat) (choice : Choice)
      (allowed : HostChoice e.host choice)
      (batch : ∀ c ∈ e.host.connections, c.engine.pair = pair →
        c.engine.tcb.batchPending = false) :
      HostEngineStep src e { e with host := (e.host.connections.foldl (fun updated c =>
        if c.engine.pair = pair then updated.collect { c with
          engine := enqueue c.engine (step c.engine.tcb choice c.engine.tcb.now (.pathMtu mtu)) }
        else updated)
        { e.host with ip := { e.host.ip with pathMtu := fun destination =>
          if destination = pair then mtu else e.host.ip.pathMtu destination } }) }
  /-- `HostStep.advance`, at the host the engine carries. -/
  | advance (e : HostEngine) (milliseconds : Nat) :
      HostEngineStep src e { e with host := { e.host with
        now := e.host.now + milliseconds,
        listeners := e.host.listeners.map (fun l => { l with
          tcb := advance l.tcb (e.host.now + milliseconds) }) } }
  /-- `HostStep.tick`, at the host the engine carries. -/
  | tick (e : HostEngine) (c : Connection) (target : Tick) (last : Engine)
      (member : c ∈ e.host.connections) (batch : c.engine.tcb.batchPending = false)
      (forward : c.engine.tcb.now ≤ target) (reached : target ≤ e.host.now)
      (timers : TimerAdvance c.engine target last) :
      HostEngineStep src e { e with host := e.host.collect { c with engine := last } }
  /-- `HostStep.probePath`, at the host the engine carries. -/
  | probePath (e : HostEngine) (c : Connection) (mtu : Nat) (choice : Choice)
      (member : c ∈ e.host.connections) (allowed : Allowed c.engine.tcb choice)
      (batch : c.engine.tcb.batchPending = false) :
      HostEngineStep src e { e with host := e.host.collect { c with
        engine := enqueue c.engine (step c.engine.tcb choice c.engine.tcb.now (.probePath mtu)) } }
  /-- `HostStep.recover`, at the host the engine carries. The listener
  table goes with the listeners, parked endpoints included (the Rust
  `recover` empties it). -/
  | recover (e : HostEngine) :
      HostEngineStep src e { e with
        host := { e.host with
          connections := [], listeners := [], ipPending := [],
          quietUntil := some (e.host.now + seconds 120) },
        parked := [] }
  /-- `HostStep.illegalOptions`, at the host the engine carries. -/
  | illegalOptions (e : HostEngine) (c : Connection) (choice : Choice)
      (member : c ∈ e.host.connections) (allowed : Allowed c.engine.tcb choice)
      (batch : c.engine.tcb.batchPending = false) :
      HostEngineStep src e { e with host := e.host.collect { c with
        engine := enqueue c.engine (step c.engine.tcb choice c.engine.tcb.now .illegalOptions) } }
  /-- `HostStep.drainIp`, at the host the engine carries. -/
  | drainIp (e : HostEngine) (c : Connection) (member : c ∈ e.host.connections) :
      HostEngineStep src e { e with
        host := e.host.mapConnection c.name (fun x => { x with ipQueue := x.ipQueue.drop 1 }) }
  /-- `HostStep.drainIpPending`, at the host the engine carries. -/
  | drainIpPending (e : HostEngine) (i : Nat) (lt : i < e.host.ipPending.length) :
      HostEngineStep src e { e with
        host := { e.host with ipPending := dropPendingIpAt e.host.ipPending i } }
  /-- `HostStep.drainUser`, at the host the engine carries. -/
  | drainUser (e : HostEngine) (c : Connection) (member : c ∈ e.host.connections) :
      HostEngineStep src e { e with
        host := e.host.mapConnection c.name (fun x => { x with userQueue := x.userQueue.drop 1 }) }
  /-- `HostStep.drainUserPending`, at the host the engine carries. -/
  | drainUserPending (e : HostEngine) (i : Nat) (lt : i < e.host.userPending.length) :
      HostEngineStep src e { e with
        host := { e.host with userPending := dropHeadAt e.host.userPending i } }

/-- Every host engine step is a finite run of spec host steps of the
host it carries. -/
theorem HostEngineStep.refines {src : IssSource} {e e' : HostEngine}
    (s : HostEngineStep src e e') : HostSteps src e.host e'.host := by
  cases s with
  | receive i iss choice allowed fresh cycle _ =>
    exact .step (.receive _ i iss choice allowed fresh cycle) (.refl _)
  | accept i iss choice l fresh allowed freshIss cycle _ _ _ _ settings openAllowed =>
    exact .step (.receive _ i iss choice allowed freshIss cycle)
      (.step (.open _ fresh l.binding false _ (2 ^ 32) choice settings openAllowed
        (by simp [Host.OpenFresh]) (by simp)) (.refl _))
  | fill i iss choice l allowed fresh cycle _ _ _ _ =>
    exact .step (.receive _ i iss choice allowed fresh cycle) (.refl _)
  | unpark p fresh choice _ _ settings openAllowed =>
    exact .step (.open _ fresh p.binding false _ (2 ^ 32) choice settings openAllowed
      (by simp [Host.OpenFresh]) (by simp)) (.refl _)
  | release l choice _ _ allowed batch =>
    refine .step (.command _ l.name .close (2 ^ 32) choice rfl allowed ?_ ?_
      (by rintro l _ _ ⟨span, urgent, impossible⟩; cases impossible) trivial
      (by rintro l _ _ ⟨span, urgent, impossible⟩; cases impossible)) (.refl _)
    · intro c _ _
      simp [Event.freshIss]
    · intro c hc
      exact Or.inl (batch c hc)
  | adopt p _ _ =>
    exact .refl _
  | unbind l choice _ allowed batch =>
    obtain ⟨aborts, lastAllowed, lastBatch⟩ := abortChildren_steps src choice
      (e.host.connections.filter (fun c =>
        decide (c.listener = some l.binding) && decide (c.engine.tcb.state = .synReceived)))
      e.host allowed batch
    have close : HostSteps src (e.host.abortChildren l.binding choice)
        ((e.host.abortChildren l.binding choice).command l.name .close (2 ^ 32) choice) :=
      .step (.command _ l.name .close (2 ^ 32) choice rfl lastAllowed (by intros; trivial)
        (fun c member => Or.inl (lastBatch c member))
        (by rintro l _ _ ⟨span, urgent, impossible⟩; cases impossible) trivial
        (by rintro l _ _ ⟨span, urgent, impossible⟩; cases impossible)) (.refl _)
    exact aborts.trans close
  | unbindParked p choice _ _ allowed batch =>
    exact (abortChildren_steps src choice _ e.host allowed batch).1
  | unbindWaiting b cs choice _ _ allowed batch =>
    exact (abortChildren_steps src choice cs e.host allowed batch).1
  | «open» n binding active config iss choice settings allowed fresh cycle =>
    exact .step (.open _ n binding active config iss choice settings allowed fresh cycle) (.refl _)
  | command n ev iss choice kind allowed eventFresh batch fresh cycle openCycle =>
    exact .step (.command _ n ev iss choice kind allowed eventFresh batch fresh cycle openCycle)
      (.refl _)
  | icmp pair error choice allowed batch =>
    exact .step (.icmp _ pair error choice allowed batch) (.refl _)
  | pathMtu pair mtu choice allowed batch =>
    exact .step (.pathMtu _ pair mtu choice allowed batch) (.refl _)
  | advance milliseconds =>
    exact .step (.advance _ milliseconds) (.refl _)
  | tick c target last member batch forward reached timers =>
    exact .step (.tick _ c target last member batch forward reached timers) (.refl _)
  | probePath c mtu choice member allowed batch =>
    exact .step (.probePath _ c mtu choice member allowed batch) (.refl _)
  | recover =>
    exact .step (.recover _) (.refl _)
  | illegalOptions c choice member allowed batch =>
    exact .step (.illegalOptions _ c choice member allowed batch) (.refl _)
  | drainIp c member =>
    exact .step (.drainIp _ c member) (.refl _)
  | drainIpPending i lt =>
    exact .step (.drainIpPending _ i lt) (.refl _)
  | drainUser c member =>
    exact .step (.drainUser _ c member) (.refl _)
  | drainUserPending i lt =>
    exact .step (.drainUserPending _ i lt) (.refl _)

/-- A run of host engine steps is a run of spec host steps. -/
inductive HostEngineRun (src : IssSource) : HostEngine → HostEngine → Prop where
  | refl (e : HostEngine) : HostEngineRun src e e
  | step {e e₁ e₂ : HostEngine} (first : HostEngineStep src e e₁)
      (rest : HostEngineRun src e₁ e₂) : HostEngineRun src e e₂

theorem HostEngineRun.refines {src : IssSource} {e e' : HostEngine}
    (r : HostEngineRun src e e') : HostSteps src e.host e'.host := by
  induction r with
  | refl => exact .refl _
  | step first _ ih => exact first.refines.trans ih

/-- The shell's clamped clock target has already been reached by the host. -/
theorem shell_target_reached (clock now hostNow : Tick) (behind : clock ≤ hostNow)
    (caller : now ≤ hostNow) : target clock now ≤ hostNow :=
  (Nat.min_le_left _ _).trans (max_le behind caller)

/-- Equal wire ISS values need not produce equal connection state. -/
theorem startSyn_wire_collision (t : Tcb) (passive : Bool) :
    wireSeq 0 = wireSeq 4294967296 ∧
    (startSyn t 0 passive).1 ≠ (startSyn t 4294967296 passive).1 := by
  constructor
  · rfl
  · intro same
    have unequal : (0 : Int) = 4294967296 := congrArg Tcb.iss same
    norm_num at unequal

/-- A valid SYN in LISTEN exposes the distinction through the full step. -/
theorem segment_wire_collision :
    wireSeq 0 = wireSeq 4294967296 ∧
    (step { state := .listen, passive := true } {} 0
      (.segment { segment := message (syn := true) } 0)).1.sndNext = 1 ∧
    (step { state := .listen, passive := true } {} 0
      (.segment { segment := message (syn := true) } 4294967296)).1.sndNext = 4294967297 := by
  exact ⟨rfl, rfl, rfl⟩

/-- CLOSED and LISTEN cannot dispatch text or a FIN. -/
theorem Sends.inactive {k : Reserve} {choice : Choice} {e last : Engine}
    (sends : Sends k choice e last)
    (inactive : e.tcb.state = .closed ∨ e.tcb.state = .listen) : last = e := by
  have idle : ¬ ownWould e.tcb choice := by
    rcases inactive with state | state <;>
      simp [ownWould, finReady, sending, restarted, state]
  cases sends with
  | stop => rfl
  | grew _ would => exact (idle would).elim
  | flat _ would => exact (idle would).elim

/-- With no text or FIN to report, delivery leaves the engine unchanged. -/
theorem Delivers.empty {k : Reserve} {choice : Choice} {e last : Engine}
    (delivers : Delivers k choice e last) (ready : e.tcb.ready = [])
    (fin : e.tcb.peerFin = false) : last = e := by
  cases delivers with
  | stop => rfl
  | deliver deliverable => simp [Deliverable, ready, fin] at deliverable

/-- After a flush to CLOSED or LISTEN, all of Settle is inert, including
the queues and every TCB field retained by collect. -/
theorem Settle.flushed_engine {k : Reserve} {s last : Shell} {t : Tcb} {state : State}
    (settle : Settle k s last) (flushed : s.engine.tcb = flush t state)
    (inactive : state = .closed ∨ state = .listen) : last.engine = s.engine := by
  have clear : s.engine.tcb.batchPending = false := by simp [flushed, flush]
  obtain ⟨middle, final, sends, delivers, engine, _⟩ := settle
  simp only [clear, Bool.false_eq_true, ↓reduceIte] at sends
  have same : middle = s.engine := by
    split at sends
    · exact sends
    · exact sends.inactive (by simpa only [flushed, flush] using inactive)
  subst middle
  rw [engine, delivers.empty (by simp [flushed, flush]) (by simp [flushed, flush])]

/-- A routed segment uses the shell's chosen ISS and the connection's clock. -/
theorem row_input_receive {src : IssSource} {e : HostEngine} {c : Connection}
    {i : Incoming} {a : Arrival} {choice : Choice} {last : Engine}
    (allowed : HostChoice e.host choice) (found : e.host.connectionFor i = some c)
    (locality : i.destination ∈ e.host.addresses) (valid : validEnvelope a = true)
    (loud : e.host.quietUntil.any (fun d => decide (e.host.now < d)) = false)
    (normalized : { i.arrival with broadcastDestination :=
      i.arrival.broadcastDestination || i.destination.group } = a)
    (take : TakeBelow src choice c.engine (.segment a) last) :
    HostEngineStep src e { e with host := e.host.collect { c with engine := last } } := by
  obtain ⟨iss, fresh, cycle, after⟩ := take
  simp only [Below.event, Below.isSegment, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte] at fresh cycle after
  have pair : c.engine.pair = i.pair := by
    simpa using List.find?_some found
  have drawn : e.host.ReceiveFresh src i iss := by
    simpa only [Host.ReceiveFresh, found, ← pair, Event.freshIss] using fresh
  have step := HostEngineStep.receive e i iss choice allowed drawn
    (by simpa only [Event.IssInCycle] using cycle) (by
      intro l absent _
      rw [found] at absent
      cases absent)
  have received : e.host.receive i iss choice =
      e.host.collect { c with engine := last } := by
    simp [Host.receive, normalized, locality, valid, loud, found, after]
  simpa only [received] using step

/-- Once collected after a flush, the remaining settle needs no host step. -/
theorem row_settle_collected_run {src : IssSource} {k : Reserve} {e : HostEngine}
    {c : Connection} {s last : Shell} {t : Tcb} {state : State}
    (engine : c.engine = s.engine) (settle : Settle k s last)
    (flushed : s.engine.tcb = flush t state)
    (inactive : state = .closed ∨ state = .listen) :
    HostEngineRun src { e with host := e.host.collect c }
      { e with host := e.host.collect { c with engine := last.engine } } := by
  have same := (settle.flushed_engine flushed inactive).trans engine.symm
  have update : { c with engine := last.engine } = c := by rw [same]
  rw [update]
  exact .refl _

/-- A named command always uses the first matching record. -/
theorem Host.command_first (h : Host) (c : Connection) (rest : List Connection)
    (event : Event) (iss : Int) (choice : Choice) :
    ({ h with connections := c :: rest } : Host).command c.name event iss choice =
      ({ h with connections := c :: rest } : Host).collect
        { c with engine := enqueue c.engine (step c.engine.tcb choice c.engine.tcb.now event) } := by
  simp [Host.command]

/-- Membership alone does not identify the row a named command updates. -/
theorem Host.command_duplicate_names (h : Host) (c d : Connection)
    (event : Event) (iss : Int) (choice : Choice) (names : d.name = c.name)
    (cClosed : (enqueue c.engine (step c.engine.tcb choice c.engine.tcb.now event)).tcb.state ≠ .closed)
    (cListen : (enqueue c.engine (step c.engine.tcb choice c.engine.tcb.now event)).tcb.state ≠ .listen)
    (dClosed : (enqueue d.engine (step d.engine.tcb choice d.engine.tcb.now event)).tcb.state ≠ .closed)
    (dListen : (enqueue d.engine (step d.engine.tcb choice d.engine.tcb.now event)).tcb.state ≠ .listen)
    (pairs : (enqueue d.engine (step d.engine.tcb choice d.engine.tcb.now event)).pair ≠
      (enqueue c.engine (step c.engine.tcb choice c.engine.tcb.now event)).pair) :
    ({ h with connections := [d, c] } : Host).command c.name event iss choice ≠
      ({ h with connections := [d, c] } : Host).collect
        { c with engine := enqueue c.engine (step c.engine.tcb choice c.engine.tcb.now event) } := by
  intro same
  have equal := congrArg (fun h : Host => h.connections.map (·.engine.pair)) same
  simp only [Host.command, names, beq_self_eq_true, List.find?_cons_of_pos]
    at equal
  simp [Host.collect, names, cClosed, cListen, dClosed, dListen] at equal
  exact pairs equal

/-- Even an unchanged live row can move when collected. -/
theorem Host.collect_reorders (h : Host) (c d : Connection) (names : c.name ≠ d.name)
    (closed : c.engine.tcb.state ≠ .closed) (listening : c.engine.tcb.state ≠ .listen) :
    ({ h with connections := [c, d] } : Host).collect c ≠
      { h with connections := [c, d] } := by
  intro same
  have equal := congrArg (fun h : Host => h.connections.map (·.name)) same
  simp [Host.collect, closed, listening, names, Ne.symm names] at equal

#print axioms row_input_receive
#print axioms row_settle_collected_run
#print axioms Host.command_first
#print axioms Host.command_duplicate_names
#print axioms Host.collect_reorders

#print axioms shell_target_reached
#print axioms startSyn_wire_collision
#print axioms segment_wire_collision
#print axioms Sends.inactive
#print axioms Delivers.empty
#print axioms Settle.flushed_engine
#print axioms Host.command_reset_records
#print axioms Host.abortChildren_keeps

#print axioms HostEngineStep.refines
#print axioms HostEngineRun.refines

/-- Each connection's clock has reached at most the host's clock. -/
def Host.ClocksBehind (h : Host) : Prop :=
  ∀ c ∈ h.connections, c.engine.tcb.now ≤ h.now

private theorem pendIp_clocks (h : Host) (d : UInt8) (r : Nat) (q : List IpOutput) :
    (h.pendIp d r q).ClocksBehind ↔ h.ClocksBehind := by
  cases q <;> rfl

private theorem pendUser_clocks (h : Host) (q : List (Nat × Effect)) :
    (h.pendUser q).ClocksBehind ↔ h.ClocksBehind := by
  cases q <;> rfl

theorem Host.collect_now (h : Host) (c : Connection) : (h.collect c).now = h.now := by
  unfold Host.collect Host.pendIp Host.pendUser
  repeat' first | rfl | split

theorem Host.collect_clocks (h : Host) (c : Connection) (behind : h.ClocksBehind)
    (clock : c.engine.tcb.now ≤ h.now) : (h.collect c).ClocksBehind := by
  unfold Host.collect
  split
  · have kept : ((({ h with connections := h.connections.filter (fun old => old.name != c.name) } : Host).pendIp c.engine.tcb.diffserv
        c.engine.tcb.receiverLimit c.engine.ipQueue).pendUser
        (c.engine.userQueue.map (fun e => (c.name, e)))).ClocksBehind := by
      apply (pendUser_clocks _ _).mpr
      apply (pendIp_clocks _ _ _ _).mpr
      intro d member
      exact behind d (List.mem_filter.mp member).1
    split
    · split <;> exact kept
    · exact kept
  · have kept : ({ h with connections := h.connections.filter (fun old => old.name != c.name) ++ [c] } : Host).ClocksBehind := by
      intro d member
      rcases List.mem_append.mp member with member | member
      · exact behind d (List.mem_filter.mp member).1
      · simpa only [List.mem_singleton.mp member] using clock
    split
    · split <;> exact kept
    · exact kept

theorem Host.open_clocks (h : Host) («name» : Nat) (binding : Binding) (active : Bool)
    (config : Tcb) (iss : Int) (choice : Choice) (behind : h.ClocksBehind) :
    (h.open «name» binding active config iss choice).ClocksBehind := by
  unfold Host.open
  dsimp only
  have answer (n : Nat) (e : Effect) : (h.answer n e).ClocksBehind :=
    (pendUser_clocks _ _).mpr behind
  split
  · exact answer _ _
  split
  · exact answer _ _
  split
  · exact answer _ _
  split
  · exact behind
  split
  · exact answer _ _
  split
  · exact answer _ _
  split
  · exact answer _ _
  split
  · exact answer _ _
  split
  · exact answer _ _
  apply Host.collect_clocks _ _ behind
  rw [enqueue_now, (step_framed _ _ _ _).1]
  exact (Nat.max_self _).le

theorem Host.receive_clocks (h : Host) (i : Incoming) (iss : Int) (choice : Choice)
    (behind : h.ClocksBehind) : (h.receive i iss choice).ClocksBehind := by
  unfold Host.receive
  dsimp only
  split
  · exact behind
  · split
    next c found =>
      apply Host.collect_clocks _ _ behind
      rw [enqueue_step_same]
      exact behind c (List.mem_of_find?_eq_some found)
    next =>
      split
      · apply Host.collect_clocks
        · exact behind
        rw [enqueue_now, (step_framed _ _ _ _).1]
        exact (Nat.max_self _).le
      · exact (pendIp_clocks _ _ _ _).mpr behind

theorem Host.command_clocks (h : Host) («name» : Nat) (ev : Event) (iss : Int)
    (choice : Choice) (behind : h.ClocksBehind) :
    (h.command «name» ev iss choice).ClocksBehind := by
  unfold Host.command
  split
  next c found =>
    apply Host.collect_clocks _ _ behind
    rw [enqueue_step_same]
    exact behind c (List.mem_of_find?_eq_some found)
  next =>
    split
    · exact (pendUser_clocks _ _).mpr behind
    next l _ =>
      split
      · have opened := Host.open_clocks
          { h with listeners := h.listeners.filter (fun old => old.name != «name») }
          «name» l.binding true l.tcb iss choice behind
        dsimp only
        split
        · exact opened
        next c found =>
          apply Host.collect_clocks _ _ opened
          rw [enqueue_step_now]
          have clock := opened c (List.mem_of_find?_eq_some found)
          have same : (Host.open
              { h with listeners := h.listeners.filter (fun old => old.name != «name») }
              «name» l.binding true l.tcb iss choice).now = h.now := by
            unfold Host.open Host.answer Host.pendUser
            dsimp only
            repeat' first | rfl | exact Host.collect_now _ _ | split
          simp only at clock ⊢
          rw [same] at clock ⊢
          exact max_le clock (Nat.le_refl _)
      · exact (pendUser_clocks _ _).mpr behind

/-- Every host transition preserves the bound on connection clocks.
Single-FIFO draining is one choice of the source selected by `drainIp`
and `drainIpPending`, and likewise for application results. -/
theorem HostStep.clocks {src h h'} (s : HostStep src h h')
    (behind : h.ClocksBehind) : h'.ClocksBehind := by
  cases s with
  | «open» => exact Host.open_clocks _ _ _ _ _ _ _ behind
  | receive => exact Host.receive_clocks _ _ _ _ behind
  | command => exact Host.command_clocks _ _ _ _ _ behind
  | icmp pair error choice _ _ =>
    unfold Host.icmp
    split
    · exact behind
    next c found =>
      apply Host.collect_clocks _ _ behind
      rw [enqueue_step_same]
      exact behind c (List.mem_of_find?_eq_some found)
  | pathMtu pair mtu choice _ _ =>
    suffices result : ∀ (cs : List Connection), (∀ c ∈ cs, c ∈ h.connections) →
        ∀ updated : Host, updated.ClocksBehind → updated.now = h.now →
        (cs.foldl (fun updated c =>
          if c.engine.pair = pair then updated.collect { c with
            engine := enqueue c.engine (step c.engine.tcb choice c.engine.tcb.now (.pathMtu mtu)) }
          else updated) updated).ClocksBehind by
      exact result h.connections (fun _ member => member) _ behind rfl
    intro cs
    induction cs with
    | nil => intros; assumption
    | cons c cs ih =>
      intro members updated kept same
      simp only [List.foldl_cons]
      apply ih (fun d member => members d (List.mem_cons_of_mem _ member))
      · split
        · apply Host.collect_clocks _ _ kept
          rw [enqueue_step_same, same]
          exact behind c (members c (List.mem_cons_self))
        · exact kept
      · split
        · exact (Host.collect_now _ _).trans same
        · exact same
  | advance ms =>
    intro c member
    exact (behind c member).trans (Nat.le_add_right _ _)
  | tick c target last _ _ _ reached timers =>
    apply Host.collect_clocks _ _ behind
    simpa only [timerAdvance_now timers] using reached
  | probePath c _ _ member _ _ =>
    apply Host.collect_clocks _ _ behind
    rw [enqueue_step_same]
    exact behind c member
  | recover => simp [Host.ClocksBehind]
  | illegalOptions c _ member _ _ =>
    apply Host.collect_clocks _ _ behind
    rw [enqueue_step_same]
    exact behind c member
  | drainIp c _ =>
    unfold Host.mapConnection Host.ClocksBehind
    intro d member
    dsimp only at member
    simp only [List.mem_map] at member
    obtain ⟨d, member, rfl⟩ := member
    split <;> exact behind d member
  | drainIpPending => exact behind
  | drainUser c _ =>
    unfold Host.mapConnection Host.ClocksBehind
    intro d member
    dsimp only at member
    simp only [List.mem_map] at member
    obtain ⟨d, member, rfl⟩ := member
    split <;> exact behind d member
  | drainUserPending => exact behind

theorem HostRun.clocks {src} (r : HostRun src) : ∀ n, (r.state n).ClocksBehind := by
  intro n
  induction n with
  | zero => simp [Host.ClocksBehind, r.initial.2.2.1]
  | succ n ih => exact (r.follows n).clocks ih

theorem HostSteps.clocks {src h h'} (s : HostSteps src h h')
    (behind : h.ClocksBehind) : h'.ClocksBehind := by
  induction s with
  | refl => exact behind
  | step first _ ih => exact ih (first.clocks behind)

theorem HostEngineStep.clocks {src e e'} (s : HostEngineStep src e e')
    (behind : e.host.ClocksBehind) : e'.host.ClocksBehind := s.refines.clocks behind

theorem HostEngineRun.clocks {src e e'} (r : HostEngineRun src e e')
    (behind : e.host.ClocksBehind) : e'.host.ClocksBehind := r.refines.clocks behind

/-- The former lockstep timer pass, retaining each connection's queues. -/
inductive Lockstep (target : Tick) : List Connection → List Connection → Prop where
  | nil : Lockstep target [] []
  | cons (c : Connection) (last : Engine) (cs after : List Connection)
      (batch : c.engine.tcb.batchPending = false)
      (timers : TimerAdvance c.engine target last) (rest : Lockstep target cs after) :
      Lockstep target (c :: cs) ({ c with engine := last } :: after)

private theorem collect_prefix (h : Host) (c : Connection) (cs : List Connection)
    (different : ∀ d ∈ cs, d.name ≠ c.name) :
    ({ h with connections := cs ++ h.connections } : Host).collect c =
      { h.collect c with connections := cs ++ (h.collect c).connections } := by
  have filtered : cs.filter (fun old => old.name != c.name) = cs := by
    apply List.filter_eq_self.mpr
    intro d member
    simpa using different d member
  unfold Host.collect Host.pendIp Host.pendUser
  simp only [List.filter_append, filtered]
  repeat' first | rfl | split
  all_goals simp only [List.append_assoc]

private theorem collect_head (h : Host) (c : Connection) (last : Engine)
    (cs : List Connection) (different : ∀ d ∈ cs, d.name ≠ c.name) :
    ({ h with connections := (c :: cs) ++ h.connections } : Host).collect
        { c with engine := last } =
      { h.collect { c with engine := last } with
        connections := cs ++ (h.collect { c with engine := last }).connections } := by
  have removed :
      ({ h with connections := (c :: cs) ++ h.connections } : Host).collect
        { c with engine := last } =
      ({ h with connections := cs ++ h.connections } : Host).collect
        { c with engine := last } := by
    unfold Host.collect
    simp only [List.cons_append, List.filter_cons, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte]
  exact removed.trans (collect_prefix h _ cs different)

private theorem Lockstep.steps {src target cs after} (timers : Lockstep target cs after)
    (names : (cs.map (·.name)).Nodup) (h : Host) (clock : h.now = target)
    (behind : ∀ c ∈ cs, c.engine.tcb.now ≤ target) :
    HostSteps src { h with connections := cs ++ h.connections }
      (after.foldl Host.collect h) := by
  induction timers generalizing h with
  | nil => exact .refl _
  | cons c last cs after batch timers rest ih =>
    have unique := List.nodup_cons.mp names
    have different : ∀ d ∈ cs, d.name ≠ c.name := by
      intro d member eq
      exact unique.1 (List.mem_map.mpr ⟨d, member, eq⟩)
    refine .step (.tick _ c target last (by simp) batch
      (behind c (by simp)) (by simpa only using clock.ge) timers) ?_
    rw [collect_head h c last cs different]
    exact ih unique.2 _ ((Host.collect_now _ _).trans clock)
      (fun d member => behind d (List.mem_cons_of_mem _ member))

/-- Advance the host once, then tick every connection in list order. The
result is exactly the old collect fold, including all pending queues. -/
theorem lockstep_run {src} (h : Host) (ms : Nat) (after : List Connection)
    (behind : h.ClocksBehind) (names : (h.connections.map (·.name)).Nodup)
    (timers : Lockstep (h.now + ms) h.connections after) :
    HostSteps src h (after.foldl Host.collect { h with
      connections := [], now := h.now + ms
      listeners := h.listeners.map (fun l => { l with tcb := advance l.tcb (h.now + ms) }) }) := by
  refine .step (.advance h ms) ?_
  simpa only [List.append_nil] using timers.steps (src := src) names { h with
      connections := [], now := h.now + ms
      listeners := h.listeners.map (fun l => { l with tcb := advance l.tcb (h.now + ms) }) } rfl
    (fun c member => (behind c member).trans (Nat.le_add_right _ _))

#print axioms Host.collect_now
#print axioms Host.collect_clocks
#print axioms Host.open_clocks
#print axioms Host.receive_clocks
#print axioms Host.command_clocks
#print axioms HostStep.clocks
#print axioms HostRun.clocks
#print axioms HostSteps.clocks
#print axioms HostEngineStep.clocks
#print axioms HostEngineRun.clocks
#print axioms lockstep_run

end TcpSpec
