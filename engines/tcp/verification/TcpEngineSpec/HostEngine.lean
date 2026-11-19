import TcpEngineSpec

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

`HostEngineStep.refines`: every step of the host engine is one or two
`HostStep`s of the spec host it carries.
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

/-- Two spec host steps or fewer, in order. -/
inductive HostSteps (src : IssSource) : Host → Host → Prop where
  | refl (h : Host) : HostSteps src h h
  | step {h h₁ h₂ : Host} (first : HostStep src h h₁) (rest : HostSteps src h₁ h₂) :
      HostSteps src h h₂

/-- Whether the spec's receive kept a listener on `b`: no connection was
made from it. -/
def Host.listens (h : Host) (b : Binding) : Prop := ∃ l ∈ h.listeners, l.binding = b

/-- The host engine's steps. -/
inductive HostEngineStep (src : IssSource) : HostEngine → HostEngine → Prop where
  /-- A segment that makes no connection from a listener: the spec's
  receive as it is (a connection's segment; a closed port; a segment the
  spec drops for its destination, envelope or quiet time; a reset, an
  acknowledgment or other text LISTEN answers and stays listening). -/
  | receive (e : HostEngine) (i : Incoming) (choice : Choice)
      (allowed : HostChoice e.host choice)
      (keeps : ∀ l, e.host.connectionFor i = none → e.host.listenerFor i = some l →
        (e.host.receive i src choice).listens l.binding) :
      HostEngineStep src e { e with host := e.host.receive i src choice }
  /-- RFC 9293 sections 3.9.1.1 and 3.10.7.2: a SYN to a listener whose
  backlog still has room after it: the spec's receive makes the connection,
  and a passive OPEN under the fresh name `fresh` keeps the endpoint
  listening. -/
  | accept (e : HostEngine) (i : Incoming) (choice : Choice) (l : Listener) (fresh : Nat)
      (allowed : HostChoice e.host choice)
      (noConn : e.host.connectionFor i = none) (found : e.host.listenerFor i = some l)
      (made : ¬ (e.host.receive i src choice).listens l.binding)
      (room : (e.host.receive i src choice).halfOpen l.binding < e.backlog l.binding)
      (settings : ValidConfig (e.config l.binding))
      (openAllowed : Allowed (e.config l.binding) choice) :
      HostEngineStep src e { e with
        host := (e.host.receive i src choice).open fresh l.binding false
          (e.config l.binding) src choice }
  /-- The same SYN when it fills the backlog: the endpoint is parked. -/
  | fill (e : HostEngine) (i : Incoming) (choice : Choice) (l : Listener)
      (allowed : HostChoice e.host choice)
      (noConn : e.host.connectionFor i = none) (found : e.host.listenerFor i = some l)
      (made : ¬ (e.host.receive i src choice).listens l.binding)
      (full : e.backlog l.binding ≤ (e.host.receive i src choice).halfOpen l.binding) :
      HostEngineStep src e { e with
        host := e.host.receive i src choice,
        parked := e.parked ++ [⟨l.binding, e.config l.binding⟩] }
  /-- A parked endpoint whose backlog has room again listens again: a
  passive OPEN under the fresh name `fresh`. -/
  | unpark (e : HostEngine) (p : Parked) (fresh : Nat) (choice : Choice)
      (member : p ∈ e.parked) (room : e.host.halfOpen p.binding < e.backlog p.binding)
      (settings : ValidConfig p.config) (openAllowed : Allowed p.config choice) :
      HostEngineStep src e { e with
        host := e.host.open fresh p.binding false p.config src choice,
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
      HostEngineStep src e { e with host := e.host.command l.name .close src choice }
  /-- A restored listener record on a parked endpoint: the endpoint listens
  again, so it is no longer parked. No spec step. -/
  | adopt (e : HostEngine) (p : Parked) (member : p ∈ e.parked)
      (listens : e.host.listens p.binding) :
      HostEngineStep src e { e with parked := e.parked.filter (fun q => q.binding != p.binding) }
  /-- Every other spec step, as the spec takes it: OPEN, commands, ICMP,
  path MTU, ticks, probes, recovery and draining. A recovery forgets the
  parked endpoints with the listeners. -/
  | other (e : HostEngine) (h' : Host) (s : HostStep src e.host h')
      (notReceive : ∀ i c, h' ≠ e.host.receive i src c) :
      HostEngineStep src e { e with host := h' }

/-- Every host engine step is at most two spec host steps of the host it
carries. -/
theorem HostEngineStep.refines {src : IssSource} {e e' : HostEngine}
    (s : HostEngineStep src e e') : HostSteps src e.host e'.host := by
  cases s with
  | receive i choice allowed _ =>
    exact .step (.receive _ i choice allowed) (.refl _)
  | accept i choice l fresh allowed _ _ _ _ settings openAllowed =>
    exact .step (.receive _ i choice allowed)
      (.step (.open _ fresh l.binding false _ choice settings openAllowed) (.refl _))
  | fill i choice l allowed _ _ _ _ =>
    exact .step (.receive _ i choice allowed) (.refl _)
  | unpark p fresh choice _ _ settings openAllowed =>
    exact .step (.open _ fresh p.binding false _ choice settings openAllowed) (.refl _)
  | release l choice _ _ allowed batch =>
    refine .step (.command _ l.name .close choice rfl allowed ?_ ?_) (.refl _)
    · intro c _ _
      simp [Event.freshIss]
    · intro c hc
      exact Or.inl (batch c hc)
  | adopt p _ _ =>
    exact .refl _
  | other h2 s _ =>
    exact .step s (.refl _)

/-- A run of host engine steps is a run of spec host steps. -/
inductive HostEngineRun (src : IssSource) : HostEngine → HostEngine → Prop where
  | refl (e : HostEngine) : HostEngineRun src e e
  | step {e e₁ e₂ : HostEngine} (first : HostEngineStep src e e₁)
      (rest : HostEngineRun src e₁ e₂) : HostEngineRun src e e₂

theorem HostSteps.trans {src : IssSource} {a b c : Host} (x : HostSteps src a b)
    (y : HostSteps src b c) : HostSteps src a c := by
  induction x with
  | refl => exact y
  | step first _ ih => exact .step first (ih y)

theorem HostEngineRun.refines {src : IssSource} {e e' : HostEngine}
    (r : HostEngineRun src e e') : HostSteps src e.host e'.host := by
  induction r with
  | refl => exact .refl _
  | step first _ ih => exact first.refines.trans ih

#print axioms HostEngineStep.refines
#print axioms HostEngineRun.refines

end TcpSpec
