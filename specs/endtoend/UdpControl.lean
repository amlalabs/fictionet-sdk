import Reply

namespace EndToEnd.UdpControl

open Aeneas Aeneas.Std UdpClosed DnsEngine.Satisfiable Ingress

set_option maxRecDepth 8192

def replyBytes : Sample → Bytes
  | .query => wwwAnswerBytes
  | .malformed => formErrBytes

def sendAction (k : Sample) : UdpSpec.Action :=
  .userStep (some (.send (Reply.commandFor (replyBytes k))))

def ipResult (k : Sample) : UdpSpec.Observation :=
  .ip (some (.send (UdpSpec.outgoing (Reply.commandFor (replyBytes k)) serverAddress)))

def sampleActions (k : Sample) : List UdpSpec.Action :=
  [incoming k, .drainUser socket, sendAction k, .drainIp, .drainAnswer]

def sampleOutputs (k : Sample) : List UdpSpec.Observation :=
  [.stepped true, .delivery socket (some (.datagram (receipt k))), .stepped true,
    ipResult k, .answer (some (.sent (.ok serverAddress)))]

def actions : List UdpSpec.Action :=
  [listen, .drainAnswer] ++ sampleActions .query ++ sampleActions .malformed ++ sampleActions .query

def outputs : List UdpSpec.Observation :=
  [.stepped true, boundAnswer] ++ sampleOutputs .query ++ sampleOutputs .malformed ++ sampleOutputs .query

/-- The arbitration turn changes on the first send, even when no ICMP report is waiting. -/
def listening (turn : UdpSpec.IpTurn) : UdpSpec.State := { ready with ipTurn := turn }

private inductive Schedule : UdpSpec.State → List UdpSpec.Action → List UdpSpec.Observation →
    UdpSpec.State → Prop where
  | nil (s) : Schedule s [] [] s
  | cons {s m t : UdpSpec.State} {act : UdpSpec.Action} {o acts obs} :
      act.Carries UdpSpec.ipOctets → act ≠ .ipStep none →
      (∀ returned next, UdpSpec.Transition s act returned next → returned = o ∧ next = m) →
      Schedule m acts obs t → Schedule s (act :: acts) (o :: obs) t

private theorem Schedule.append (p : Schedule s xs os m) (q : Schedule m ys rs t) :
    Schedule s (xs ++ ys) (os ++ rs) t := by
  induction p with
  | nil => exact q
  | cons size nonempty select _ ih => exact .cons size nonempty select (ih q)

/-- Execute each call on the runtime returned by its predecessor, and retain
the RFC transition certified by that same execution. -/
private theorem Schedule.execute (p : Schedule a xs os b) (s : Runtime) (g : Good s a) :
    ∃ last : Runtime, UdpMachine.run bytesOf ipI asRef s (xs.map callOf) = .ok (last, os) ∧
      UdpSpec.Run a xs os b ∧ Good last b := by
  induction p generalizing s with
  | nil => exact ⟨_, rfl, .nil _, g⟩
  | cons size nonempty select _ ih =>
    obtain ⟨mid, ret, next, called, spec, good⟩ :=
      call_returns g _ (carries_mono ipOctets_le _ size) nonempty
    obtain ⟨rfl, rfl⟩ := select ret next spec
    obtain ⟨last, rest, trace, final⟩ := ih mid good
    exact ⟨last, by simp [UdpMachine.run, called, rest], .cons spec trace, final⟩

private theorem setup : Schedule initial [listen, .drainAnswer] [.stepped true, boundAnswer] (listening .send) := by
  refine .cons (m := UdpSpec.bind initial (some serverAddress) 53 (.ok socket))
    trivial (by intro eq; cases eq) ?_ (.cons trivial (by intro eq; cases eq) ?_ (.nil _))
  · intro o after step
    cases step with
    | userFull _ busy => cases busy
    | userBind _ _ result _ allowed =>
      have same : result = .ok socket := allowed
      subst result
      exact ⟨rfl, rfl⟩
  · intro o after step
    cases step
    exact ⟨rfl, rfl⟩

private theorem cycle (turn : UdpSpec.IpTurn) (k : Sample) :
    Schedule (listening turn) (sampleActions k) (sampleOutputs k) (listening .report) := by
  let arrived := UdpSpec.receive (listening turn) (datagram k)
  let sent := UdpSpec.send (listening turn) (Reply.commandFor (replyBytes k)) (.ok serverAddress)
  refine .cons (m := arrived) (by cases k <;> constructor <;> decide +kernel)
    (by intro eq; cases eq) ?_ ?_
  · intro o next step
    cases step
    exact ⟨rfl, rfl⟩
  refine .cons (m := listening turn) trivial (by intro eq; cases eq) ?_ ?_
  · intro o next step
    cases step
    constructor
    · cases k <;> rfl
    · have reset := congrArg (fun s : UdpSpec.State => { s with ipTurn := turn }) (readState_ready k)
      cases k <;> exact reset
  refine .cons (m := sent) (by cases k <;> constructor <;> decide +kernel)
    (by intro eq; cases eq) ?_ ?_
  · intro o next step
    cases step with
    | userFull _ busy => cases busy
    | userSend _ result _ allowed =>
      have chosen : UdpSpec.sendResult (listening turn) (Reply.commandFor (replyBytes k)) =
          .ok serverAddress := by cases k <;> rfl
      have same := Eq.trans allowed chosen
      rw [same]
      exact ⟨rfl, rfl⟩
  refine .cons (m := (UdpSpec.ipOutput sent).2) trivial (by intro eq; cases eq) ?_ ?_
  · intro o next step
    cases step
    exact ⟨rfl, rfl⟩
  refine .cons trivial (by intro eq; cases eq) ?_ (.nil _)
  intro o next step
  cases step
  exact ⟨rfl, rfl⟩

/-- A single construction, binding, and translated API run serves all three
datagrams on the same socket, including the sends and both result drains. -/
theorem persistent :
    ∃ start last : Runtime, UdpClosed.start udpConfig [serverAddress] services = some start ∧
      UdpMachine.run bytesOf ipI asRef start (actions.map callOf) = .ok (last, outputs) ∧
      UdpSpec.Run initial actions outputs (listening .report) ∧ Good last (listening .report) := by
  obtain ⟨s, started, good⟩ := rust_start
  have script := ((setup.append (cycle .send .query)).append (cycle .report .malformed)).append
    (cycle .report .query)
  obtain ⟨last, calls, spec, final⟩ := script.execute s good
  exact ⟨s, last, started, calls, spec, final⟩

#print axioms persistent

end EndToEnd.UdpControl
