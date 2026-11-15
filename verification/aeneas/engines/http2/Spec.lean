namespace Http2Spec

/- RFC 9113 section 5.1. Directions are relative to one endpoint. These are
   stream lifecycle events after connection and frame validation. -/
inductive State where
  | idle | reservedLocal | reservedRemote | opened
  | halfClosedLocal | halfClosedRemote | closed
  deriving DecidableEq

inductive Direction where
  | send | receive
  deriving DecidableEq

inductive Message where
  | headers (endStream : Bool)
  | data (endStream : Bool)
  | promise | reset | priority | window
  deriving DecidableEq

open State Direction Message

def Active (s : State) : Prop :=
  s = .opened ∨ s = halfClosedLocal ∨ s = halfClosedRemote

instance (s : State) : Decidable (Active s) := inferInstanceAs (Decidable (_ ∨ _))

/- END_STREAM is a separate event from opening, including on reserved streams. -/
def Finish (s : State) (d : Direction) (flag : Bool) : State :=
  if flag then
    match s, d with
    | .opened, send => halfClosedLocal
    | .opened, receive => halfClosedRemote
    | halfClosedLocal, receive | halfClosedRemote, send => closed
    | _, _ => s
  else s

/- The constructors enumerate the allowed edges of the stream state diagram.
   Reset and priority permissions come from sections 5.1, 6.3 and 6.4.
   Closed receive edges model the minimal processing policy in section 5.1. -/
inductive Step : State → Direction → Message → State → Prop where
  | priority (s d) : Step s d .priority s
  | reset (s d) (live : s ≠ idle) (canSend : s ≠ closed ∨ d = receive) :
      Step s d .reset closed
  | window (s d)
      (allowed : (s = reservedLocal ∧ d = receive) ∨
        (s = reservedRemote ∧ d = send) ∨ Active s ∨ (s = closed ∧ d = receive)) :
      Step s d .window s
  | openHeaders (d flag) : Step idle d (.headers flag) (Finish .opened d flag)
  | localHeaders (flag) :
      Step reservedLocal send (.headers flag) (Finish halfClosedRemote send flag)
  | remoteHeaders (flag) :
      Step reservedRemote receive (.headers flag) (Finish halfClosedLocal receive flag)
  | headers (s d flag)
      (allowed : s = .opened ∨ (s = halfClosedLocal ∧ d = receive) ∨
        (s = halfClosedRemote ∧ d = send)) :
      Step s d (.headers flag) (Finish s d flag)
  | data (s d flag)
      (allowed : s = .opened ∨ (s = halfClosedLocal ∧ d = receive) ∨
        (s = halfClosedRemote ∧ d = send)) :
      Step s d (.data flag) (Finish s d flag)
  | promise (s d)
      (allowed : s = .opened ∨ (s = halfClosedLocal ∧ d = receive) ∨
        (s = halfClosedRemote ∧ d = send) ∨ (s = closed ∧ d = receive)) :
      Step s d .promise s
  | closedHeaders (flag) : Step closed receive (.headers flag) closed
  | closedData (flag) : Step closed receive (.data flag) closed

/- A promise acts on two streams: Step checks its parent, and Reserve checks
   the promised stream. Only servers may send promises; identifiers are even. -/
inductive Reserve : Direction → State → State → Prop where
  | local : Reserve send idle reservedLocal
  | remote : Reserve receive idle reservedRemote

/- Stream concurrency in section 5.1.2 is directional. Reservations do not
   count. Reducing a setting may leave existing streams above the new limit. -/
structure Connection where
  streams : Nat → State
  localHigh : Nat
  remoteHigh : Nat
  peerLimit : Nat
  localLimit : Nat
  localActive : Nat
  remoteActive : Nat

def ValidId (id : Nat) : Prop := 0 < id ∧ id < 2 ^ 31

def Refusal (before after : Connection) (d : Direction) (id : Nat) : Prop :=
  match d with
  | send => after = before
  | receive => after.streams id = closed ∧
      after.remoteHigh = max before.remoteHigh id ∧
      after.localHigh = before.localHigh ∧
      after.peerLimit = before.peerLimit ∧ after.localLimit = before.localLimit ∧
      ∀ other, other ≠ id → before.streams other ≠ idle →
        after.streams other = before.streams other

def Reset (before after : Connection) (id : Nat) : Prop :=
  after.streams id = closed ∧
  after.localActive ≤ before.localActive ∧ after.remoteActive ≤ before.remoteActive ∧
  after.localHigh = before.localHigh ∧ after.remoteHigh = before.remoteHigh ∧
  ∀ other, other ≠ id → after.streams other = before.streams other

/- RFC 9113 sections 5.2 and 6.9. Credit reserves room in the per-stream
   buffer, the stream window and the connection window simultaneously. -/
def Grant (queued outstanding more capacity window connection : Nat) : Prop :=
  queued + outstanding + more ≤ capacity ∧ more ≤ connection ∧
    more ≤ window - (queued + outstanding)

def ReceiveDebit (before after bytes padding : Nat) : Prop :=
  after + bytes + padding = before

def WindowIncrease (before after : Int) (more : Nat) : Prop :=
  0 < more ∧ more ≤ 2 ^ 31 - 1 ∧ after = before + more ∧ after ≤ 2 ^ 31 - 1

def InitialWindowChange (before after : Int) (old new : Nat) : Prop :=
  after = before + (new : Int) - old ∧ after ≤ 2 ^ 31 - 1

end Http2Spec
