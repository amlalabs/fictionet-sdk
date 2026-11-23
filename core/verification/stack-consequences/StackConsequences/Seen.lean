import RfcRefines
import TcpProtoSpec.Endpoint

/-! # What crosses the two outer sides of a stack

The consequences of check D (`crm/ideas/stack-acceptance-proposal-fable-20261123.md`,
section 5) are stated over what crossed the stack's two outer sides, in
order: the frames the device received and sent, the user's calls and their
answers, and the clock readings. No internal record of the stack appears.
Where a consequence names an `rfc/tcp` endpoint log (the R2 end of D12),
it is any correct log that records exactly what crossed.

**The stack (`Box`).** A stack is observed as a machine: a start state (the
constructor's result), one step per input, and the time it asks to be polled
by (`wake`, `none` for never). The headline theorem's `Stack.run` over its
`In` gives one: its frames, its `out` with room for one frame (`In.poll`) and
its socket calls (`In.call`).

**A course (`Course`).** An endless sequence of inputs. The stack's state
before input `n` is `stateAt c n`, and what it gave for input `n` is
`outAt c n`. Liveness is stated over courses.

**The user's calls (`Call`, `Answer`).** The calls of RFC 9293 section 3.9.1
on a connection the user names (OPEN active and passive, SEND, RECEIVE,
CLOSE, STATUS) and the UDP calls of RFC 1122 section 4.1.4 and RFC 768's User
Interface (bind a receive port, send, receive). A refused TCP call is
answered with the RFC's own error (`TcpProtoSpec.CallError`); STATUS answers
the connection's state by its RFC 9293 section 3.3.2 name, or "error:
connection does not exist" (RFC 9293 section 3.10.6). TCP's reports to the
user without a call (ERROR_REPORT, RFC 9293 section 3.9.1.8; "closed
normally or was aborted", section 3.6) are answers too, by `rfc/tcp`'s
`Report`.

**The environment.** `Driven`: whenever the stack's state asks to be polled
by `t`, a poll comes no later than `t` (or at once, when `t` has passed)
before the clock moves past it. `Timely`: clock readings never go back and
pass every bound.

**The safety half (`StackAllowed`).** For a joined RFC spec `r` read as core's
`Rfc` (`RfcRefines.lean`) with frames below and down and the user's calls
above and answers up: for every list of inputs there is a log the RFC allows
that takes exactly the frames and calls given, in order, and whose outputs
start with what the stack gave, as `Rfc.Shows` has it. A spec that takes
every input (`Receptive`) allows the stack that gives nothing
(`silent_allowed`): the safety half alone never makes a stack send. -/

namespace StackConsequences

/-- Octets, as every RFC spec of the stack has them. -/
abbrev Bytes := List UInt8

/-- An IP address, as the user names a peer. -/
inductive Addr where
  | v4 (a : BitVec 32)
  | v6 (a : BitVec 128)
deriving DecidableEq, Repr

/-- The connection states of RFC 9293 section 3.3.2, which STATUS answers. -/
inductive TcpState where
  | listen | synSent | synReceived | established | finWait1 | finWait2
  | closeWait | closing | lastAck | timeWait
deriving DecidableEq, Repr

/-- A call of the user on a named connection or receive port. -/
inductive Call where
  /-- OPEN, active (RFC 9293 3.9.1.1), from `localPort` to `remote`. -/
  | tcpOpenActive (sock : Nat) (localPort : Nat) (remote : Addr) (remotePort : Nat)
  /-- OPEN, passive, on `localPort`. -/
  | tcpOpenPassive (sock : Nat) (localPort : Nat)
  /-- SEND (RFC 9293 3.9.1.2). -/
  | tcpSend (sock : Nat) (data : Bytes)
  /-- RECEIVE (RFC 9293 3.9.1.3). -/
  | tcpReceive (sock : Nat)
  /-- CLOSE (RFC 9293 3.9.1.4). -/
  | tcpClose (sock : Nat)
  /-- STATUS (RFC 9293 3.9.1.6). -/
  | tcpStatus (sock : Nat)
  /-- Bind a receive port (RFC 1122 4.1.4; RFC 768 User Interface). -/
  | udpBind (sock : Nat) (localPort : Nat)
  /-- Send a datagram from the port bound as `sock`. -/
  | udpSend (sock : Nat) (remote : Addr) (remotePort : Nat) (data : Bytes)
  /-- Receive a datagram on the port bound as `sock`. -/
  | udpReceive (sock : Nat)
deriving DecidableEq, Repr

/-- What the stack tells the user: a call's answer, or a report. -/
inductive Answer where
  /-- Done (OPEN, SEND, CLOSE, bind, send). -/
  | ok
  /-- Refused with the RFC's error (RFC 9293 3.10). -/
  | refused (e : TcpProtoSpec.CallError)
  /-- STATUS of an existing connection. -/
  | status (s : TcpState)
  /-- RECEIVE: the octets handed over, in order (none when there are none). -/
  | octets (data : Bytes)
  /-- A datagram received on a bound port, with its source. -/
  | datagram (src : Addr) (srcPort : Nat) (data : Bytes)
  /-- No datagram is waiting. -/
  | noDatagram
  /-- A report TCP gives the user on connection `sock` without a call:
  ERROR_REPORT (RFC 9293 3.9.1.8, MUST-47) and the notice that a connection
  closed normally or was aborted (RFC 9293 3.6, MUST-12), as `rfc/tcp`'s
  `Report` names them. -/
  | report (sock : Nat) (r : TcpProtoSpec.Report)
deriving DecidableEq, Repr

/-- What crosses into the stack: a frame the device received, room to send
one frame (the poll), or a user's call; each with the clock reading, in
milliseconds. -/
inductive In where
  | frame (now : Nat) (octets : Bytes)
  | poll (now : Nat)
  | call (now : Nat) (c : Call)
deriving DecidableEq, Repr

/-- What crosses out of the stack: a frame for the device, or an answer to the
user (a call's answer or a report). -/
inductive Out where
  | frame (octets : Bytes)
  | answer (a : Answer)
deriving DecidableEq, Repr

/-- The clock reading of an input. -/
def In.now : In → Nat
  | .frame t _ | .poll t | .call t _ => t

/-- A stack observed at its two outer sides. -/
structure Box where
  S : Type
  start : S
  step : S → In → S × List Out
  wake : S → Option Nat

/-- An endless sequence of inputs. -/
abbrev Course := Nat → In

namespace Box

variable (b : Box)

/-- The state before input `n`. -/
def stateAt (c : Course) (n : Nat) : b.S :=
  Nat.rec (motive := fun _ => b.S) b.start (fun k s => (b.step s (c k)).1) n

/-- What the stack gave for input `n`. -/
def outAt (c : Course) (n : Nat) : List Out := (b.step (b.stateAt c n) (c n)).2

/-- The frame `f` went out for input `n`. -/
def Sent (c : Course) (n : Nat) (f : Bytes) : Prop := Out.frame f ∈ b.outAt c n

/-- The answers the stack gave for input `n`, in order. -/
def answersAt (c : Course) (n : Nat) : List Answer :=
  (b.outAt c n).filterMap fun | .answer a => some a | .frame _ => none

/-- The frames the stack gave for input `n`, in order. -/
def framesAt (c : Course) (n : Nat) : List Bytes :=
  (b.outAt c n).filterMap fun | .frame f => some f | .answer _ => none

/-- Run a finite list of inputs from a state: the end state and every output,
in order. -/
def run (s : b.S) (is : List In) : b.S × List Out :=
  is.foldl (fun (acc : b.S × List Out) i => ((b.step acc.1 i).1, acc.2 ++ (b.step acc.1 i).2)) (s, [])

end Box

/-- The clock reading before input `n`: that of input `n - 1`, or 0. -/
def prevNow (c : Course) : Nat → Nat
  | 0 => 0
  | n + 1 => (c n).now

/-- Clock readings never go back, and pass every bound. -/
def Timely (c : Course) : Prop :=
  (∀ n, (c n).now ≤ (c (n + 1)).now) ∧ ∀ T, ∃ n, T ≤ (c n).now

/-- The caller polls when asked: whenever the state before input `n` asks to
be polled by `t`, some input from `n` on is a poll at a reading no later than
`t`, or than the reading before `n` when `t` has already passed. With
`Timely`, no input before that poll is later than that. -/
def Driven (b : Box) (c : Course) : Prop :=
  ∀ n t, b.wake (b.stateAt c n) = some t →
    ∃ m, n ≤ m ∧ ∃ τ, c m = .poll τ ∧ τ ≤ max t (prevNow c n)

/-- Infinitely often. -/
def Often (P : Nat → Prop) : Prop := ∀ n, ∃ m, n ≤ m ∧ P m

/-! ## The stack that gives nothing -/

/-- The stack that gives nothing: it never sends a frame, answers no call,
and never asks to be polled. -/
def silent : Box where
  S := Unit
  start := ()
  step _ _ := ((), [])
  wake _ := none

theorem silent_outAt (c : Course) (n : Nat) : silent.outAt c n = [] := rfl

theorem silent_not_sent (c : Course) (n : Nat) (f : Bytes) : ¬ silent.Sent c n f := by
  simp [Box.Sent, silent_outAt]

theorem silent_answersAt (c : Course) (n : Nat) : silent.answersAt c n = [] := rfl

theorem silent_framesAt (c : Course) (n : Nat) : silent.framesAt c n = [] := rfl

theorem silent_driven (c : Course) : Driven silent c := by
  intro n t h
  cases h

theorem silent_run_from (is : List In) :
    is.foldl (fun (acc : silent.S × List Out) i =>
      ((silent.step acc.1 i).1, acc.2 ++ (silent.step acc.1 i).2)) ((), []) = ((), []) := by
  induction is with
  | nil => rfl
  | cons i is ih => exact ih

theorem silent_run (s : silent.S) (is : List In) : silent.run s is = ((), []) := by
  cases s; exact silent_run_from is

/-! ## The safety half, in core's form -/

/-- The frames among the inputs, in order. -/
def framesIn (is : List In) : List Bytes :=
  is.filterMap fun | .frame _ f => some f | _ => none

/-- The calls among the inputs, in order. -/
def callsIn (is : List In) : List Call :=
  is.filterMap fun | .call _ q => some q | _ => none

/-- The frames among the outputs, in order. -/
def framesOut (os : List Out) : List Bytes :=
  os.filterMap fun | .frame f => some f | .answer _ => none

/-- The answers among the outputs, in order. -/
def answersOut (os : List Out) : List Answer :=
  os.filterMap fun | .answer a => some a | .frame _ => none

/-- The safety half for a joined RFC spec `r` with frames below and down, the
user's calls above and answers up: for every list of inputs, a log the RFC
allows takes exactly the frames and calls given, in order, and what the stack
gave on each side starts the outputs the log made on that side (as
`Rfc.Shows`, whose order is the RFC's). -/
def StackAllowed {E : Type} (r : Machines.Rfc E Bytes Answer Call Bytes) (b : Box) : Prop :=
  ∀ is : List In, ∃ log : List E, r.Allowed log ∧
    log.flatMap r.below = framesIn is ∧ log.flatMap r.above = callsIn is ∧
    answersOut (b.run b.start is).2 <+: r.madeUp log ∧
    framesOut (b.run b.start is).2 <+: r.madeDown log

/-- The joined spec takes every input: for any frames and calls, in order, some
log it allows takes exactly them. (RFC specs take every input; what they then
owe is the required half, `RfcRefines.lean`, "Required".) -/
def Receptive {E : Type} (r : Machines.Rfc E Bytes Answer Call Bytes) : Prop :=
  ∀ (fs : List Bytes) (qs : List Call), ∃ log : List E, r.Allowed log ∧
    log.flatMap r.below = fs ∧ log.flatMap r.above = qs

/-- The stack that gives nothing meets the safety half of every joined spec
that takes every input. -/
theorem silent_allowed {E : Type} {r : Machines.Rfc E Bytes Answer Call Bytes}
    (hr : Receptive r) : StackAllowed r silent := by
  intro is
  obtain ⟨log, ha, hb, hq⟩ := hr (framesIn is) (callsIn is)
  refine ⟨log, ha, hb, hq, ?_, ?_⟩
  · rw [silent_run]; exact List.nil_prefix
  · rw [silent_run]; exact List.nil_prefix

end StackConsequences
