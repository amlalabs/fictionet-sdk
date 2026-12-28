import StackProofs.Top.Accept.RunSteps
import StreamOver

/-! # One TCP connection between two hosts

Two programs, each with a network that the public constructors made, and one connection on each host. What the one program reads on its
connection is the start of what the other wrote on its own, both ways and after every call. The network may lose, repeat, reorder and
delay what it carries.

The two connections are given. Two things are asked of them, both read from the logs that TCP has on record (`Joined`):

* **The pair.** Every segment that one of them processes, an ACK too, the other sent in an earlier call. An ACK from elsewhere may
  acknowledge an octet that is still on its way. The sender then has nothing outstanding, and a keep-alive may have "one garbage octet"
  at that very number (RFC 9293 3.8.4), which the reader would be given. Nothing is asked of a reset: a host
  without the connection may send one, and no octet comes with it. RECEIVE gives the octets that `recvOctetStep` puts in the stream
  (`ReceiveDataOk` in `rfc/tcp`), only a segment that was taken gives it any, and no reset is taken (`SendStream.processed_not_rst`).
* **Its age.** From the call that sent the segment to the one that takes it, neither end sent more than 2^30 new octets. A sequence
  number has 32 bits and says nothing of older ones; the RFC has the maximum segment lifetime for that (RFC 9293 3.4.3). This is asked
  of an ACK too: one that is a whole round old acknowledges the octet on its way as one from elsewhere does.

A connection is not a socket. After TIME-WAIT a SYN may open the next connection under the same handle (RFC 9293 3.6.1, MAY-2), and a
listener whose peer went away in the handshake waits for another. So what is read and written counts from where this connection began to
where a later one does (`Holds`). It begins with its OPEN or its SYN: what the program sets, or is refused, after the end of a connection
the rules may read as the start of the next one's log, and the octets that the program left there can still be read then. A connection that
an ACK opened by a SYN cookie is never `Joined`: its SYN and its SYN,ACK come on its log only with that ACK (`Ev.rebuilt`), when the peer
has long processed the SYN,ACK.

The records are those of `ProgramMeetsRfc`, and the claim holds with all that a run may have, and with every reading of them. Two things
more are said of them (`OnRecord`).
* In a call that is no poll and gives the host no new addresses, nothing passes TCP but the calls of its user and their answers (`next`).
  The rules of the layers pair answers with calls by their order alone, and would let the user of TCP refuse a notice in that call, or IP
  hand up a segment that it held. Then an octet could be on the log as received that no call gave the program.
* An OPEN returns a name that has nothing on record (`opens`). RFC 9293 3.9.1.1 has the OPEN return the name of the connection, and the
  rules ask that it is a new one of a passive OPEN alone. After an active OPEN of a name whose connection has ended, they would let the
  program read the octets left by the old connection as if they were of the new one.

That the stack that runs meets this is `pairDelivers`, in `StackProofs/OnePair/Delivers.lean`: its records are such records
(`hosts_on_record`), and what a call takes or only shows is the start of what the other program wrote (`reads_of_took`,
`reads_of_shown`). A connection that has not begun has no octet (`TcpLayerReceiveGives.none_unbegun`).

Not said: that what was written arrives; which connections belong together when ports and numbers are used again; when the reader is
shown the end; and anything of a connection opened by a SYN cookie.

`OnePairWrong.lean` has the wrong stacks that this refuses, `OnePairRight.lean` two logs of which all that is given is so. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Streams (Side)
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec (Entry entries sentNew)
open TcpProtoSpec.HostForm (HostEv HostReads Inc names subLog)
open TcpProtoSpec.HostCalls (tcpEndpointConfig tcpNameId toHostLog)

set_option autoImplicit false

namespace StackAccept.OnePair

open StackGlue.Poll

noncomputable section

/-- The calls of both programs, in the order they happened. -/
abbrev Run := List (Side × Step)

/-- The calls of the program at `e`. -/
def callsOf (run : Run) (e : Side) : List Step := run.filterMap fun x => if x.1 = e then some x.2 else none

/-- A program that made a network, and whose calls on it were `steps`. -/
structure Ran (shows : ∀ p, Shows p) (steps : List Step) where
  p : PublicProfile
  initial : p.State
  start : PublicNetStart p initial
  last : p.Iface
  final : p.Sockets
  calls : ProgramTrace p initial.ifaceState initial.sockets last final
  shown : ProgramSteps shows calls steps

/-! ## What a host has on record -/

/-- What there is of a host in a run. -/
structure Host where
  settings : Settings
  /-- What its program knows, and the records of its layers, before the call `i` of the run. -/
  before : Nat → Program × Records
  /-- The connections that each name of its TCP has in the run, one after the other. -/
  conns : Nat → List (Inc fictionet_interface_datagrams.IcmpMessage)

/-- The events of TCP on record before the call `i`. -/
def Host.tcp (host : Host) (i : Nat) : List (HostEv fictionet_interface_datagrams.IcmpMessage) :=
  toHostLog (TcpLayerTopJoin.project (host.before i).2.tcpLog)

/-- Nothing passed TCP but the calls of its user and their answers. -/
def CallsOnly (more : Records) : Prop := ∀ x ∈ more.tcpEvents, (∃ call, x = .above (.call call)) ∨ ∃ answer, x = .up (.answer answer)

/-- The host at `e` has records that `ProgramMeetsRfc` allows for its calls, one call after the other, and `conns` is a reading by RFC
9293 of all that its TCP has on record at the end. -/
structure OnRecord (o : Offsets) {shows : ∀ p, Shows p} (run : Run) (e : Side) (ran : Ran shows (callsOf run e)) (host : Host) :
    Prop where
  made : MadeAsAsked o ran.start host.settings
  replay : ∀ i ≤ run.length, Replay o host.settings (callsOf (run.take i) e) (host.before i).1 (host.before i).2
  next : ∀ i step, run[i]? = some (e, step) → ∃ more told now, let r := (host.before i).2.and more
    Tells o host.settings r more (host.before i).1 told step ∧ (setsTcpClock step.call = false → CallsOnly more) ∧
      host.before (i + 1) = (told.after o host.settings step r more now, r)
  opens : ∀ nm k x, (subLog nm (host.tcp run.length))[k]? = some x → x.ev.isOpen = true → k = 0
  other : ∀ i step, run[i]? = some (e.other, step) → host.before (i + 1) = host.before i
  reads : HostReads (tcpHost o host.settings) host.settings.tcpKey 0 tcpEndpointConfig (host.tcp run.length) host.conns
    (host.settings.cookieKey.map o.cookie)

/-! ## One connection -/

/-- One connection of a host: the name of its TCP, which of the connections of that name it is, and what RFC 9293 reads of it. -/
structure Conn where
  nm : TcpName
  place : Nat
  inc : Inc fictionet_interface_datagrams.IcmpMessage

/-- Where the connection at `place` begins among the events of its name. -/
def startOf (conns : List (Inc fictionet_interface_datagrams.IcmpMessage)) (place : Nat) : Nat := ((conns.take place).flatMap (·.own)).length

/-- How many events the name of `c` has on record before the call `i`. -/
def Host.events (host : Host) (c : Conn) (i : Nat) : Nat := (subLog (tcpNameId c.nm) (host.tcp i)).length

/-- The host has the connection `c` in a run of `n` calls. -/
def Host.Has (host : Host) (n : Nat) (c : Conn) : Prop :=
  tcpNameId c.nm ∈ names (host.tcp n) ∧ (host.conns (tcpNameId c.nm))[c.place]? = some c.inc

/-- The log of the connection before the call `i`; it is empty until the connection begins. -/
def Host.log (host : Host) (c : Conn) (i : Nat) : List (Entry fictionet_interface_datagrams.IcmpMessage) :=
  let start := startOf (host.conns (tcpNameId c.nm)) c.place
  if start ≤ host.events c i then entries (c.inc.carried ++ c.inc.own.take (host.events c i - start)) else []

/-- A connection begins with its OPEN, or with the first segment that it processes: one opened anew from TIME-WAIT has no OPEN, and the
SYN is the first. -/
def begins {M : Type} : Entry M → Prop
  | .user _ (.openActive ..) | .user _ (.openPassive ..) => True
  | .received x _ => x.d.action = .process
  | _ => False

/-- `c` has begun before the call `i`. -/
def Host.Begun (host : Host) (c : Conn) (i : Nat) : Prop := ∃ x ∈ host.log c i, begins x

/-- Before the call `i` the program has `c` on the socket `h`: it opened that name there, `c` has begun, and no later connection of the
name has. It says no later one, and not the next one: the next may never begin, and one after it may. -/
def Host.Holds (host : Host) (c : Conn) (h : sockets.TcpHandle) (i : Nat) : Prop :=
  (host.before i).1.nm h = some c.nm ∧ host.Begun c i ∧
    ∀ place later, c.place < place → (host.conns (tcpNameId c.nm))[place]? = some later → ¬ host.Begun ⟨c.nm, place, later⟩ i

/-! ## What is given -/

/-- The call `i` put `x` on the log, right behind `before`. -/
def Adds {α : Type} (log : Nat → List α) (i : Nat) (before : List α) (x : α) : Prop :=
  (log i).length ≤ before.length ∧ ∃ after, log (i + 1) = before ++ x :: after

/-- In a run of `n` calls, every segment that one end processes, the other sent in an earlier call, and since then neither sent
more than 2^30 new octets. -/
def Joined {M : Type} (n : Nat) (agreed : Side → TcpProtoSpec.Agreed) (log : Side → Nat → List (Entry M)) : Prop :=
  ∀ e, ∀ i < n, ∀ before x more, Adds (log e) i before (.received x more) → x.d.action = .process →
    ∃ j < i, (∃ before y more, Adds (log e.other) j before (.sent y more) ∧ y.seg = x.seg) ∧
      ∀ d, sentNew (agreed d) (log d (i + 1)) ≤ sentNew (agreed d) (log d j) + 2 ^ 30

/-! ## What the programs did -/

/-- The octets that a call wrote, and on which socket; `room` is what the program had put in the room it was given there. -/
def wrote (room : sockets.TcpHandle → List U8) : ProgramCall → Option (sockets.TcpHandle × List U8)
  | .tcpSend h data (.Ok n) => some (h, data.take n.val)
  | .tcpWritten h n (.Ok ()) => some (h, (room h).take n.val)
  | _ => none

/-- The octets that a call took. Of those taken unseen the program knows only how many: they are `none`. -/
def took : ProgramCall → Option (sockets.TcpHandle × List (Option U8))
  | .tcpTaken h _ (.Ok octets) => some (h, octets.map some)
  | .tcpConsume h n (.Ok ()) => some (h, List.replicate n.val none)
  | _ => none

/-- The octets that a call showed or took. -/
def read : ProgramCall → Option (sockets.TcpHandle × List (Option U8))
  | .tcpShown h _ (.Ok octets) => some (h, octets.map some)
  | call => took call

open Classical in
/-- What the calls of `e` before the call `i` did to `c`, one after the other; `did` says it of one call. -/
def stream {α : Type} (run : Run) (e : Side) (host : Host) (c : Conn)
    (did : Program → ProgramCall → Option (sockets.TcpHandle × List α)) (i : Nat) : List α :=
  (List.range i).flatMap fun j => match run[j]? with
    | some (d, step) => match did (host.before j).1 step.call with
      | some (h, octets) => if d = e ∧ host.Holds c h j then octets else []
      | none => []
    | none => []

/-- What the program at `e` wrote on `c` before the call `i`. -/
def written (run : Run) (e : Side) (host : Host) (c : Conn) : Nat → List U8 := stream run e host c fun g => wrote g.room

/-- What it took from `c` before the call `i`. -/
def taken (run : Run) (e : Side) (host : Host) (c : Conn) : Nat → List (Option U8) := stream run e host c fun _ => took

/-- What was read is the start of what was written: no more of it, and each octet that the program saw is the one at its place. -/
def StartOf (seen : List (Option U8)) (written : List U8) : Prop :=
  seen.length ≤ written.length ∧ ∀ (i : Nat) (octet : U8), seen[i]? = some (some octet) → written[i]? = some octet

/-- In every call that shows the program at `e` octets of its connection, those that it took before and these are the start of what the
other program had written on the other connection by then. -/
def ReadsWhatWasWritten (run : Run) (host : Side → Host) (conn : Side → Conn) : Prop :=
  ∀ e i step h octets, run[i]? = some (e, step) → read step.call = some (h, octets) → (host e).Holds (conn e) h i →
    StartOf (taken run e (host e) (conn e) i ++ octets) (written run e.other (host e.other) (conn e.other) i)

end

/-- The statement, for a stack that shows `shows`. There are records for the calls of each host, and the claim holds with all that there
are. -/
def Correct (shows : ∀ p, Shows p) : Prop :=
  ∃ o : Offsets, ∀ (run : Run) (ran : ∀ e, Ran shows (callsOf run e)),
    (∀ e, ∃ host, OnRecord o run e (ran e) host) ∧
      ∀ host : Side → Host, (∀ e, OnRecord o run e (ran e) (host e)) →
        ∀ conn : Side → Conn, (∀ e, (host e).Has run.length (conn e)) →
          Joined run.length (fun e => (conn e).inc.agreed) (fun e => (host e).log (conn e)) → ReadsWhatWasWritten run host conn

/-- **One connection between two hosts.** For the stack that runs. -/
def PairDelivers : Prop := Correct fun _ _ _ => RunStepOf

end StackAccept.OnePair
