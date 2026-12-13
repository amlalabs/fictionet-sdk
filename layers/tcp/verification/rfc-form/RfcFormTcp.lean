import RfcRefines
import TcpProtoSpec.Endpoint

/-! # `rfc/tcp` read as core's `Rfc`, for one TCP part

`TcpProtoSpec.form` reads the endpoint rules of `rfc/tcp` as they are: a
predicate on one connection's log, for one value of what the handshake
agreed (`Agreed`) and the configuration's other parameters. A part's events
are read as a sequence of such logs, one per incarnation of the connection,
as `rfc/tcp` states them (`Reads`, below). The RFC allows the part's events
when every connection log is a correct endpoint log (`EndpointTrace`), and
they are finished when every one is a complete one (`EndpointFinished`).

The endpoint log keeps no entry for octets the receiver drops ("dropped or
reset octets leave no entry", `Rx`), and its reset entry keeps the octets
without IP's facts. So this reading adds two events beside the log's
entries: a segment dropped for an error it has (`Received net bytes (.drop
e)`), and a segment reset for an illegal option length, which is the log's
`optionReset` entry with the facts kept. A log entry `optionReset` on its
own is not allowed here, so every reset comes with the segment it was for.

* Below: what IP hands this connection: a segment with IP's facts, an ICMP
  error, and the path and source facts the log records as inputs.
* Above: the application's calls (`UserAsk`: every `UserCall`, with RECEIVE
  carrying no response octets, since its returned octets go up).
* Up: what TCP tells the application (`Report`), the data a RECEIVE
  returns, and the error a refused call is answered with.
* Down: a segment to IP, with its IP fields, and negative advice.
* Every entry is timed: the log's own times.

The rest of the log (timers, RTT samples, congestion state, loss, deletion)
is this side's own and crosses no side. -/

open Machines

namespace TcpProtoSpec

/-- A segment IP handed this connection: its octets, IP's facts about it
(the shared `StackBoundary.Arrival` record, without the decoded segment,
which is TCP's reading), and the local address and IP options (`RecvMore`). -/
structure SegmentIn where
  bytes : Bytes
  facts : StackBoundary.Arrival Unit
  ip : RecvMore

/-- The segment a received entry was. -/
def Rx.input (x : Rx) (m : RecvMore) : SegmentIn :=
  ⟨x.bytes, ⟨(), x.arrival.broadcastDestination, x.arrival.sourceValid, x.arrival.more,
    x.arrival.ce, x.arrival.returnRoute, x.arrival.sourceUnspecified⟩, m⟩

/-- An event of one connection: an entry of the endpoint log, a segment
dropped, a segment reset, or an entry rebuilt from a SYN cookie. -/
inductive Ev (Message : Type) where
  | entry (e : Entry Message)
  | dropped (t : Nat) (s : SegmentIn) (e : DecodeError)
  | reset (t : Nat) (s : SegmentIn) (e : DecodeError)
  /-- An entry the record rebuilds from a cookie <ACK> ("the acknowledgement
  number (along with several other fields) in the ACK that completes the
  handshake can be used to reconstruct the state to be put into the TCB",
  RFC 4987 §3.6). It is in the connection's log and crosses no side: the
  host answered the <SYN> itself, earlier (`HostEv.cookie`). -/
  | rebuilt (e : Entry Message)

variable {Message : Type}

/-- The endpoint log entries of the events. -/
def entries : List (Ev Message) → List (Entry Message)
  | [] => []
  | .entry e :: es => e :: entries es
  | .dropped .. :: es => entries es
  | .reset t s e :: es => .optionReset t s.bytes e :: entries es
  | .rebuilt e :: es => e :: entries es

/-- The event is an entry rebuilt from a SYN cookie. -/
def Ev.isRebuilt : Ev Message → Bool
  | .rebuilt _ => true
  | _ => false

theorem HostCalls.Uniq.entries_append {Message : Type} (a b : List (Ev Message)) :
    entries (a ++ b) = entries a ++ entries b := by
  induction a with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [entries, ih]

theorem HostCalls.Uniq.entries_subset {before after : List (Ev Message)}
    (included : before ⊆ after) : entries before ⊆ entries after := by
  induction before with
  | nil => exact fun _ member => nomatch member
  | cons e rest ih =>
    intro x hx
    rw [show e :: rest = [e] ++ rest from rfl, entries_append] at hx
    rcases List.mem_append.mp hx with here | later
    · obtain ⟨pre, post, split⟩ := List.mem_iff_append.mp (included List.mem_cons_self)
      rw [split, show e :: post = [e] ++ post from rfl, entries_append, entries_append]
      exact List.mem_append_right _ (List.mem_append_left _ here)
    · exact ih (fun _ h => included (List.mem_cons_of_mem e h)) later

theorem HostCalls.Uniq.proj_append {Message : Type} (a b : List (Entry Message)) :
    proj (a ++ b) = proj a ++ proj b := by
  simp [proj, List.filterMap_append]

/-- The events this reading adds are what `rfc/tcp` says of them: a dropped
segment has the error, every reset comes with its segment, and a rebuilt
entry is a segment received or sent. -/
def Ev.Ok (net : Network) : Ev Message → Prop
  | .entry (.optionReset ..) => False
  | .entry _ => True
  | .dropped _ s e => Received net s.bytes (.drop e)
  | .reset _ s e => Received net s.bytes (.reset e)
  | .rebuilt (.received ..) | .rebuilt (.sent ..) => True
  | .rebuilt _ => False

/-- What IP hands one connection. -/
inductive FromIp (Message : Type) where
  | segment (s : SegmentIn)
  | icmp (e : IcmpError Message)
  | pathMtuConfirmed (transportLimit : Nat)
  | pathProbeRequested (seq : UInt32) (transportLimit : Nat)
  | interfaceMtus (mtus : List Nat)
  | sourceSelected (address : AddressesRoutes.Address)
  | memoryLost

/-- What TCP tells the application. -/
inductive ToUser where
  | report (r : Report)
  | data (d : Bytes)
  /-- A call answered with an error and not serviced (RFC 9293 §3.10). -/
  | refused (e : CallError)
  /-- An accepted SEND, CLOSE, ABORT, or per-connection setting call. -/
  | taken
  /-- An accepted STATUS call (RFC 9293 §3.10.6). -/
  | status

/-- What TCP gives IP. -/
inductive ToIp where
  | segment (bytes : Bytes) (ect dontFragment : Bool) (more : SendMore)
  | negativeAdvice

def Ev.below : Ev Message → List (FromIp Message)
  | .entry (.received x m) => [.segment (x.input m)]
  | .entry (.icmp _ e) => [.icmp e]
  | .entry (.wire (.pathMtuConfirmed _ l)) => [.pathMtuConfirmed l]
  | .entry (.wire (.pathProbeRequested _ seq l)) => [.pathProbeRequested seq l]
  | .entry (.interfaceMtus _ mtus) => [.interfaceMtus mtus]
  | .entry (.sourceSelected _ a) => [.sourceSelected a]
  | .entry (.memoryLost _) => [.memoryLost]
  | .dropped _ s _ | .reset _ s _ => [.segment s]
  | _ => []

/-- What the application asks of one TCP connection: every `UserCall` with the
returned octets erased from `receive` (those go up in `ToUser.data`), so both
accepted and refused `RECEIVE` calls emit one request on `above`. -/
inductive UserAsk where
  | openActive (localAddress : Option AddressesRoutes.Address) (remoteBroadcast : Bool) (route : Option (List Nat))
  | openPassive (localAddress : Option AddressesRoutes.Address)
  | send (data : Bytes) (urgent push : Bool)
  | receive
  | close
  | release
  | abort
  | status
  | setNagle (on : Bool)
  | setCubic (on : Bool)
  | setTimestampOffer (on : Bool)
  | setEcnOffer (on : Bool)
  | setAckDelay (ms : Nat)
  | setR2 (r2 : Option Threshold)
  | setUserTimeout (ms : Option Nat)
  | setFinTimeout (ms : Nat)
  | setKeepAlive (on : Bool) (idleMs : Nat)
  | setReports (on : Bool)
  | setDiffserv (value : Nat)
  | setTtl (value : Nat)
  | setChallengeLimit (n : Nat)
  | setChallengeInterval (ms : Nat)
  /-- An implementation-local call without an endpoint setting effect. -/
  | setLocal
deriving DecidableEq, Repr

/-- The request half of a `UserCall`: erases the returned octets of `receive`. -/
def UserCall.toAsk : UserCall → UserAsk
  | .openActive la rb rt => .openActive la rb rt
  | .openPassive la => .openPassive la
  | .send d u p => .send d u p
  | .receive _ => .receive
  | .close => .close
  | .release => .release
  | .abort => .abort
  | .status => .status
  | .setNagle on => .setNagle on
  | .setCubic on => .setCubic on
  | .setTimestampOffer on => .setTimestampOffer on
  | .setEcnOffer on => .setEcnOffer on
  | .setAckDelay ms => .setAckDelay ms
  | .setR2 r2 => .setR2 r2
  | .setUserTimeout ms => .setUserTimeout ms
  | .setFinTimeout ms => .setFinTimeout ms
  | .setKeepAlive on ms => .setKeepAlive on ms
  | .setReports on => .setReports on
  | .setDiffserv v => .setDiffserv v
  | .setTtl v => .setTtl v
  | .setChallengeLimit n => .setChallengeLimit n
  | .setChallengeInterval ms => .setChallengeInterval ms

/-- Every application call (accepted or refused, including `RECEIVE`) emits
exactly one `UserAsk` on `above`; a `RECEIVE`'s returned octets go up via
`Ev.up`. -/
def Ev.above : Ev Message → List UserAsk
  | .entry (.user _ c) => [c.toAsk]
  | .entry (.refused _ c _) => [c.toAsk]
  | _ => []

def Ev.up : Ev Message → List ToUser
  | .entry (.report _ r) => [.report r]
  | .entry (.user _ (.receive d)) => [.data d]
  | .entry (.user _ (.openActive ..)) => []
  | .entry (.user _ (.openPassive ..)) => []
  | .entry (.user _ .status) => [.status]
  | .entry (.user _ _) => [.taken]
  | .entry (.refused _ _ e) => [.refused e]
  | _ => []

def Ev.down : Ev Message → List ToIp
  | .entry (.sent x m) => [.segment x.bytes x.ect x.dontFragment m]
  | .entry (.negativeAdvice _) => [.negativeAdvice]
  | _ => []

def Ev.time : Ev Message → Option Nat
  | .entry e | .rebuilt e => some e.time
  | .dropped t .. | .reset t .. => some t

/-! ## One part, many connection logs

`rfc/tcp` states one connection's log, and lets nothing follow its end
(`ended`, `EventOk`). It states the connection's incarnations as separate
logs: a deleted or reset connection's log ends; SYN-RECEIVED after a
passive OPEN returns to LISTEN and "this connection's log ends"
(`RxAction.toListen`); a SYN that reopens the connection from TIME-WAIT
ends its log and opens the next one, and `ReopenOk` states the two (and the
TIME-WAIT log again, when the reopened one goes back).

So one TCP part is read as a sequence of connection logs (`Conn`), each
checked by the endpoint rules of `rfc/tcp` with its own agreed values, and
each after the first starting where the one before ended (`Follows`):

* `fresh`: the one before was deleted or reset (the TCB is gone, §3.10.5,
  §3.10.7, §3.10.8): it starts empty.
* `listen`: the one before returned to LISTEN (§3.10.7.4 "return this
  connection to LISTEN state"): it starts with the one before as it was in
  LISTEN (`startPrefix`, the longest prefix whose `phase` is `start`).
* `reopened`: the one before ended with a SYN taken with
  `RxAction.reopen`: it starts with that arrival entered with its own
  decision (`ReopenOk`: "`opened` starts with the same arrival").
* `resumed`: the reopened one returned to LISTEN: it is the TIME-WAIT log
  again, without the SYN, with its agreed values (`ReopenOk` (2): "`rest`
  continues `old` as if the SYN had not arrived").

`ReopenOk` holds of each reopened log, the log before it, and what the
resumed log after it adds. No rule of `rfc/tcp` changes. -/

/-- Where a connection log of the part starts. `resumed r` carries whether the
resumed TIME-WAIT incarnation itself began from a TIME-WAIT reopen (`r = b.start.isReopened`). -/
inductive Start where
  | fresh
  | listen
  | reopened
  | resumed (reopened : Bool)
deriving DecidableEq, Repr

/-- Whether a connection log began from TIME-WAIT reopen (directly or resumed
from a TIME-WAIT incarnation that itself began from TIME-WAIT reopen). -/
def Start.isReopened : Start → Bool
  | .reopened => true
  | .resumed r => r
  | _ => false

/-- Whether a connection log is a resumed TIME-WAIT incarnation. -/
def Start.isResumed : Start → Bool
  | .resumed _ => true
  | _ => false

/-- One connection log of the part: where it starts, its agreed values,
what it starts with from the log before (`carried`), and the part's own
events in it (`own`). -/
structure Conn (Message : Type) where
  start : Start
  agreed : Agreed
  carried : List (Ev Message)
  own : List (Ev Message)

/-- The connection's endpoint log. -/
def Conn.log (c : Conn Message) : List (Ev Message) := c.carried ++ c.own

/-- Its protocol log. -/
def Conn.proto (c : Conn Message) : List Event := proj (entries c.log)

theorem Conn.log_eq (c : Conn Message) : c.log = c.carried ++ c.own := rfl

theorem Conn.proto_eq (c : Conn Message) : c.proto = proj (entries c.log) := rfl

/-- The longest prefix of a connection log before this side sent or
processed anything (`Phase.start`): the connection in LISTEN. -/
def startPrefix (a : Agreed) (l : List (Ev Message)) : List (Ev Message) :=
  l.take (((List.range (l.length + 1)).filter fun n =>
    phase a (proj (entries (l.take n))) == .start).getLast?.getD 0)

/-- Whether a `UserCall` is one of the per-connection settings that persist on a
listener's name across passive `SYN-RECEIVED -> LISTEN` (`listen_again`). -/
abbrev isListenerSetting : UserCall → Bool := UserCall.isSetting

def Ev.setting : Ev Message → Bool
  | .entry e | .rebuilt e => e.setting
  | _ => false

/-- Accepted setting calls carried from an earlier incarnation. -/
def settingsCarried (l : List (Ev Message)) : List (Ev Message) :=
  l.filter Ev.setting

theorem settingsCarried_proj (l : List (Ev Message)) :
    proj (entries (settingsCarried l)) = [] := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    by_cases hkeep : e.setting = true
    · have hcar : settingsCarried (e :: es) = [e] ++ settingsCarried es :=
        List.filter_cons_of_pos hkeep
      have hquiet : proj (entries [e]) = [] := by
        cases e with
        | entry en | rebuilt en =>
          cases en with
          | user t c => cases c <;> first | rfl | cases hkeep
          | _ => first | rfl | cases hkeep
        | _ => rfl
      rw [hcar, HostCalls.Uniq.entries_append, HostCalls.Uniq.proj_append, hquiet, ih]
      rfl
    · have hcar : settingsCarried (e :: es) = settingsCarried es :=
        List.filter_cons_of_neg hkeep
      rw [hcar, ih]

theorem settingsCarried_lastCall {α : Type} (l : List (Ev Message)) (f : UserCall → Option α)
    (hf : ∀ c, c.isSetting = false → f c = none) :
    lastCall (entries (settingsCarried l)) f = lastCall (entries l) f := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    have hcons (xs : List (Ev Message)) : entries (e :: xs) = entries [e] ++ entries xs := by
      exact HostCalls.Uniq.entries_append [e] xs
    by_cases hkeep : e.setting = true
    · have hcar : settingsCarried (e :: es) = e :: settingsCarried es :=
        List.filter_cons_of_pos hkeep
      rw [hcar, hcons (settingsCarried es), hcons es, lastCall_append, lastCall_append, ih]
    · have hcar : settingsCarried (e :: es) = settingsCarried es :=
        List.filter_cons_of_neg hkeep
      rw [hcar, hcons es, lastCall_append, ← ih]
      have hnone : lastCall (entries [e]) f = none := by
        cases e with
        | entry en | rebuilt en =>
          cases en with
          | user t c =>
            have hc : c.isSetting = false := Bool.eq_false_iff.mpr hkeep
            simp [entries, lastCall, hf c hc]
          | _ => rfl
        | _ => rfl
      rw [hnone]
      simp

/-- Dropping protocol events keeps every setting, including explicit disables. -/
theorem settingsCarried_read (defaults : Settings) (l : List (Ev Message)) :
    Settings.read defaults (entries (settingsCarried l)) = Settings.read defaults (entries l) := by
  simp only [Settings.read, Settings.mk.injEq]
  repeat' apply And.intro
  all_goals
    congr 1
    exact settingsCarried_lastCall l _ (by
      intro c h
      cases c <;> simp_all [UserCall.isSetting])

/-- The carried prefix for a passive return to LISTEN. -/
def listenCarried (a : Agreed) (l : List (Ev Message)) : List (Ev Message) :=
  let pre := startPrefix a l
  pre ++ (l.drop pre.length).filter fun
    | .entry (.user _ c) | .rebuilt (.user _ c) => isListenerSetting c
    | _ => false

theorem startPrefix_prefix (a : Agreed) (l : List (Ev Message)) : startPrefix a l <+: l :=
  List.take_prefix _ _

theorem listenCarried_eq (a : Agreed) (l : List (Ev Message)) :
    listenCarried a l = startPrefix a l ++ settingsCarried (l.drop (startPrefix a l).length) := by
  unfold listenCarried settingsCarried
  dsimp only
  apply congrArg (List.append _)
  apply List.filter_congr
  intro e _
  cases e with
  | entry en | rebuilt en => cases en <;> rfl
  | _ => rfl

theorem HostCalls.Uniq.proj_listenCarried (a : Agreed) (l : List (Ev Message)) :
    proj (entries (listenCarried a l)) = proj (entries (startPrefix a l)) := by
  rw [listenCarried_eq, HostCalls.Uniq.entries_append, HostCalls.Uniq.proj_append,
    settingsCarried_proj, List.append_nil]

theorem listenCarried_read (defaults : Settings) (a : Agreed) (l : List (Ev Message)) :
    Settings.read defaults (entries (listenCarried a l)) = Settings.read defaults (entries l) := by
  have split := List.take_append_drop (startPrefix a l).length l
  rw [← List.prefix_iff_eq_take.mp (startPrefix_prefix a l)] at split
  rw [listenCarried_eq, HostCalls.Uniq.entries_append, Settings.read_append, settingsCarried_read,
    ← Settings.read_append, ← HostCalls.Uniq.entries_append, split]

/-- A fresh incarnation starts from the incoming SYN and keeps the settings
requested on the connection before it. -/
def reopenCarried (l : List (Ev Message)) (y : Rx) (m : RecvMore) : List (Ev Message) :=
  settingsCarried l ++ [.entry (.received y m)]

/-- A failed reopen restores the preceding protocol log and keeps the
settings requested during the tentative handshake. -/
def resumeCarried (old : List (Ev Message)) (opened : List (Ev Message)) : List (Ev Message) :=
  old.dropLast ++ settingsCarried opened

@[simp] theorem reopenCarried_getLast (l : List (Ev Message)) (y : Rx) (m : RecvMore) :
    (reopenCarried l y m).getLast? = some (.entry (.received y m)) := by
  simp [reopenCarried]

theorem reopenCarried_proj (l : List (Ev Message)) (y : Rx) (m : RecvMore) :
    proj (entries (reopenCarried l y m)) = [.received y] := by
  rw [reopenCarried, HostCalls.Uniq.entries_append, HostCalls.Uniq.proj_append,
    settingsCarried_proj]
  rfl

theorem resumeCarried_proj (old opened : List (Ev Message)) :
    proj (entries (resumeCarried old opened)) = proj (entries old.dropLast) := by
  rw [resumeCarried, HostCalls.Uniq.entries_append, HostCalls.Uniq.proj_append,
    settingsCarried_proj, List.append_nil]

theorem reopenCarried_read (defaults : Settings) (l : List (Ev Message)) (y : Rx) (m : RecvMore) :
    Settings.read defaults (entries (reopenCarried l y m)) = Settings.read defaults (entries l) := by
  rw [reopenCarried, HostCalls.Uniq.entries_append, Settings.read_append, settingsCarried_read]
  rfl

theorem resumeCarried_read (defaults : Settings) (old opened : List (Ev Message)) :
    Settings.read defaults (entries (resumeCarried old opened)) =
      Settings.read (Settings.read defaults (entries old.dropLast)) (entries opened) := by
  rw [resumeCarried, HostCalls.Uniq.entries_append, Settings.read_append, settingsCarried_read]

/-- On a failed reopen the restored log reads the current settings of the
tentative incarnation. -/
theorem resumeCarried_read_latest (defaults : Settings) (old opened : List (Ev Message))
    (x y : Rx) (mx my : RecvMore)
    (hlast : old.getLast? = some (.entry (.received x mx))) :
    Settings.read defaults (entries (resumeCarried old opened)) =
      Settings.read defaults (entries (reopenCarried old y my ++ opened)) := by
  have hne : old ≠ [] := by
    intro he
    rw [he] at hlast
    cases hlast
  obtain ⟨pre, last, hsp⟩ := (List.eq_nil_or_concat old).resolve_left hne
  rw [List.concat_eq_append] at hsp
  have hx : old.getLast? = some last := by rw [hsp]; simp
  rw [hlast] at hx
  cases hx
  have hread : Settings.read defaults (entries old.dropLast) = Settings.read defaults (entries old) := by
    rw [hsp, List.dropLast_concat, HostCalls.Uniq.entries_append, Settings.read_append]
    rfl
  rw [resumeCarried_read, hread, HostCalls.Uniq.entries_append, Settings.read_append, reopenCarried_read]

/-- The next log follows the way the current incarnation ended. A failed
handshake after a TIME-WAIT handoff returns to LISTEN. -/
def nextStart (c : Conn Message) (_before : Option (Conn Message) := none) : Start :=
  match c.proto.getLast? with
  | some (.received x) =>
    if x.d.action = .toListen then .listen
    else if x.d.action = .reopen then .reopened
    else .fresh
  | some (.closed _ .toListenTimeout) => .listen
  | some (.closed _ (.hardIcmp passive)) =>
    if passive then .listen else .fresh
  | _ => .fresh

/-- A listener timeout starts the next log in LISTEN. -/
theorem nextStart_of_listen_timeout {c : Conn Message} {before : Option (Conn Message)}
    {t : Nat} (last : c.proto.getLast? = some (.closed t .toListenTimeout)) :
    nextStart c before = .listen := by
  simp only [nextStart, last]

/-- A TIME-WAIT donor leaves a fresh slot after handing the tuple to LISTEN. -/
theorem nextStart_of_handoff {c : Conn Message} {before : Option (Conn Message)}
    {t : Nat} (last : c.proto.getLast? = some (.closed t .handOff)) :
    nextStart c before = .fresh := by
  simp only [nextStart, last]

/-- `d` follows `c` (and `before`, the log before `c`): `c` ended, and `d`
starts where `c` ended, or afresh where `c` ended toward LISTEN (a host
returns it to LISTEN: `HostForm.ToListenOk`). -/
def Follows (before : Option (Conn Message)) (c d : Conn Message) : Prop :=
  ended c.proto = true ∧
  (d.start = nextStart c before ∨ (nextStart c before = .listen ∧ d.start = .fresh)) ∧
  match d.start with
  | .fresh => d.carried = []
  | .listen => d.carried = listenCarried c.agreed c.log
  | .reopened => ∃ x y m, c.log.getLast? = some (.entry (.received x m)) ∧
      y.d.action = .process ∧ d.carried = reopenCarried c.log y m
  | .resumed _ => False

/-- Each log after the first follows the one before. -/
def Linked (before : Option (Conn Message)) : List (Conn Message) → Prop
  | c :: d :: rest => Follows before c d ∧ Linked (some c) (d :: rest)
  | _ => True

/-- What a resumed log adds, if the next log is one. -/
def resumedOwn : List (Conn Message) → List (Ev Message)
  | d :: _ => if d.start.isResumed then d.own else []
  | [] => []

/-- A log whose duties the resumed log after the next carries: the next is
reopened and the one after it resumes this one. -/
def Superseded : List (Conn Message) → Prop
  | d :: e :: _ => d.start = .reopened ∧ e.start.isResumed = true
  | _ => False

/-- `P` holds of every log not superseded. -/
def AllLive (P : Conn Message → Prop) : List (Conn Message) → Prop
  | [] => True
  | c :: rest => (¬ Superseded rest → P c) ∧ AllLive P rest

/- RFC 9293 §3.10.7.1, verbatim:

   3.10.7.1.  CLOSED STATE

      If the state is CLOSED (i.e., TCB does not exist), then

         all data in the incoming segment is discarded.  An incoming
         segment containing a RST is discarded.  An incoming segment not
         containing a RST causes a RST to be sent in response.
-/

/- RFC 9293 §3.6.1, verbatim:

   When a connection is closed actively, it MUST linger in the TIME-WAIT
   state for a time 2xMSL (Maximum Segment Lifetime) (MUST-13).
   However, it MAY accept a new SYN from the remote TCP endpoint to
   reopen the connection directly from TIME-WAIT state (MAY-2), if it:

   (1)  assigns its initial sequence number for the new connection to be
        larger than the largest sequence number it used on the previous
        connection incarnation, and

   (2)  returns to TIME-WAIT state if the SYN turns out to be an old
        duplicate.
-/

/-- The untimed rules of `TcpProtoSpec.ValidTrace`: every rule of `ValidTrace`
except the 500 ms ACK deadline (`AckDeadlinesOk`, MUST-40), which is a timed
obligation belonging to `Finished` / `Recoverable` rather than `Allowed` (so a
late call after an unacknowledged arrival remains allowed as an event, while
making the log unrecoverable). `rfc/tcp` itself is unchanged; see
`validTrace_iff_untimed_and_ackDeadlines`. -/
def ValidTraceUntimed {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (tr : List Event) : Prop :=
  ConnectionPortsOk tr ∧ fixedHeaderLen ≤ (cfgOf secret).mmsR ∧ (cfgOf secret).mmsR ≤ maxSegmentLen net ∧
  (∀ cap, (cfgOf secret).maxSndWndCap = some cap →
    (sndState a tr).maxWnd ≤ cap ∧ cap ≤ 65535 * 2 ^ maxShift) ∧
  fixedHeaderLen ≤ ((cfgOf secret).pathVersion net.version).initialPathLimit ∧
  ((cfgOf secret).pathVersion net.version).initialPathLimit ≤ maxSegmentLen net ∧
  TimesOk tr ∧
  (a.tsOk = true →
    (txs tr).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
    TsClockOk (cfgOf secret).clock tolPpm (bytesSent tr) mslMs) ∧
  (!(ourSyns tr).isEmpty = true → IsnClockOk (cfgOf secret).isnClock tolPpm ∧ IsnKeyedOk cfgOf) ∧
  AckCountOk a tr ∧
  ∀ pe ∈ withPrefix tr, EventOk net (cfgOf secret) a pe

/-- TIME-WAIT has already consumed the peer's FIN. -/
theorem timeWait_peer_fin_present {a : Agreed} {p : List Event}
    (live : timeWait a p = true) : (peerFinSeq a p).isSome = true := by
  unfold timeWait at live
  exact (Bool.and_eq_true_iff.mp live).2

/-- An active timestamp agreement was negotiated in the connection history. -/
theorem tsOkNow_agreed {a : Agreed} {p : List Event}
    (enabled : tsOkNow a p = true) : a.tsOk = true := by
  unfold tsOkNow at enabled
  simp only [Bool.and_eq_true] at enabled
  exact enabled.1.1.2

/-- Read the most recent peer timestamp from the connection's state. -/
theorem lastTsVal_of_state {a : Agreed} {p : List Event} {state : TsConn}
    (found : tsState a p = some state) : lastTsVal a p = some state.st.tsRecent := by
  simp [lastTsVal, found]

theorem ValidTraceUntimed.event_ok {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {tr : List Event}
    (trace : ValidTraceUntimed cfgOf secret net tolPpm a tr)
    {pe : List Event × Event} (member : pe ∈ withPrefix tr) :
    EventOk net (cfgOf secret) a pe := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := trace
  exact events pe member

theorem EventOk.received_action {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Rx} (event : EventOk net cfg a (p, .received x)) :
    if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
      x.d.action = .dropSilent
    else ActionOk net cfg a p x := by
  obtain ⟨_, _, _, _, _, _, received⟩ := event
  have receive : RecvOk net cfg a p x := received
  obtain ⟨_, _, _, _, _, _, _, action, _⟩ := receive
  exact action

structure SynchronizedSendForm (a : Agreed) (p : List Event) (seg : Segment) : Prop where
  synchronized : synced a p = true
  ack : seg.header.flags.ack = true
  seq_le_next : le32 seg.header.seq (sndState a p).nxt = true
  empty_seq : seg.segLen = 0 → keepAliveForm (sndState a p) seg = false →
    seg.header.seq = (sndState a p).nxt
  rcv_next : RcvNxtOk a p seg.header.ack

theorem SendRules.synchronized_form {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {tx : Tx} (rules : SendRules net cfg a p tx)
    (noSyn : tx.seg.header.flags.syn = false) (noRst : tx.seg.header.flags.rst = false) :
    SynchronizedSendForm a p tx.seg := by
  obtain ⟨_, _, _, _, _, _, synchronized, _⟩ := rules
  obtain ⟨synced, ack, seq, empty, next⟩ := synchronized noSyn noRst
  exact ⟨synced, ack, seq, empty, next⟩

theorem EventOk.sent_held_queued {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Tx} (event : EventOk net cfg a (p, .sent x))
    {y : UInt32} (held : x.loc.held y = true) :
    ∃ q, receiveState a p = some q ∧ y ∈ q.queued ∧ q.fin ≠ some y := by
  have rules := event.sent_rules
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, held_queued, _⟩ := rules
  exact held_queued y held

/-- Exact bridge lemma: `ValidTrace` is `ValidTraceUntimed` together with
`AckDeadlinesOk` (MUST-40). -/
theorem validTrace_iff_untimed_and_ackDeadlines {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (tolPpm : Nat) (a : Agreed) (tr : List Event) :
    ValidTrace cfgOf secret net tolPpm a tr ↔
      ValidTraceUntimed cfgOf secret net tolPpm a tr ∧ AckDeadlinesOk a tr := by
  unfold ValidTrace ValidTraceUntimed
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12⟩, h10⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12⟩, h10⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- The untimed rules of `TcpProtoSpec.EndpointTrace`: every endpoint rule
with `ValidTraceUntimed` in place of `ValidTrace`. -/
def EndpointTraceUntimed {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (cfg : EndpointConfig)
    (a : Agreed) (tr : List (Entry Message)) (reopened : Bool := false)
    (staleOffer : Nat → List (Option Bool) := fun _ => [])
    (handedOff : Bool := false) (cookie : Bool := false) : Prop :=
  ShapeOk tr ∧ EntryTimesOk tr ∧ cfg.Valid ∧
  (cfgOf secret).timestampsForNew = cfg.timestampsForNew ∧
  ValidTraceUntimed cfgOf secret net tolPpm a (proj tr) ∧
  RttClearOk cfg.rto a tr ∧ RetransmitTimingOkFor cfg.rto a tr (cfgOf secret).delayedPathMtuRetry ∧ TimeoutResendOk a tr ∧
  RttSamplesOk a tr ∧ RttPerRttOkWith cookie a tr ∧
  R1Ok cfg a tr ∧ R2Ok cfg a tr ∧ TimeoutCloseOk cfg a tr ∧ KeepAliveOk cfg a tr ∧
  CongestionRecordsOk (cfgOf secret) cfg.rto net a tr ∧ CaPerRttOk a tr ∧ CwndBoundOk a tr ∧ EceTimerOk cfg.rto a tr ∧
  EcnResponseOk a tr ∧ CwndReducedOk a tr ∧
  CloseReportOk a tr ∧ UrgentReportOk a tr ∧ SendUrgentOk a tr ∧ WindowUpdateBackedOk a tr ∧
  UserCallsStateOk a tr reopened ∧
  OpenOk net tr ∧ PushOk cfg a tr ∧ (IcmpOk cfg a tr ∧ IcmpPathMtuOk (cfgOf secret) a tr) ∧
  IpFieldsOk cfg tr ∧ LossRecoveryOk a tr cfg.rto ∧ LocalAddressOk tr ∧ ReturnRouteFromOptionOk tr ∧
  SendDataOk a tr ∧ SendAfterCloseOk tr ∧ FinAfterCloseOk a tr ∧ AbortCallOk tr ∧ ReceiveDataOk a tr ∧
  AbortCloseOk net (cfgOf secret) a tr (if (cfgOf secret).keepAliveAbortRst then some cfg else none) ∧
    RefusedOk net a tr reopened ∧ CloseCallOk a tr reopened ∧
  LossDetectedOk a tr ∧ SynRequiresOpenOk a tr reopened ∧ UserTimeoutOk a tr ∧ ReportSoundOk cfg a tr ∧
  TimestampOfferOkWith staleOffer a tr reopened ∧
  ChallengeThrottleOk (cfgOf secret) cfg a tr ∧
    IsnClockDrivenOkWith handedOff cookie net (cfgOf secret) a tr reopened ∧
  OrphanCloseOk cfg a tr

/-- The cookie flag only relaxes: a log correct without it is correct with
it. -/
theorem EndpointTraceUntimed.withCookie {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff)
    (cookie : Bool) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie := by
  rcases trace with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, hts, h45, hisn, orphan⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, (rttPerRttOkWith_false_iff a tr).mp h10 |>.withCookie cookie,
    h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, hts, h45, fun hf _ => hisn hf rfl, orphan⟩

theorem EndpointTraceUntimed.valid_trace {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    ValidTraceUntimed cfgOf secret net tolPpm a (proj tr) := by
  obtain ⟨_, _, _, _, valid, _⟩ := trace
  exact valid

theorem EndpointTraceUntimed.events_ok {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    ∀ pe ∈ withPrefix (proj tr), EventOk net (cfgOf secret) a pe :=
  fun _ member => trace.valid_trace.event_ok member

theorem EndpointTraceUntimed.ece_timer {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    EceTimerOk cfg.rto a tr := by
  unfold EndpointTraceUntimed at trace
  iterate 17 (replace trace := trace.2)
  exact trace.1

theorem EndpointTraceUntimed.congestion_records {Message Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    CongestionRecordsOk (cfgOf secret) cfg.rto net a tr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, records, _⟩ := trace
  exact records

theorem EndpointTraceUntimed.user_calls_state {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    UserCallsStateOk a tr reopened := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.open_ok {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    OpenOk net tr := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.icmp_path_mtu {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    IcmpPathMtuOk (cfgOf secret) a tr := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1.2 | replace trace := trace.2)

theorem EndpointTraceUntimed.send_data {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    SendDataOk a tr := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.send_after_close {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    SendAfterCloseOk tr := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.fin_after_close {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    FinAfterCloseOk a tr := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.receive_data {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    ReceiveDataOk a tr := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.refused {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    RefusedOk net a tr reopened := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.close_call {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    CloseCallOk a tr reopened := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.loss_detected {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    LossDetectedOk a tr := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

theorem EndpointTraceUntimed.syn_requires_open {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie) :
    SynRequiresOpenOk a tr reopened := by
  unfold EndpointTraceUntimed at trace
  repeat (first | exact trace.1 | replace trace := trace.2)

/-- Lifting the keep-alive probe-limit abort cause across any appended suffix. -/
theorem keepAliveAbortCause_append_right {a : Agreed}
    {tr sfx : List (Entry Message)} {i : Nat} (hlt : i < tr.length)
    {cfg : EndpointConfig}
    (h : ∃ j te, inResponse tr j i = true ∧ tr[j]? = some (.keepAliveExpired te) ∧
      let q := tr.take j
      let p := proj q
      earliestOutstanding a p = none ∧
      (keepAliveNow cfg q).1 = true ∧
      userTimeoutNow q = none ∧
      2 ≤ keepAlivesUnanswered a p ∧
      (∀ tk, lastKeepAliveTime a p = some tk →
        (tk : Rat) + (rtoAfter cfg.rto a q).rto ≤ (te : Rat)) ∧
      ∃ k x m, j < k ∧ k < i ∧ inResponse tr j k = true ∧ tr[k]? = some (.sent x m) ∧
        x.seg.header.flags.rst = true ∧ x.seg.header.flags.ack = false ∧
        x.seg.header.flags.syn = false ∧ x.seg.header.flags.fin = false ∧
        x.seg.header.seq = (sndState a (proj (tr.take k))).nxt) :
    ∃ j te, inResponse (tr ++ sfx) j i = true ∧ (tr ++ sfx)[j]? = some (.keepAliveExpired te) ∧
      let q := (tr ++ sfx).take j
      let p := proj q
      earliestOutstanding a p = none ∧
      (keepAliveNow cfg q).1 = true ∧
      userTimeoutNow q = none ∧
      2 ≤ keepAlivesUnanswered a p ∧
      (∀ tk, lastKeepAliveTime a p = some tk →
        (tk : Rat) + (rtoAfter cfg.rto a q).rto ≤ (te : Rat)) ∧
      ∃ k x m, j < k ∧ k < i ∧ inResponse (tr ++ sfx) j k = true ∧ (tr ++ sfx)[k]? = some (.sent x m) ∧
        x.seg.header.flags.rst = true ∧ x.seg.header.flags.ack = false ∧
        x.seg.header.flags.syn = false ∧ x.seg.header.flags.fin = false ∧
        x.seg.header.seq = (sndState a (proj ((tr ++ sfx).take k))).nxt := by
  obtain ⟨j, te, hres, hj, heo, hka, hut, hcnt, hrto, k, x, m, hjk, hki, hres_k, hk, hr, ha, hs, hf, hseq⟩ := h
  have hjl := lt_of_inResponse hres
  have htake_j : (tr ++ sfx).take j = tr.take j := List.take_append_of_le_length (by omega)
  have htake_k : (tr ++ sfx).take k = tr.take k := List.take_append_of_le_length (by omega)
  refine ⟨j, te, ?_, by rw [List.getElem?_append_left (by omega)]; exact hj, ?_⟩
  · rw [inResponse_append tr sfx j i (by omega)]; exact hres
  · simp only [htake_j]
    refine ⟨heo, hka, hut, hcnt, hrto, k, x, m, hjk, hki, ?_, by rw [List.getElem?_append_left (by omega)]; exact hk,
      hr, ha, hs, hf, by rw [htake_k]; exact hseq⟩
    rw [inResponse_append tr sfx j k (by omega)]; exact hres_k

theorem EndpointTraceUntimed.congr_staleOffer {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {s₁ s₂ : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (hagree : ∀ i x m, tr[i]? = some (.received x m) →
      isTwSynDrop a (proj (tr.take i)) x = true → s₁ i = s₂ i)
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s₁ handedOff cookie) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s₂ handedOff cookie := by
  rcases trace with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, hts, h45⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, (timestampOfferOkWith_congr hagree).mp hts, h45⟩

theorem EndpointTraceUntimed.timestampOfferOk {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {s : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s handedOff cookie) :
    TimestampOfferOkWith s a tr reopened := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hts, _⟩ := trace
  exact hts

theorem EndpointTraceUntimed.replace_timestampOfferOk {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {s₁ s₂ : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s₁ handedOff cookie)
    (hts : TimestampOfferOkWith s₂ a tr reopened) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s₂ handedOff cookie := by
  rcases trace with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, _, h45⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, hts, h45⟩

theorem EndpointTraceUntimed.isnClockDrivenOk {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {s : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s handedOff cookie) :
    IsnClockDrivenOkWith handedOff cookie net (cfgOf secret) a tr reopened := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hisn, _⟩ := trace
  exact hisn

theorem EndpointTraceUntimed.replace_isnClockDrivenOk {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {s : Nat → List (Option Bool)} {h₁ h₂ cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s h₁ cookie)
    (hisn : IsnClockDrivenOkWith h₂ cookie net (cfgOf secret) a tr reopened) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s h₂ cookie := by
  rcases trace with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, hts, h45, _, orphan⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, hts, h45, hisn, orphan⟩

theorem EndpointTraceUntimed.iff_of_all_none {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {s : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (hnone : ∀ i x m, tr[i]? = some (.received x m) →
      isTwSynDrop a (proj (tr.take i)) x = true → ∀ o ∈ s i, o = none) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened s handedOff cookie ↔
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (handedOff := handedOff)
        (cookie := cookie) := by
  constructor <;> intro trace <;>
    rcases trace with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
      h38, h39, h40, h41, h42, h43, h44, hts, h45⟩
  · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
      h38, h39, h40, h41, h42, h43, h44, (timestampOfferOkWith_iff_of_all_none hnone).mp hts, h45⟩
  · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
      h38, h39, h40, h41, h42, h43, h44, (timestampOfferOkWith_iff_of_all_none hnone).mpr hts, h45⟩

/-- Exact bridge lemma: `EndpointTrace` is `EndpointTraceUntimed` together with
`AckDeadlinesOk` (MUST-40). -/
theorem endpointTrace_iff_untimed_and_ackDeadlines {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) (reopened : Bool := false)
    (staleOffer : Nat → List (Option Bool) := fun _ => [])
    (handedOff : Bool := false) (cookie : Bool := false) :
    EndpointTrace cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie ↔
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie ∧
        AckDeadlinesOk a (proj tr) := by
  unfold EndpointTrace EndpointTraceUntimed
  rw [validTrace_iff_untimed_and_ackDeadlines]
  constructor
  · rintro ⟨h1, h2, h3, h4, ⟨h5a, h5b⟩, hrest⟩
    exact ⟨⟨h1, h2, h3, h4, h5a, hrest⟩, h5b⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5a, hrest⟩, h5b⟩
    exact ⟨h1, h2, h3, h4, ⟨h5a, h5b⟩, hrest⟩

/-- Untimed `ReopenOk`: verbatim `TcpProtoSpec.ReopenOk` with
`ValidTraceUntimed` in place of `ValidTrace`. The 500 ms ACK deadline
(`AckDeadlinesOk`, MUST-40) is enforced in `form.Finished` (where
`reopenOk_of_untimed` upgrades every deferral-free finished log back to
full timed `TcpProtoSpec.ReopenOk`). -/
def ReopenOkUntimed {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat)
    (aOld : Agreed) (old : List Event) (aNew : Agreed) (opened rest : List Event) : Prop :=
  ValidTraceUntimed cfgOf secret net tolPpm aOld old ∧
  ValidTraceUntimed cfgOf secret net tolPpm aNew opened ∧
  (∃ x y tail, old.getLast? = some (.received x) ∧ x.d.action = .reopen ∧
    opened = .received y :: tail ∧ y.t = x.t ∧ y.bytes = x.bytes ∧ y.arrival = x.arrival) ∧
  (∀ iss, (sndState aNew opened).iss = some iss → ReopenIsnOk aOld old iss) ∧
  (((∃ z, opened.getLast? = some (.received z) ∧ z.d.action = .toListen) ∨
    (∃ t, opened.getLast? = some (.closed t .toListenTimeout))) →
    ValidTraceUntimed cfgOf secret net tolPpm aOld (old.dropLast ++ rest) ∧
    ∀ last, opened.getLast? = some last → ∀ e ∈ rest, last.time ≤ e.time) ∧
  ReopenTsForNewOk old aNew

/-- `ReopenOkUntimed` of each reopened log, the log before it, and what the log
after it adds when it is the TIME-WAIT log resumed. -/
def Reopens {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (tolPpm : Nat) : List (Conn Message) → Prop
  | b :: c :: rest =>
    (c.start = .reopened → ReopenOkUntimed cfgOf secret net tolPpm b.agreed b.proto c.agreed c.proto
      (proj (entries (resumedOwn rest)))) ∧ Reopens cfgOf secret net tolPpm (c :: rest)
  | _ => True

/-- Every `ReopenOkUntimed` pair whose traces satisfy `AckDeadlinesOk` (as
enforced in `form.Finished`) satisfies full timed `TcpProtoSpec.ReopenOk`. -/
theorem reopenOk_of_untimed {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat}
    {aOld : Agreed} {old : List Event} {aNew : Agreed} {opened rest : List Event}
    (hu : ReopenOkUntimed cfgOf secret net tolPpm aOld old aNew opened rest)
    (haOld : AckDeadlinesOk aOld old)
    (haNew : AckDeadlinesOk aNew opened)
    (haRes : ((∃ z, opened.getLast? = some (.received z) ∧ z.d.action = .toListen) ∨
      (∃ t, opened.getLast? = some (.closed t .toListenTimeout))) →
      AckDeadlinesOk aOld (old.dropLast ++ rest)) :
    ReopenOk cfgOf secret net tolPpm aOld old aNew opened rest := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
  refine ⟨(validTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm aOld old).2 ⟨h1, haOld⟩,
    (validTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm aNew opened).2 ⟨h2, haNew⟩,
    h3, h4, fun htl => ?_, h6⟩
  obtain ⟨h5a, h5b⟩ := h5 htl
  exact ⟨(validTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm aOld
    (old.dropLast ++ rest)).2 ⟨h5a, haRes htl⟩, h5b⟩

/-- The part's events `log` read as the connection logs `cs`: the first
starts fresh, each later one follows the one before, the reopened ones meet
`ReopenOk`, the part's events are the logs' own events in order with
non-decreasing timestamps across incarnations, the events this reading adds
meet `Ev.Ok`, and every connection log meets the untimed endpoint rules
(`EndpointTraceUntimed`, with `reopened := (c.start == .reopened)` and
`cookie` whether it has entries rebuilt from a SYN cookie). The
500 ms ACK deadline (`AckDeadlinesOk`) is enforced in `form.Finished`. -/
def Reads {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (tolPpm : Nat) (cfg : EndpointConfig) (log : List (Ev Message)) (cs : List (Conn Message)) :
    Prop :=
  (∃ c rest, cs = c :: rest ∧ c.start = .fresh ∧ c.carried = []) ∧
  Linked none cs ∧ Reopens cfgOf secret net tolPpm cs ∧
  (∀ c, cs.getLast? = some c → ended c.proto = true →
    nextStart c = .fresh ∨ nextStart c = .listen) ∧
  log = (cs.map Conn.own).flatten ∧
  List.Pairwise (fun a b => ∀ ta tb, a.time = some ta → b.time = some tb → ta ≤ tb) log ∧
  (∀ e ∈ log, e.Ok net) ∧
  ∀ c ∈ cs, EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed (entries c.log)
    c.start.isReopened (cookie := c.own.any Ev.isRebuilt)

/-- The endpoint rules of `rfc/tcp`, as core reads an RFC spec, for one TCP
part: its events read as connection logs (`Reads`, untimed). The log is
finished when every live connection log meets `EndpointFinished` (which
includes `ValidFinishedTrace` and thus `AckDeadlinesOk`, MUST-40) and every
incarnation meets `AckDeadlinesOk`. -/
def form {Secret : Type} (Message : Type) (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) :
    Rfc (Ev Message) (FromIp Message) ToUser UserAsk ToIp where
  Allowed log := ∃ cs, Reads cfgOf secret net tolPpm cfg log cs
  Finished log := ∃ cs, Reads cfgOf secret net tolPpm cfg log cs ∧
    (∀ c ∈ cs, AckDeadlinesOk c.agreed c.proto) ∧
    AllLive (fun c => EndpointFinished cfgOf secret net tolPpm cfg c.agreed (entries c.log)
      c.start.isReopened (cookie := c.own.any Ev.isRebuilt)) cs
  below := Ev.below
  above := Ev.above
  up := Ev.up
  down := Ev.down
  time := Ev.time

/- RFC 9293 §3.9.2, verbatim:

  When received options are passed up to TCP from the IP layer, a TCP
  implementation MUST ignore options that it does not understand (MUST-
  50).
-/

/-- The IP options passed up on any incoming segment event (`.received`,
`.dropped`, or `.reset`). -/
def Ev.ipOptions? : Ev Message → Option (List (Nat × Bytes))
  | .entry (.received _ m) => some m.ipOptions
  | .dropped _ s _ | .reset _ s _ => some s.ip.ipOptions
  | _ => none

/-- Replace the IP options on an incoming segment event. -/
def Ev.setIpOptions (opts : List (Nat × Bytes)) : Ev Message → Ev Message
  | .entry (.received x m) => .entry (.received x { m with ipOptions := opts })
  | .dropped t s e => .dropped t { s with ip := { s.ip with ipOptions := opts } } e
  | .reset t s e => .reset t { s with ip := { s.ip with ipOptions := opts } } e
  | ev => ev

/-- MUST-50 safety hyperproperty on `Ev` logs (lifted from `IpOptionsIgnored`):
changing, adding, or removing IP options TCP does not understand on any
incoming segment (`.received`, `.dropped`, or `.reset`) leaves a log the
implementation can produce. -/
def FormIpOptionsIgnored (runs : List (Ev Message) → Prop) : Prop :=
  ∀ log i ev old opts, runs log → log[i]? = some ev → ev.ipOptions? = some old →
    opts.filter ipOptionUnderstood = old.filter ipOptionUnderstood →
    runs (log.set i (ev.setIpOptions opts))

/-- Endless-run liveness MUST obligations of `rfc/tcp` that accompany `form`:
MUST-60 (`NoIndefiniteBuffering`), MUST-35/MUST-36 (`ZeroWindowProbed`),
RFC 6298 §5 / RFC 9293 §3.10.8 (`RetransmittedInRun`), RFC 9293 §§3.10.1/4/5
(`CallsCarriedOutInRun`), and RFC 9293 §3.10.7 (`RepliesSent`). -/
def EndpointRunOk (cfg : EndpointConfig) (net : Network) (a : Agreed)
    (r : Nat → Entry Message) : Prop :=
  NoIndefiniteBuffering cfg net a r ∧
  ZeroWindowProbed a r ∧
  RetransmittedInRun a r ∧
  CallsCarriedOutInRun net a r ∧
  ∀ ev : Nat → Event, (∀ n, (List.range n).map ev = proj ((List.range n).map r)) →
    RepliesSent a ev

/-- A finished log is an allowed one. -/
theorem form_finished_allowed {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {log : List (Ev Message)}
    (h : (form Message cfgOf secret net tolPpm cfg).Finished log) :
    (form Message cfgOf secret net tolPpm cfg).Allowed log := by
  obtain ⟨cs, r, -⟩ := h
  exact ⟨cs, r⟩

/-- The empty log is allowed: one fresh connection log with nothing in it,
when the configuration is valid and the empty log is a correct endpoint log. -/
theorem form_allowed_nil {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} (a : Agreed)
    (h : EndpointTrace cfgOf secret net tolPpm cfg a ([] : List (Entry Message))) :
    (form Message cfgOf secret net tolPpm cfg).Allowed [] := by
  refine ⟨[⟨.fresh, a, [], []⟩], ⟨⟨_, [], rfl, rfl, rfl⟩, trivial, trivial, ?_, rfl,
    List.Pairwise.nil, fun _ he => by simp at he, fun c hc => ?_⟩⟩
  · intro d hd hend
    simp only [List.getLast?_singleton, Option.some.injEq] at hd
    subst hd
    cases hend
  · simp only [List.mem_singleton] at hc
    subst hc
    exact ((endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg a [] false).mp h).1

/-- A new connection log may start where one is deleted: after a log that
ended other than by returning to LISTEN or reopening, the part may go on
with a fresh log, which `rfc/tcp`'s one-log reading forbade. -/
theorem reads_fresh {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {log : List (Ev Message)}
    {c : Conn Message} (b : Agreed) (more : List (Ev Message))
    (h : Reads cfgOf secret net tolPpm cfg log [c]) (over : ended c.proto = true)
    (deleted : nextStart c = .fresh) (ok : ∀ e ∈ more, e.Ok net)
    (trace : EndpointTrace cfgOf secret net tolPpm cfg b (entries more))
    (hmoreTime : List.Pairwise (fun x y => ∀ tx ty, x.time = some tx → y.time = some ty → tx ≤ ty) more)
    (hcrossTime : ∀ x ∈ log, ∀ y ∈ more, ∀ tx ty, x.time = some tx → y.time = some ty → tx ≤ ty)
    (hlast : ended (proj (entries more)) = true → nextStart ⟨.fresh, b, [], more⟩ = .fresh) :
    Reads cfgOf secret net tolPpm cfg (log ++ more) [c, ⟨.fresh, b, [], more⟩] := by
  obtain ⟨⟨c', rest, hc, fresh, carried⟩, -, -, -, hlog, hlogTime, okLog, traces⟩ := h
  simp only [List.cons.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  have linked : Linked none [c, (⟨.fresh, b, [], more⟩ : Conn Message)] :=
    ⟨⟨over, Or.inl deleted.symm, rfl⟩, trivial⟩
  have reopens : Reopens cfgOf secret net tolPpm [c, (⟨.fresh, b, [], more⟩ : Conn Message)] :=
    ⟨fun h => Start.noConfusion h, trivial⟩
  refine ⟨⟨c, _, rfl, fresh, carried⟩, linked, reopens, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd hend
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hd
    subst hd
    exact Or.inl (hlast hend)
  · simp [hlog]
  · exact List.pairwise_append.mpr ⟨hlogTime, hmoreTime, hcrossTime⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact okLog e he
    · exact ok e he
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact traces _ List.mem_cons_self
    · simpa [Conn.log, Start.isReopened] using
        ((endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg b
          (entries more) false).mp trace).1.withCookie (more.any Ev.isRebuilt)

/-- Positive witness: an accepted `RECEIVE` emits `[.receive]` on `Ev.above`
and its delivered octets on `Ev.up`, matching refused `RECEIVE` symmetry. -/
theorem witness_receive_above_pos :
    Ev.above (Message := Unit) (.entry (.user 10 (.receive [72, 105]))) = [.receive] ∧
    Ev.up (Message := Unit) (.entry (.user 10 (.receive [72, 105]))) = [.data [72, 105]] ∧
    Ev.above (Message := Unit) (.entry (.refused 10 (.receive []) .connectionClosing)) = [.receive] :=
  ⟨rfl, rfl, rfl⟩

/-- Negative witness: an accepted `RECEIVE` never projects to an empty `Ev.above`
list (fixing the `0 = 1` mismatch with `MeetsRfc.call`). -/
theorem witness_receive_above_neg :
    Ev.above (Message := Unit) (.entry (.user 10 (.receive [72, 105]))) ≠ [] := by
  decide

/-- Positive witness: accepted `SEND`, `CLOSE`, `ABORT`, and `STATUS` emit
length-1 answers on `Ev.up` (matching `MeetsRfc.call`'s `[.up (.answer x)]`),
while `openActive`/`openPassive` keep `Ev.up = []` because `HostForm.Tagged.up`
emits `[.named nm]`. -/
theorem witness_call_up_len_pos :
    Ev.up (Message := Unit) (.entry (.user 10 (.send [1, 2] false false))) = [.taken] ∧
    Ev.up (Message := Unit) (.entry (.user 10 .close)) = [.taken] ∧
    Ev.up (Message := Unit) (.entry (.user 10 .abort)) = [.taken] ∧
    Ev.up (Message := Unit) (.entry (.user 10 .status)) = [.status] ∧
    Ev.up (Message := Unit) (.entry (.user 10 (.openActive none false none))) = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Negative witness: an accepted `SEND` never projects to an empty `Ev.up`. -/
theorem witness_send_up_neg :
    Ev.up (Message := Unit) (.entry (.user 10 (.send [1, 2] false false))) ≠ [] := by
  intro h
  cases h

end TcpProtoSpec
