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
  /-- It refused a segment as too large: it takes `transportLimit` octets. -/
  | sizeRefusal (transportLimit : Nat)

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
  | .entry (.sizeRefusal _ l) => [.sizeRefusal l]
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

/-- The carried prefix for a passive return to LISTEN. -/
def listenCarried (a : Agreed) (l : List (Ev Message)) : List (Ev Message) :=
  let pre := startPrefix a l
  pre ++ (l.drop pre.length).filter fun
    | .entry (.user _ c) | .rebuilt (.user _ c) => isListenerSetting c
    | _ => false

/-- A fresh incarnation starts from the incoming SYN and keeps the settings
requested on the connection before it. -/
def reopenCarried (l : List (Ev Message)) (y : Rx) (m : RecvMore) : List (Ev Message) :=
  settingsCarried l ++ [.entry (.received y m)]

/-- A failed reopen restores the preceding protocol log and keeps the
settings requested during the tentative handshake. -/
def resumeCarried (old : List (Ev Message)) (opened : List (Ev Message)) : List (Ev Message) :=
  old.dropLast ++ settingsCarried opened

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

structure SynchronizedSendForm (a : Agreed) (p : List Event) (seg : Segment) : Prop where
  synchronized : synced a p = true
  ack : seg.header.flags.ack = true
  seq_le_next : le32 seg.header.seq (sndState a p).nxt = true
  empty_seq : seg.segLen = 0 → keepAliveForm (sndState a p) seg = false →
    seg.header.seq = emptySeq a p
  rcv_next : RcvNxtOk a p seg.header.ack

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
  RttClearOk cfg.rto a tr ∧
  (RetransmitTimingOkFor cfg.rto a tr (cfgOf secret).delayedPathMtuRetry ∧ TimerExpiryOk cfg.rto a tr) ∧
  TimeoutResendOk a tr ∧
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

end TcpProtoSpec
