import TcpModel.Conn

/-! # One TCP host

A host's connection records, each in a slot named by a handle (RFC 9293
§3.3.1: "A pair of sockets uniquely identifies each connection"), between
IP below and the applications above, on the shared records of
`TcpModel.Wire`.

* A segment from IP goes to the record of its socket pair; else to a record
  in LISTEN that awaits it; else it is processed in CLOSED (§3.10.7.1) and
  answered with a reset (`rfc/tcp`'s `Lookup.Dispatch`, `ClosedOk`,
  `ListenOk`).
* An OPEN makes a record and names its slot (`Event.Named`); an active OPEN
  sends the SYN (§3.10.1). A record in LISTEN becomes the connection a SYN
  makes of it (§3.10.7.2: "the unspecified fields should be filled in
  now").
* A call names a slot: SEND of octets written in place, RECEIVE of octets
  read in place, CLOSE, ABORT (§3.9.1), STATUS and the settings call.
* A slot tells `Opened` once its connection is synchronized, `Readable`
  when octets are ready, `Writable` when room to write grows, its reports
  and refused calls, and `Closed` with its buffers.

Each record's RFC log is written as it goes (`Tcb.log`): the OPEN that made
it, the segments a record in LISTEN takes or answers, everything its
connection does, and the deletion with its report. When a record goes away,
or goes back to LISTEN, its log is kept in `finished`.

What the host makes is queued (`up`, `down`) and handed over when a
neighbor pulls. -/

namespace TcpModel

open TcpProtoSpec

/-- The host's configuration: every connection's values, and IP's source
selection for an active OPEN that names no local address (RFC 9293
§3.9.1.1, MUST-44: "the local IP address ... is selected by the IP
layer"). -/
structure HostConfig where
  conn : Config
  source : Address → Address

/-- A record: its control block, and for a record that came from a passive
OPEN, what the OPEN awaits (§3.9.1.1). -/
structure Record where
  tcb : Tcb
  awaits : Option Endpoint

/-- The host. -/
structure Host where
  cfg : HostConfig
  slots : List (Handle × Record)
  next : Nat
  /-- Events made for the application, oldest first. -/
  up : List Event
  /-- Requests made for IP, oldest first. -/
  down : List IpRequest
  /-- The latest time a step ran at: a step at an earlier time runs at
  this one, so time never goes back (core's `Rfc.clock`). -/
  clock : Nat := 0
  /-- The RFC logs of the records that went away or went back to LISTEN,
  each as it ended. -/
  finished : List Log := []

namespace Host

/-! ## Equality of the shared records' values -/

def addrEq (a b : Address) : Bool := addrV6 a == addrV6 b && addrOctets a == addrOctets b

def sockEq (a b : Socket) : Bool := addrEq a.address b.address && a.port.val == b.port.val

/-- A record in LISTEN awaits a connection request on the pair (`rfc/tcp`'s
`Lookup.Awaits.takes`): to its port, to its local address when one was
given, from its remote socket when one was given. -/
def takes (e : Endpoint) (l r : Socket) : Bool :=
  e.port.val == l.port.val &&
  (match e.address with | some a => addrEq a l.address | none => true) &&
  (match e.remote with | some s => sockEq s r | none => true)

def pairOf (t : Tcb) : SocketPair := { «local» := t.local', remote := t.remote }

/-- An empty host. -/
def init (cfg : HostConfig) : Host :=
  { cfg, slots := [], next := 1, up := [], down := [], clock := 0, finished := [] }

/-! ## Handing over what a record did -/

def tellEvent (h : Handle) (t : Tcb) : Tell → Event
  | .opened => .Opened h (pairOf t)
  | .readable n => .Stream h (.Readable (u64 n))
  | .writable n => .Writable h (usize n)
  | .report r => .Stream h (.Report (.Report r))
  | .refused e => .Stream h (.Refused e)

def requestsOf (t : Tcb) (segs : List Segment) : List IpRequest :=
  segs.map fun s => sendOf t.local'.address t.remote.address s t.diffserv (some t.ttl)

/-- What the deletion tells the application (RFC 9293 §3.6, MUST-12; §3.10.4):
a normal close at the end of the FIN handshake, "error: closing" for SENDs
still queued when CLOSE deletes a connection in SYN-SENT. -/
def goneReports (t : Tcb) : Gone → List TcpModel.Report
  | .closed .finished | .closed .timeWaitDone => [.ClosedNormally]
  | .closed .userClose => if t.sndBuf.isEmpty then [] else [.Closing]
  | _ => []

/-- The deletion in the log, and its reports after it. -/
def goneEntries (now : Nat) (t : Tcb) (why : Gone) : Log :=
  (match why with
   | .closed c => [.wire (.closed now c)]
   | .reset => []) ++
  ((goneReports t why).filterMap rfcReport).map (Entry.report now)

def setSlot (s : Host) (h : Handle) (r : Record) : Host :=
  { s with slots := s.slots.map fun p => if p.1 == h then (h, r) else p }

def dropSlot (s : Host) (h : Handle) : Host :=
  { s with slots := s.slots.filter fun p => !(p.1 == h) }

def find (s : Host) (h : Handle) : Option Record := (s.slots.find? (·.1 == h)).map (·.2)

/-- Carry out a record's step: its segments and anything the windows now
allow go down, its tells go up, and the record stays, goes back to LISTEN
(a new incarnation with a new log) or is deleted, giving back its buffers.
A log that ends is kept in `finished`. -/
def apply (s : Host) (now : Nat) (h : Handle) (r : Record) (st : Tcb.Step) : Host :=
  match st.fate with
  | .stays t =>
    let out := Tcb.output s.cfg.conn now t
    let s' := setSlot s h { r with tcb := out.tcb }
    { s' with down := s'.down ++ requestsOf t st.segs ++ requestsOf out.tcb out.segs,
              up := s'.up ++ st.tells.map (tellEvent h t) }
  | .toListen t =>
    let back := Tcb.fresh s.cfg.conn .listen true t.local' t.remote 0 t.bufRecv t.bufSend []
    let s' := setSlot s h { r with tcb := back }
    { s' with down := s'.down ++ requestsOf t st.segs, up := s'.up ++ st.tells.map (tellEvent h t),
              finished := s'.finished ++ [t.log] }
  | .gone t why =>
    let s' := dropSlot s h
    { s' with down := s'.down ++ requestsOf t st.segs,
              up := s'.up ++ st.tells.map (tellEvent h t) ++
                (goneReports t why).map (fun x => tellEvent h t (.report x)) ++
                [.Closed h t.bufRecv t.bufSend],
              finished := s'.finished ++ [t.log ++ goneEntries now t why] }

/-! ## From IP -/

/-- A record past LISTEN of the pair (§3.3.1). -/
def connOf (s : Host) (l r : Socket) : Option (Handle × Record) :=
  s.slots.find? fun p => p.2.tcb.phase != .listen && sockEq p.2.tcb.local' l && sockEq p.2.tcb.remote r

/-- A record in LISTEN that awaits the pair (§3.9.1.1). -/
def listenerOf (s : Host) (l r : Socket) : Option (Handle × Record) :=
  s.slots.find? fun p => p.2.tcb.phase == .listen &&
    match p.2.awaits with
    | some e => takes e l r
    | none => false

/-- What IP passed up beside a segment for the pair: the local address it
was addressed to; no IP options reach TCP here. -/
def recvMore (l : Socket) : RecvMore := { localAddress := addrNat l.address, ipOptions := [] }

/-- A segment whose octets decode, arriving for the pair `l`, `r` (§3.10.7). -/
def segment (s : Host) (now : Nat) (d : Datagram) (l r : Socket) (seg : Segment) : Host :=
  let e := dgArrival d seg
  let bytes := dgBytes d
  match connOf s l r with
  | some (h, rc) => apply s now h rc (Tcb.arrive s.cfg.conn now rc.tcb e bytes (recvMore l))
  | none =>
    match listenerOf s l r with
    | some (h, rc) =>
      -- LISTEN (§3.10.7.2, `ListenOk`): the segment and the decision on it
      -- go in the record's log.
      let t := rc.tcb
      let taken (act : RxAction) : Tcb :=
        t.note (.received (Tcb.rxOf now t e bytes act) (recvMore l))
      if discardsSyn e || seg.header.flags.rst then setSlot s h { rc with tcb := taken .dropSilent }
      else if seg.header.flags.ack then
        let rs := Tcb.resetFor seg.header.dstPort seg.header.srcPort seg
        let t' := (taken .replyRst).note (Tcb.sentEntry s.cfg.conn now t l.address r.address rs)
        { setSlot s h { rc with tcb := t' } with
          down := s.down ++ [sendOf l.address r.address rs t.diffserv (some t.ttl)] }
      else if seg.header.flags.syn then
        let rc' : Record := { rc with tcb := taken .process }
        apply s now h rc' (Tcb.Step.keep (Tcb.listenSyn s.cfg.conn now rc'.tcb l r seg))
      else setSlot s h { rc with tcb := taken .dropSilent }
    | none =>
      -- CLOSED (§3.10.7.1, `ClosedOk`).
      let replyTo (rs : Segment) : IpRequest :=
        sendOf l.address r.address rs s.cfg.conn.diffserv (some s.cfg.conn.ttl)
      if discardsSyn e || seg.header.flags.rst then s
      else { s with down := s.down ++ [replyTo (Tcb.resetFor seg.header.dstPort seg.header.srcPort seg)] }

/-- What IP hands TCP. A TCP segment is decoded strictly (`rfc/tcp`'s
`decode`, over the pseudo-header of its addresses, MUST-3); octets that do
not decode are dropped (MUST-7 allows "discard or reset" for an illegal
option length). -/
def fromIp (s : Host) (now : Nat) : IpUp → Host
  | .Upward (.Transport p d) =>
    if p.val != 6 then s
    else
      let src := dgSource d
      let dst := dgDestination d
      match decode (network src dst) (dgBytes d) with
      | .error _ => s
      | .ok seg =>
        segment s now d { address := dst, port := u16 seg.header.dstPort.toNat }
          { address := src, port := u16 seg.header.srcPort.toNat } seg
  | _ => s

/-! ## From the application -/

/-- The local address of an active OPEN: the one it names, else the one IP
selects (MUST-44). -/
def localOf (s : Host) (e : Endpoint) (r : Socket) : Address :=
  match e.address with
  | some a => a
  | none => s.cfg.source r.address

/-- The log an active OPEN starts: the call, and IP's choice of local
address when it named none (MUST-44). -/
def openLog (now : Nat) (e : Endpoint) (la : Address) : Log :=
  [.user now (.openActive (e.address.map addrNat) e.remote_broadcast none)] ++
    (match e.address with
     | some _ => []
     | none => [.sourceSelected now (addrNat la)])

def opening (s : Host) (now : Nat) : Opening → Host
  | .Open e recv send =>
    match e.remote with
    | none => { s with up := s.up ++ [.Refused recv send] }
    | some r =>
      -- MUST-46: an OPEN for a broadcast or multicast remote is refused.
      if e.remote_broadcast || (addrGroup r.address) then { s with up := s.up ++ [.Refused recv send] }
      else
        let l : Socket := { address := localOf s e r, port := e.port }
        if (connOf s l r).isSome then { s with up := s.up ++ [.Refused recv send] }
        else
          let h := usize s.next
          let t := Tcb.fresh s.cfg.conn .synSent false l r (Tcb.isn s.cfg.conn now l r) recv send
            (openLog now e l.address)
          let rc : Record := ⟨t, none⟩
          let s' := { s with slots := s.slots ++ [(h, rc)], next := s.next + 1, up := s.up ++ [.Named h] }
          apply s' now h rc (Tcb.Step.keep t)
  | .Listen e recv send =>
    let h := usize s.next
    let l : Socket := { address := (e.address.getD (v4 0 0 0 0)), port := e.port }
    let r : Socket := (e.remote.getD { address := v4 0 0 0 0, port := u16 0 })
    let t := Tcb.fresh s.cfg.conn .listen true l r 0 recv send [.user now (.openPassive (e.address.map addrNat))]
    { s with slots := s.slots ++ [(h, ⟨t, some e⟩)], next := s.next + 1, up := s.up ++ [.Named h] }

def statusOf (t : Tcb) : Status :=
  { state := t.phase.state, receive_window := u64 t.rcvWnd, send_window := u64 t.sndWnd,
    unacknowledged := u64 t.flight, ready := u64 t.rcvBuf.length, urgent := u64 0,
    diffserv := u8 t.diffserv, timeout_at := (Tcb.wake t).map u64 }

def command (s : Host) (now : Nat) : Command → Host
  | .Stream h c =>
    match find s h with
    | none => { s with up := s.up ++ [.Stream h (.Refused .ConnectionDoesNotExist)] }
    | some rc =>
      let st := match c with
        | .Send n p => Tcb.send now n.val p.urgent p.push rc.tcb
        | .Receive n => Tcb.receive now n.val rc.tcb
        | .Close => Tcb.close now rc.tcb
        | .Abort => Tcb.abort s.cfg.conn now rc.tcb
      apply s now h rc st
  | .Status h =>
    match find s h with
    | none => { s with up := s.up ++ [.Stream h (.Refused .ConnectionDoesNotExist)] }
    | some rc => { s with up := s.up ++ [.Status h (statusOf rc.tcb)] }
  | .Set h ch =>
    match find s h with
    | none => { s with up := s.up ++ [.Stream h (.Refused .ConnectionDoesNotExist)] }
    | some rc =>
      -- MUST-48 and MUST-49: the settings go in the log as the calls.
      let t := match ch.diffserv with
        | some d => Tcb.setDiffserv now (show Aeneas.Std.U8 from d).val rc.tcb
        | none => rc.tcb
      let t := match ch.ttl with
        | some v => Tcb.setTtl now v.val t
        | none => t
      setSlot s h { rc with tcb := t }

def fromApp (s : Host) (now : Nat) : FromApp → Host
  | .opening o => opening s now o
  | .command c => command s now c

/-! ## In place (the many-streams interface's `InPlace`) -/

/-- The octets ready to read on a slot (`InPlace::readable`). -/
def readable (s : Host) (h : Handle) : Octets :=
  match find s h with
  | some rc => rc.tcb.rcvBuf
  | none => []

/-- The room to write on a slot (`InPlace::room`). -/
def room (s : Host) (h : Handle) : Nat :=
  match find s h with
  | some rc => rc.tcb.room
  | none => 0

/-- The application writes octets in place on a slot
(`InPlace::writable_front_mut`), as many as there is room for. -/
def write (s : Host) (h : Handle) (bs : Octets) : Host :=
  match find s h with
  | some rc =>
    let t := rc.tcb
    setSlot s h { rc with tcb := { t with written := t.written ++ bs.take t.room } }
  | none => s

/-! ## Timers -/

/-- The earliest deadline of any record. -/
def wake (s : Host) : Option Nat :=
  s.slots.foldl (fun acc p => match acc, Tcb.wake p.2.tcb with
    | some a, some b => some (min a b)
    | some a, none => some a
    | none, b => b) none

/-- Run the timers due at `now` on every record (§3.10.8); negative advice
goes to IP at R1 (§3.8.3 (b)). -/
def tick (s : Host) (now : Nat) : Host :=
  s.slots.foldl (fun acc p =>
    match find acc p.1 with
    | none => acc
    | some rc =>
      let (st, advise) := Tcb.tick acc.cfg.conn now rc.tcb
      let acc := if advise then
        { acc with down := acc.down ++
          [.Query (.Advise false rc.tcb.local'.address rc.tcb.remote.address (u8 rc.tcb.diffserv))] }
        else acc
      apply acc now p.1 rc st) s

end Host

end TcpModel
