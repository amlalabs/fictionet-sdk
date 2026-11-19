import SshEndAdapter
import SshEndRelease
import HttpPhysical

/-! # The closed SSH control run

One finite loss-free schedule at time zero, on the HTTP/1 control's hosts,
addresses, links and routed medium, with the server listening on port 22.
Every TCP host step is checked by the TCP spec (`TcpCalled`) as it is taken,
and every call on the server's SSH engine is a call of the control engine
`ctl` (`EngineCall`): each step passes the test of its rule's premises
(`check_sound`), the identification reader is computed (`identifyC_eq`),
and each payload the packet reader gives is checked against the octets the
agent wrote (`read_payload`).

The agent is an SSH client written out by hand: it writes its
identification line and its packets, framed and, after its NEWKEYS,
encrypted and MACed as the protocol's sender rules require
(`Satisfiable.encode`, `Ssh.SendDirectionOk`), and reads what the server
writes. -/

namespace EndToEnd.SecureShell.Control
open Http.Transport TcpSpec Composition
open Http (Side TcpCall TcpCalled addr addrBytes delivery incoming hasRoom default_choice LocalTcp)
open SshSpec.Interface SshSpec.Satisfiable
open SshSpec (Message Notice TransportOutput)
open Ssh (nm identLine encodeMsg epochAt serviceUserauth)

noncomputable section

abbrev Octets := List UInt8

/-! ## Port 22 -/

def binding (side : Side) (clientPort : UInt16) : Binding :=
  match side with
  | .agent => ⟨some (.v4 (addr side)), clientPort, some ⟨.v4 (addr .server), 22⟩⟩
  | .server => ⟨some (.v4 (addr side)), 22, some ⟨.v4 (addr .agent), clientPort⟩⟩

def openAt (side : Side) (id : Nat) (port : UInt16) (h : Host) :=
  h.open id (binding side port) (side == .agent) settings
    (Http.openIss (iss side) h (binding side port)) {}

theorem open_step (side : Side) (id : Nat) (port : UInt16) (h : Host) :
    HostStep (iss side) h (openAt side id port h) :=
  .open _ _ _ _ _ _ _ valid_settings (by intro _ impossible; cases impossible)
    (Http.openIss_fresh _ _ _ _) (fun _ => Http.openIss_cycle _ _ _)

/-! ## The trace -/

def mark (c : Call) : Event := ⟨0, c⟩

def tcpView (ep : Side) : Call → Option TcpCall
  | .tcp side c => if side = ep then some c else none
  | _ => none

theorem path_snoc {R : S → E → S → Prop} (run : Path R s es m) (step : R m e t) :
    Path R s (es ++ [e]) t := by
  induction run with
  | nil => exact .cons step .nil
  | cons x _ ih => exact .cons x (ih step)

def Administrative : Call → Prop
  | .tcp ep (.step s t) => LocalTcp (iss ep) s t
  | _ => True

private theorem admin_snoc {h : List Event} {c : Call} (old : ∀ e ∈ h, Administrative e.call)
    (ok : Administrative c) : ∀ e ∈ h ++ [mark c], Administrative e.call := by
  intro e mem
  rcases List.mem_append.mp mem with left | right
  · exact old e left
  · obtain rfl := List.mem_singleton.mp right
    exact ok

/-- What one server socket has read and written, kept by the run: every
octet read from the stream, where the packets start, how many payloads the
reader has given, the transport outputs drained, the writer's octets and
how many of them the stream has taken. -/
structure Io where
  received : Octets := []
  start : Option Nat := none
  read : Nat := 0
  outs : List TransportOutput := []
  written : Octets := []
  sent : Nat := 0

/-- What the agent has written and read on one connection: its payloads,
its octets and the octets it read. -/
structure Agent where
  payloads : List Octets := []
  wrote : Octets := []
  got : Octets := []

structure Trace where
  calls : List Event
  hosts : Side → Host
  apps : Nat → SshSpec.State
  io : Nat → Io
  agent : Nat → Agent
  ident : Nat
  persisted : List Entry
  admin : ∀ e ∈ calls, Administrative e.call
  valid : ∀ side, Path (TcpCalled (iss side)) (host side) (project calls (tcpView side)) (hosts side)
  engines : ∀ id, Path (EngineCall ctl) (ctl.start config) (project calls (sshObs id))
    (config, apps id)

def empty : Trace :=
  ⟨[], host, fun _ => SshSpec.initial config, fun _ => {}, fun _ => {}, 1, [], by simp, fun _ => .nil,
    fun _ => .nil⟩

def Trace.tcp (w : Trace) (ep : Side) (call : TcpCall) (t : Host)
    (legal : TcpCalled (iss ep) (w.hosts ep) call t)
    (localStep : Administrative (.tcp ep call) := by trivial) : Trace :=
  { w with
    calls := w.calls ++ [mark (.tcp ep call)]
    hosts := fun side => if side = ep then t else w.hosts side
    admin := admin_snoc w.admin localStep
    valid := by
      intro side
      by_cases eq : side = ep
      · subst side
        simpa [project, mark, tcpView] using path_snoc (w.valid ep) legal
      · simpa [project, mark, tcpView, eq, Ne.symm eq] using w.valid side
    engines := fun id => by simpa [project, mark, sshObs] using w.engines id }

def Trace.note (w : Trace) (c : Call) (other : ∀ ep, tcpView ep c = none)
    (apps : ∀ id, sshObs id c = none) (localStep : Administrative c := by trivial) : Trace :=
  { w with
    calls := w.calls ++ [mark c]
    admin := admin_snoc w.admin localStep
    valid := fun ep => by simpa [project, mark, other] using w.valid ep
    engines := fun id => by simpa [project, mark, apps] using w.engines id }

/-- One call on the server's SSH engine for a connection, as a call of
`ctl`. -/
def Trace.app (w : Trace) (id : Nat) (c : SshCall) (t : SshSpec.State)
    (legal : EngineCall ctl (config, w.apps id) c (config, t)) : Trace :=
  { w with
    calls := w.calls ++ [mark (.ssh id c)]
    apps := fun n => if n = id then t else w.apps n
    persisted := w.persisted ++ capture (mark (.ssh id c))
    admin := admin_snoc w.admin trivial
    valid := fun side => by simpa [project, mark, tcpView] using w.valid side
    engines := by
      intro n
      by_cases eq : n = id
      · subst n
        simpa [project, mark, sshObs] using path_snoc (w.engines id) legal
      · simpa [project, mark, sshObs, eq, Ne.symm eq] using w.engines n }

abbrev Program := StateT Trace Option

/-! ## The lower layers, as in the HTTP/1 control -/

def atHost (ep : Side) (id : Nat) (port : UInt16) : Program Unit :=
  modify fun w =>
    let h := w.hosts ep
    let t := openAt ep id port h
    w.tcp ep (.step h t) t ⟨rfl, rfl, open_step ep id port h⟩
      (.inl ⟨id,binding ep port,ep == .agent,settings,_,{},rfl,open_step ep id port h⟩)

def command (ep : Side) (id : Nat) (op : UserOp) : Program Unit := do
  let w ← get
  let h := w.hosts ep
  if ready : h.connections.all (fun c => !c.engine.tcb.batchPending) = true then
    let admin (op : UserOp) (user : TcpSpec.commandEvent op.event = true)
        (localOnly : ∀ span urgent, op.event ≠ TcpSpec.Event.write span urgent) :=
      let next := h.command id op.event (Http.commandIss (iss ep) h id) {}
      w.tcp ep (.step h next) next ⟨rfl, rfl, command_step ep h id op ready⟩
        (.inr (.inl ⟨id,op.event,_,{},user,localOnly,rfl,command_step ep h id op ready⟩))
    match op with
    | .write span => set (w.tcp ep (.write id span {}) _ ⟨rfl, command_step ep h id (.write span) ready⟩)
    | .dispatch n => set (admin (.dispatch n) rfl (by simp [UserOp.event]))
    | .deliver => set (admin .deliver rfl (by simp [UserOp.event]))
    | .close => set (admin .close rfl (by simp [UserOp.event]))
  else failure

def pull (ep : Side) : Program (Option (Nat × Effect)) := do
  let w ← get
  let h := w.hosts ep
  set (w.tcp ep (.read (Http.nextUser h).1) (Http.nextUser h).2 rfl)
  return (Http.nextUser h).1

def readData (ep : Side) (id : Nat) : Nat → Program ByteStream.Service.Range
  | 0 => failure
  | fuel + 1 => do
    let some (n, effect) ← pull ep | failure
    match effect with
    | .data r => if n = id then return r else failure
    | .endOfStream | .closed => if n ≠ id then readData ep id fuel else failure
    | .established | .ok => readData ep id fuel
    | _ => failure

def nextSend (ep : Side) : Nat → Program TcpSpec.IpOutput
  | 0 => failure
  | n+1 => do
    let w ← get
    let h := w.hosts ep
    let some o := (Http.nextIp h).1 | failure
    set (w.tcp ep (.transmit (Http.nextIp h).1) (Http.nextIp h).2 rfl)
    match o with
    | .send _ => return o
    | .pathAck _ _ | .discoverPath _ => nextSend ep n
    | .negativeAdvice _ => failure

def note (c : Call) (other : ∀ ep, tcpView ep c = none := by intro _; rfl)
    (apps : ∀ id, sshObs id c = none := by intro _; rfl)
    (localStep : Administrative c := by trivial) : Program Unit :=
  modify fun w => w.note c other apps localStep

def setupLink (ep : Side) : Program Unit := do
  for o in (linkStart ep).out do
    note (.link ep .drain (some o))
  note (.link ep .drain none)
  note (.link ep (.arp (arp ep)) none)

def fresh (frames : List Octets) : Program Unit := do
  note (.ingress frames)
  modify fun w => { w with persisted := w.persisted ++ frames.map (.attempt 0) }

def taken (w : Trace) : Nat :=
  (project w.calls fun | .network ⟨.step _ _ bs, _⟩ => some bs.length | _ => none).sum

/-- The next IPv4 identification for a data segment. -/
def nextIdent : Program Nat := do
  let w ← get
  set { w with ident := w.ident + 1 }
  return w.ident

def cross (ep : Side) (ident : Nat) : Program SentFrame := do
  let out ← nextSend ep 8
  let some f := frameFor ep ident (taken (← get)) out | failure
  let req := request ep (IpSpec.payload4 f.packet)
  let frame : IpSpec.Frame := ⟨addrBytes (peer ep), f.packet⟩
  note (.ip ep (.send req) [] [frame])
  let p := linkPacket ep frame.bytes
  note (.link ep (.send4 p) none)
  note (.link ep .drain (some (.ipv4 (mac (peer ep)) p)))
  if ep = .agent then fresh [f.frame]
  let port := if ep = .agent then 0 else 1
  note (.network ⟨.step 0 port [f.packet], .stepped ⟨true, [], [], some 0⟩⟩)
  note (.network ⟨.next (1-port), .pulled (some ⟨port, f.ordinal, f.packet⟩)⟩)
  let dst := peer ep
  note (.receiveFrame dst f.frame)
  let d := delivery dst f.packet
  note (.ip dst (.packet4 f.packet .unicast) [.deliver d] [])
  let i := incoming d f.segment
  let w ← get
  let rx := w.hosts dst
  set (w.tcp dst (.receive i {}) (rx.receive i (Http.receiveIss (iss dst) rx i) {}) ⟨default_choice rx,rfl⟩)
  note (.ip dst (.releaseDelivery d) [] [])
  return f

def connect (id : Nat) (port : UInt16) : Program Unit := do
  atHost .server id port
  atHost .agent id port
  let syn ← cross .agent (← nextIdent)
  let synAck ← cross .server (← nextIdent)
  let ack ← cross .agent (← nextIdent)
  guard (syn.segment.header.flags.syn && !syn.segment.header.flags.ack &&
    synAck.segment.header.flags.syn && synAck.segment.header.flags.ack &&
    !ack.segment.header.flags.syn && ack.segment.header.flags.ack)
  let w ← get
  guard ([Side.agent,.server].all fun ep =>
    (w.hosts ep).connections.any fun c => c.name == id && c.engine.tcb.state == .established)

def streamCfg : ByteStream.Service.Config := ⟨⟨1,2048,2048,2048⟩,⟨1,2048,2048,2048⟩⟩

def transfer (ep : Side) (id : Nat) (r : ByteStream.Service.Range) :
    Program (SentFrame × ByteStream.Service.Range) := do
  let bs := r.bytes
  command ep id (.write r)
  command ep id (.dispatch bs.length)
  let f ← cross ep (← nextIdent)
  guard (f.segment.data == bs)
  let dst := peer ep
  let w ← get
  let some conn := (w.hosts dst).connections.find? (fun c => c.name == id) | failure
  guard (hasRoom streamCfg {} && bs.length ≤ streamCfg.recv.segment &&
    bs.length ≤ streamCfg.recv.backing && bs.length ≤ conn.engine.tcb.deliveryLimit.toNat &&
    bs.length = conn.engine.tcb.ready.length)
  command dst id .deliver
  let read ← readData dst id 32
  guard (read.bytes == f.segment.data)
  return (f, read)

def streamPair (ep : Side) (id : Nat) (r : ByteStream.Service.Range)
    (sending : Bool) : Program ByteStream.Service.Range := do
  let offer : ByteStream.Service.Input := if sending then .submit (.write r) else .receive (.data r)
  let (admission, held) := ByteStream.Service.call streamCfg {} offer
  let drain : ByteStream.Service.Input := if sending then .transmit else .pull
  let (out, after) := ByteStream.Service.call streamCfg held drain
  guard (after == {} && admission == (if sending then .submitted true else .received true))
  note (.stream ep id offer admission)
  note (.stream ep id drain out)
  match out with
  | .wire (some (.data got)) | .event (some (.data got)) => return got
  | _ => failure

def drainAcks (ep : Side) : Nat → Program Unit
  | 0 => failure
  | n+1 => do
    let w ← get
    if (w.hosts ep).queuedIp.any (fun | .send _ => true | _ => false) then
      let f ← cross ep 0
      guard (f.segment.data.isEmpty && f.segment.header.flags.ack &&
        !f.segment.header.flags.syn && !f.segment.header.flags.rst && !f.segment.header.flags.fin)
      drainAcks ep n
    else pure ()

/-- Octets written into one socket cross the stream, TCP, IPv4, the link and
the medium, and come out of the peer's stream as one owned range. -/
def pass (ep : Side) (id : Nat) (bytes : Octets) : Program Octets := do
  let fromWriter ← streamPair ep id ⟨bytes,bytes.length⟩ true
  let (_, read) ← transfer ep id fromWriter
  let toReader ← streamPair (peer ep) id read false
  drainAcks (peer ep) 6
  return toReader.bytes

def finishWrite (ep : Side) (id : Nat) : Program Unit := do
  let (ack, sealed) := ByteStream.Service.call streamCfg {} (.submit .finishWrite)
  let (out, _) := ByteStream.Service.call streamCfg sealed .transmit
  guard (ack == .submitted true && out == .wire (some .finishWrite))
  note (.stream ep id (.submit .finishWrite) ack)
  note (.stream ep id .transmit out)
  command ep id .close

/-! ## The agent's key exchange -/

/-- RFC 4253 §8: the agent's secret exponent x, 1 < x < q, and its
e = g^x mod p in diffie-hellman-group14-sha1. -/
def clientSecret : Nat := 2
def clientE : Int := ((Ssh.group14.g ^ clientSecret % Ssh.group14.p : Nat) : Int)

/-- The server's first KEXINIT: its offer with the cookie of its first
draw. -/
def serverOffer : Ssh.KexInit := SshSpec.freshOffer config (SshSpec.initial config)

/-- The server's public host key, f, and K = f^x mod p as the agent
computes them from the KEXDH_REPLY it reads (RFC 4253 §8, step 3). -/
def hostKey : Octets := rsaHostKey
def serverF : Int := 4
def sharedSecret : Int := Ssh.ClientSharedSecret Ssh.group14 clientSecret serverF

/-- RFC 4253 §8: H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K). -/
def exchangeH : Octets :=
  Ssh.exchangeHash Session.prims.sha1 Runs.clientIdent config.identification
    (encodeMsg (.kexinit Runs.clientKex)) (encodeMsg (.kexinit serverOffer)) hostKey clientE serverF
    sharedSecret

/-- The key exchange's output: the negotiated algorithms, K and H, from
which both directions' keys derive (RFC 4253 §7.2). -/
def kexOutput : Ssh.KexOutput := ⟨Session.negotiated, sharedSecret, exchangeH⟩

/-! ## The server's SSH engine -/

def setIo (id : Nat) (f : Io → Io) : Program Unit :=
  modify fun w => { w with io := fun n => if n = id then f (w.io n) else w.io n }

def setAgent (id : Nat) (f : Agent → Agent) : Program Unit :=
  modify fun w => { w with agent := fun n => if n = id then f (w.agent n) else w.agent n }

/-- One engine input, which must pass the test of its rule's premises. -/
def step (id : Nat) (input : SshSpec.Input) : Program SshSpec.Observation := do
  let w ← get
  let s := w.apps id
  if ok : check s input = true then
    set (w.app id (.step input (some (SshSpec.observe s input))) (canon config s input) (ctl_checked ok))
    return SshSpec.observe s input
  else failure

/-- RFC 4253 §4.2: read the client's identification line from the octets
read so far, and step the input it gives. -/
def identify (id : Nat) : Program Unit := do
  let w ← get
  let io := w.io id
  match identifyC io.received with
  | some (input, rest) =>
    set (w.app id (.identify io.received (identifyC io.received)) (w.apps id)
      ⟨identifyC_eq io.received, rfl⟩)
    setIo id fun io => { io with start := some (io.received.length - rest.length) }
    let _ ← step id input
  | none => failure

/-- RFC 4253 §6-6.4, §7.3, §11: read the next payload with the server's
receive materials, deliver it, and step the input it becomes. -/
def take (id : Nat) : Program SshSpec.Input := do
  let w ← get
  let io := w.io id
  let s := w.apps id
  let mats := s.receiveMaterial.toList
  let K := if mats.isEmpty then [] else [kexOutput]
  let some k := io.start | failure
  let wire := io.received.drop k
  let pays := (w.agent id).payloads
  if ok : readOk mats K pays wire = true then
    match found : pays[io.read]? with
    | some p =>
      set (w.app id (.payload mats [] wire io.read p) s ⟨read_payload ok found, rfl⟩)
      setIo id fun io => { io with read := io.read + 1 }
      let w ← get
      let input := deliverOf (w.apps id) p
      set (w.app id (.deliver p input) (w.apps id) ⟨rfl, rfl⟩)
      let _ ← step id input
      return input
    | none => failure
  else failure

/-- Drain every transport output. -/
def drainOut (id : Nat) : Nat → Program Unit
  | 0 => failure
  | n + 1 => do
    match ((← get).apps id).output with
    | [] => pure ()
    | out :: _ =>
      let _ ← step id .drainTransport
      setIo id fun io => { io with outs := io.outs ++ [out] }
      drainOut id n

/-- The writer's octets for every output drained so far; returns the new
octets. -/
def write (id : Nat) : Program Octets := do
  let w ← get
  let io := w.io id
  let bytes := writeOuts io.outs
  guard (io.written.isPrefixOf bytes)
  set (w.app id (.write io.outs bytes) (w.apps id) ⟨rfl, rfl⟩)
  setIo id fun io => { io with written := bytes }
  return bytes.drop io.written.length

/-- Send one queued message: the flush, its drain, the writer, and the
report of its octets (RFC 4253 §6.4, §9). -/
def flush (id : Nat) (input : SshSpec.Input) : Program Unit := do
  let _ ← step id input
  let some epoch := ((← get).apps id).unaccounted | failure
  drainOut id 4
  let octets ← write id
  let _ ← step id (.transmitted epoch octets.length)

/-- Everything written and not yet sent crosses to the agent. -/
def send (id : Nat) : Program Unit := do
  let io := (← get).io id
  let fresh := io.written.drop io.sent
  guard (!fresh.isEmpty)
  let got ← pass .server id fresh
  setIo id fun io => { io with sent := io.written.length }
  setAgent id fun a => { a with got := a.got ++ got }

/-- The server application takes every notice. -/
def notices (id : Nat) : Nat → Program (List Notice)
  | 0 => failure
  | n + 1 => do
    match ((← get).apps id).notices with
    | [] => return []
    | x :: _ =>
      let _ ← step id .drainNotice
      let rest ← notices id n
      return x :: rest

/-! ## The agent -/

/-- The agent's octets for its payloads so far: its identification line,
then its packets, in the clear before its NEWKEYS and under the keys of the
exchange after it. -/
def agentWire (pays : List Octets) : Octets :=
  identLine Runs.clientIdent ++ encode (epochAt toyPrims .c2s [kexOutput]) pays

/-- The agent writes its next payloads; the server's socket reads them. -/
def client (id : Nat) (pays : List Octets) : Program Unit := do
  let a := (← get).agent id
  let all := a.payloads ++ pays
  let wire := agentWire all
  guard (a.wrote.isPrefixOf wire)
  let got ← pass .agent id (wire.drop a.wrote.length)
  setAgent id fun a => { a with payloads := all, wrote := wire }
  setIo id fun io => { io with received := io.received ++ got }

/-! ## The exchanges -/

def hello : Octets := nm "hello"
def answer : Octets := nm "hi"

/-- RFC 4254 §5.2, RFC 4251 §5: a CHANNEL_DATA payload whose data string
says it holds 100 octets and holds 2. It does not decode. -/
def malformed : Octets := [94, 0, 0, 0, 0, 0, 0, 0, 100, 104, 105]

def openSession : Message := .channelOpen 7 65536 32768 .session

/-- RFC 4253 §4.2, §7, §8, §7.3: identification, both KEXINITs, the
Diffie-Hellman exchange and both NEWKEYS. -/
def keyExchange (id : Nat) (port : UInt16) : Program Unit := do
  connect id port
  let _ ← step id .identify
  drainOut id 2
  let _ ← write id
  let _ ← step id .rekey
  flush id .flushTransport
  send id
  client id [encodeMsg (.kexinit Runs.clientKex), encodeMsg (.kexdhInit clientE)]
  identify id
  let _ ← take id
  let _ ← take id
  flush id .flushTransport
  flush id .flushTransport
  send id
  client id [encodeMsg .newkeys]
  let _ ← take id

/-- RFC 4253 §10, RFC 4252 §5, §8, RFC 4254 §5.1, §5.2, §6.5: the user
authentication service, a password login, a session channel with a shell,
and data both ways. -/
def session (id : Nat) : Program (List Notice) := do
  client id [encodeMsg (.serviceRequest serviceUserauth)]
  let _ ← take id
  let _ ← step id .process
  flush id .flushService
  send id
  client id [encodeMsg Session.login]
  let _ ← take id
  let _ ← step id .process
  flush id .flushService
  send id
  let n1 ← notices id 8
  client id [encodeMsg openSession]
  let _ ← take id
  let _ ← step id .process
  let n2 ← notices id 8
  let _ ← step id (.answerOpen 0 true 1)
  flush id .flushService
  send id
  let n3 ← notices id 8
  client id [encodeMsg (.channelRequest 0 true .shell)]
  let _ ← take id
  let _ ← step id .process
  let n4 ← notices id 8
  let _ ← step id (.answerRequest 0 true)
  flush id .flushService
  send id
  let n5 ← notices id 8
  client id [encodeMsg (.channelData 0 hello)]
  let _ ← take id
  let _ ← step id .process
  let _ ← step id (.read 0 hello.length)
  let n6 ← notices id 8
  let _ ← step id (.sendData 0 none answer)
  flush id .flushService
  send id
  return n1 ++ n2 ++ n3 ++ n4 ++ n5 ++ n6

/-- RFC 4253 §11.1: the malformed payload is a protocol error. The server
sends DISCONNECT with PROTOCOL_ERROR, closes the transport and finishes its
write side; the agent reads the DISCONNECT and the FIN. -/
def reject (id : Nat) : Program (SshSpec.Input × List Notice) := do
  client id [malformed]
  let input ← take id
  drainOut id 3
  let _ ← write id
  send id
  let n ← notices id 8
  finishWrite .server id
  let fin ← cross .server (← nextIdent)
  guard fin.segment.header.flags.fin
  drainAcks .agent 6
  return (input, n)

structure Outcome where
  served : List Notice
  rejected : SshSpec.Input × List Notice

def exercise : Program Outcome := do
  setupLink .agent
  setupLink .server
  keyExchange 0 50000
  let served ← session 0
  let rejected ← reject 0
  keyExchange 1 50001
  fresh [[]]
  return ⟨served, rejected⟩

def expectedRun := exercise.run empty

end

end EndToEnd.SecureShell.Control
