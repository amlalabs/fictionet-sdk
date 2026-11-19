import HttpWiring
import HttpPhysical
import HttpProtocol

namespace EndToEnd.Http.Control
open Transport TcpSpec Composition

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

private theorem admin_snoc {h : List Event} {c : Call} (old : ∀ e ∈ h, Administrative e.call) (ok : Administrative c) :
    ∀ e ∈ h ++ [mark c], Administrative e.call := by
  intro e mem
  rcases List.mem_append.mp mem with left | right
  · exact old e left
  · obtain rfl := List.mem_singleton.mp right
    exact ok

structure Trace where
  calls : List Event
  hosts : Side → Host
  persisted : List Entry
  admin : ∀ e ∈ calls, Administrative e.call
  valid : ∀ side, Path (TcpCalled (iss side)) (host side) (project calls (tcpView side)) (hosts side)

def empty : Trace := ⟨[], host, [], by simp, fun _ => .nil⟩

def Trace.tcp (w : Trace) (ep : Side) (call : TcpCall) (t : Host)
    (legal : TcpCalled (iss ep) (w.hosts ep) call t)
    (localStep : Administrative (.tcp ep call) := by trivial) : Trace where
  calls := w.calls ++ [mark (.tcp ep call)]
  hosts := fun side => if side = ep then t else w.hosts side
  persisted := w.persisted
  admin := admin_snoc w.admin localStep
  valid := by
    intro side
    by_cases eq : side = ep
    · subst side
      simpa [project, mark, tcpView] using path_snoc (w.valid ep) legal
    · simpa [project, mark, tcpView, eq, Ne.symm eq] using w.valid side

def Trace.note (w : Trace) (c : Call) (other : ∀ ep, tcpView ep c = none)
    (localStep : Administrative c := by trivial) : Trace :=
  { w with
    calls := w.calls ++ [mark c]
    admin := admin_snoc w.admin localStep
    valid := fun ep => by
      simpa [project, mark, other] using w.valid ep }

abbrev Program := StateT Trace Option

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

/-- Drain housekeeping until this socket's next data indication, the owned
range TCP delivered. A different data indication or an empty FIFO makes the
schedule fail. -/
def readData (ep : Side) (id : Nat) : Nat → Program HttpSpec.ByteStream.Range
  | 0 => failure
  | fuel + 1 => do
    let some (n, effect) ← pull ep | failure
    match effect with
    | .data r => if n = id then return r else failure
    | .endOfStream | .closed => if n ≠ id then readData ep id fuel else failure
    | .established | .ok => readData ep id fuel
    | _ => failure

/-- Discovery requests and ACK advice carry no wire segment. Poll them in FIFO
order, recording their real results. The control uses the fixed MTU profile. -/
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

/-- Record the startup FIFO in order. The endpoint path replays all these
observations and subsequent sends through the same link machine. -/
def setupLink (ep : Side) : Program Unit := do
  for o in (linkStart ep).out do
    modify fun w => w.note (.link ep .drain (some o)) (fun _ => rfl)
  modify fun w => (w.note (.link ep .drain none) (fun _ => rfl)).note
    (.link ep (.arp (arp ep)) none) (fun _ => rfl)

def fresh (w : Trace) (frames : List Bytes) : Trace :=
  { (w.note (.ingress frames) (fun _ => rfl)) with
    persisted := w.persisted ++ frames.map (.attempt 0) }

/-- The packets the medium has taken so far. Every step in this control is
admitted whole, so the next packet's occurrence number is this count. -/
def taken (w : Trace) : Nat :=
  (project w.calls fun | .network ⟨.step _ _ bs, _⟩ => some bs.length | _ => none).sum

def cross (ep : Side) (ident : Nat) : Program SentFrame := do
  let out ← nextSend ep 8
  let some f := frameFor ep ident (taken (← get)) out | failure
  let req := request ep (IpSpec.payload4 f.packet)
  let frame : IpSpec.Frame := ⟨addrBytes (peer ep), f.packet⟩
  modify fun w => w.note (.ip ep (.send req) [] [frame]) (fun _ => rfl)
  let p := linkPacket ep frame.bytes
  modify fun w => (w.note (.link ep (.send4 p) none) (fun _ => rfl)).note
    (.link ep .drain (some (.ipv4 (mac (peer ep)) p))) (fun _ => rfl)
  let w ← get
  let w := if ep = .agent then fresh w [f.frame] else w
  let port := if ep = .agent then 0 else 1
  let w := w.note (.network ⟨.step 0 port [f.packet], .stepped ⟨true, [], [], some 0⟩⟩) (fun _ => rfl)
  let w := w.note (.network ⟨.next (1-port), .pulled (some ⟨port, f.ordinal, f.packet⟩)⟩) (fun _ => rfl)
  let dst := peer ep
  let w := w.note (.receiveFrame dst f.frame) (fun _ => rfl)
  let d := delivery dst f.packet
  let w := w.note (.ip dst (.packet4 f.packet .unicast) [.deliver d] []) (fun _ => rfl)
  let i := incoming d f.segment
  let rx := w.hosts dst
  set (w.tcp dst (.receive i {}) (rx.receive i (Http.receiveIss (iss dst) rx i) {}) ⟨default_choice rx,rfl⟩)
  modify fun w => w.note (.ip dst (.releaseDelivery d) [] []) (fun _ => rfl)
  return f

def connect (id : Nat) (port : UInt16) : Program Unit := do
  atHost .server id port
  atHost .agent id port
  let syn ← cross .agent 1
  let synAck ← cross .server 2
  let ack ← cross .agent 3
  guard (syn.segment.header.flags.syn && !syn.segment.header.flags.ack &&
    synAck.segment.header.flags.syn && synAck.segment.header.flags.ack &&
    !ack.segment.header.flags.syn && ack.segment.header.flags.ack)
  let w ← get
  guard ([Side.agent,.server].all fun ep =>
    (w.hosts ep).connections.any fun c => c.name == id && c.engine.tcb.state == .established)

def streamCfg : ByteStream.Service.Config := ⟨⟨1,128,128,128⟩,⟨1,128,128,128⟩⟩

/-- The writer's owned range crosses to TCP whole; the receiving TCP
delivers the segment's octets as one owned range, within its delivery
limit, without a read grant. -/
def transfer (ep : Side) (id ident : Nat) (r : HttpSpec.ByteStream.Range) :
    Program (SentFrame × HttpSpec.ByteStream.Range) := do
  let bs := r.bytes
  command ep id (.write r)
  command ep id (.dispatch bs.length)
  let f ← cross ep ident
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

def handshake : Bool := ((setupLink .agent *> setupLink .server *> connect 0 50000).run empty).isSome

set_option maxRecDepth 8192 in
theorem handshake_established : handshake = true := by decide +kernel

def streamPair (ep : Side) (id : Nat) (r : HttpSpec.ByteStream.Range)
    (sending : Bool) : Program HttpSpec.ByteStream.Range := do
  let offer : ByteStream.Service.Input := if sending then .submit (.write r) else .receive (.data r)
  let (admission, held) := ByteStream.Service.call streamCfg {} offer
  let drain : ByteStream.Service.Input := if sending then .transmit else .pull
  let (out, after) := ByteStream.Service.call streamCfg held drain
  guard (after == {} && admission == (if sending then .submitted true else .received true))
  modify fun w => (w.note (.stream ep id offer admission) (fun _ => rfl)).note
    (.stream ep id drain out) (fun _ => rfl)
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

structure Passage where
  flight : SentFrame
  delivered : Bytes

def pass (ep : Side) (id ident : Nat) (bytes : Bytes) : Program Passage := do
  let fromWriter ← streamPair ep id ⟨bytes,bytes.length⟩ true
  let (flight, read) ← transfer ep id ident fromWriter
  let toReader ← streamPair (peer ep) id read false
  drainAcks (peer ep) 6
  return ⟨flight,toReader.bytes⟩

structure ExchangeWire where
  request : Passage
  reply : Passage

def httpCalls (ep : Side) (id : Nat) (calls : List Protocol.Call) : Program Unit :=
  calls.forM fun (i,o) => modify fun w =>
    let next := w.note (.http ep id i o) (fun _ => rfl)
    match ep, i, o with
    | .server, .drainUser, .user (some (.requestHead n r)) =>
      { next with persisted := w.persisted ++ [.request 0 id n r] }
    | _, _, _ => next

/-- The recorder sees the retained head read through the Rust HTTP accessors,
including the method, raw origin target, HTTP version and sole Host field. -/
def validExchange (id ident : Nat) (x : Engine.Exchange) : Program ExchangeWire := do
  let some view := x.head | failure
  let req : HttpSpec.Request := { HttpSpec.Interface.getReq with
    method := view.method
    target := .origin view.target none
    version := ⟨view.major,view.minor⟩
    headers := [⟨view.fieldName,view.fieldValue⟩]
    hostInfo := some view.fieldValue }
  httpCalls .agent id Protocol.clientSend
  let q ← pass .agent id ident x.request
  httpCalls .server id [(.requestHead req .none,.silent),
    (.drainUser,.user (some (.requestHead x.requestId req))),
    (.drainUser,.user (some (.endMessage x.requestEnd [])))]
  httpCalls .server id Protocol.serverSend
  let r ← pass .server id (ident+1) x.reply
  let resp := { okHead with status := x.status }
  httpCalls .agent id [(.responseHead resp (.length 0),.silent),
    (.drainUser,.user (some (.responseHead x.responseId resp x.status))),
    (.drainUser,.user (some (.endMessage x.responseEnd [])))]
  return ⟨q,r⟩

def rejectedExchange (id ident : Nat) (x : Engine.Rejection) : Program ExchangeWire := do
  let q ← pass .agent id ident x.request
  httpCalls .server id Protocol.serverReject
  let r ← pass .server id (ident+1) x.reply
  guard (x.status == 400 && x.consumed == r.delivered.length)
  return ⟨q,r⟩

def finishWrite (id : Nat) : Program Unit := do
  let (ack, sealed) := ByteStream.Service.call streamCfg {} (.submit .finishWrite)
  let (out, _) := ByteStream.Service.call streamCfg sealed .transmit
  guard (ack == .submitted true && out == .wire (some .finishWrite))
  modify fun w => (w.note (.stream .server id (.submit .finishWrite) ack) (fun _ => rfl)).note
    (.stream .server id .transmit out) (fun _ => rfl)
  command .server id .close

def exercise (first : Engine.Exchange) (bad : Engine.Rejection) (again : Engine.Exchange) :
    Program (ExchangeWire × ExchangeWire × ExchangeWire) := do
  setupLink .agent
  setupLink .server
  connect 0 50000
  let a ← validExchange 0 4 first
  let b ← rejectedExchange 0 6 bad
  finishWrite 0
  let fin ← cross .server 8
  guard (fin.segment.header.flags.fin)
  drainAcks .agent 6
  connect 1 50001
  let c ← validExchange 1 9 again
  modify fun w => fresh w [[]]
  return (a,b,c)

def expectedRun := (exercise (Engine.expected 0) Engine.expectedError (Engine.expected 0)).run empty
def wires (r : ExchangeWire × ExchangeWire × ExchangeWire) :=
  [r.1.request.delivered,r.1.reply.delivered,r.2.1.request.delivered,
   r.2.1.reply.delivered,r.2.2.request.delivered,r.2.2.reply.delivered]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem tcp_stream_control : expectedRun.map (fun (r,_) => wires r) =
    some [getBytes, okBytes, malformedBytes, Engine.badReply, getBytes, okBytes] := by
  decide +kernel

/-- Summarize raw recorder entries by TCP flags, source port, payload length,
and sequence number, keeping server request observations as separate entries. -/
def recordSummary : Entry → String × Nat × Nat × Nat
  | .request _ id n _ => ("request", id, n, 0)
  | .attempt _ frame =>
    match Link.Eth.decode frame with
    | .ok ⟨_,_,_,.typed 2048 bytes⟩ =>
      let d := delivery .server bytes
      match TcpProtoSpec.decode (network d) d.payload with
      | .ok seg => (if seg.header.flags.syn then "SYN" else if seg.data.isEmpty then "ACK" else "data",
          seg.header.srcPort.toNat, seg.data.length, seg.header.seq.toNat)
      | _ => ("TCP error",0,0,0)
    | _ => ("link error",frame.length,0,0)

theorem recorder_order : expectedRun.map (fun (_, t) => t.persisted.map recordSummary) =
    some [("SYN",50000,0,100), ("ACK",50000,0,101), ("data",50000,27,101),
      ("request",0,0,0), ("ACK",50000,0,128), ("data",50000,28,128),
      ("ACK",50000,0,156), ("ACK",50000,0,156), ("SYN",50001,0,100),
      ("ACK",50001,0,101), ("data",50001,27,101), ("request",1,0,0),
      ("ACK",50001,0,128), ("link error",0,0,0)] := by
  set_option maxRecDepth 16384 in decide +kernel
end EndToEnd.Http.Control
