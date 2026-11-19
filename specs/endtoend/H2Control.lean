import H2History
import HttpPhysical
import HttpWiring

/-! # The closed HTTP/2 control run

One finite loss-free schedule at time zero, on the HTTP/1 control's hosts,
addresses, links and routed medium. Every TCP host step is checked by the
TCP spec (`TcpCalled`) as it is taken, and every HTTP/2 endpoint call is a
call of the model engine `Satisfiable.model` (`EngineCall`), taken through the
checked evaluation of `H2Model`. -/

namespace EndToEnd.Http2.Control
open Http.Transport TcpSpec Composition
open Http (Side TcpCall TcpCalled addr addrBytes delivery incoming hasRoom default_choice LocalTcp)
open Http2Spec.Interface Http2Spec.Interface.Satisfiable

noncomputable section

/-! ## Endpoint configuration -/

/-- HPACK decoder limits that admit every integer of the control. -/
def limits : Hpack.Limits := Runs.limits

/-- The server advertises SETTINGS_HEADER_TABLE_SIZE 0, so the client's first
field block after the acknowledgment must begin with a dynamic table size
update (RFC 7541 §4.2, RFC 9113 §4.3.1). -/
def config : Side → Config
  | .agent => { role := .client, ours := {}, hpack := limits }
  | .server => { role := .server, ours := { headerTableSize := 0 }, hpack := limits }

theorem config_starts (ep : Side) : (model.start (config ep)).isSome = true := by
  cases ep <;> decide +kernel

def start (ep : Side) : Model := (model.start (config ep)).get (config_starts ep)

theorem start_made (ep : Side) : model.start (config ep) = some (start ep) := by
  simp [start]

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

structure Trace where
  calls : List Event
  hosts : Side → Host
  apps : Side → Nat → Model
  persisted : List Entry
  admin : ∀ e ∈ calls, Administrative e.call
  valid : ∀ side, Path (TcpCalled (iss side)) (host side) (project calls (tcpView side)) (hosts side)
  engines : ∀ side id, Path (EngineCall model) (start side) (project calls (h2Obs side id))
    (apps side id)

def empty : Trace := ⟨[], host, fun ep _ => start ep, [], by simp, fun _ => .nil, fun _ _ => .nil⟩

def Trace.tcp (w : Trace) (ep : Side) (call : TcpCall) (t : Host)
    (legal : TcpCalled (iss ep) (w.hosts ep) call t)
    (localStep : Administrative (.tcp ep call) := by trivial) : Trace where
  calls := w.calls ++ [mark (.tcp ep call)]
  hosts := fun side => if side = ep then t else w.hosts side
  apps := w.apps
  persisted := w.persisted
  admin := admin_snoc w.admin localStep
  valid := by
    intro side
    by_cases eq : side = ep
    · subst side
      simpa [project, mark, tcpView] using path_snoc (w.valid ep) legal
    · simpa [project, mark, tcpView, eq, Ne.symm eq] using w.valid side
  engines := fun side id => by simpa [project, mark, h2Obs] using w.engines side id

def Trace.note (w : Trace) (c : Call) (other : ∀ ep, tcpView ep c = none)
    (apps : ∀ ep id, h2Obs ep id c = none) (localStep : Administrative c := by trivial) : Trace :=
  { w with
    calls := w.calls ++ [mark c]
    admin := admin_snoc w.admin localStep
    valid := fun ep => by simpa [project, mark, other] using w.valid ep
    engines := fun ep id => by simpa [project, mark, apps] using w.engines ep id }

/-- One HTTP/2 endpoint call, with its model transition. -/
def Trace.app (w : Trace) (ep : Side) (id : Nat) (c : H2Call) (t : Model)
    (legal : EngineCall model (w.apps ep id) c t) : Trace where
  calls := w.calls ++ [mark (.h2 ep id c)]
  hosts := w.hosts
  apps := fun side n => if side = ep ∧ n = id then t else w.apps side n
  persisted := w.persisted ++ capture (mark (.h2 ep id c))
  admin := admin_snoc w.admin trivial
  valid := fun side => by simpa [project, mark, tcpView] using w.valid side
  engines := by
    intro side n
    by_cases eq : side = ep ∧ n = id
    · obtain ⟨rfl, rfl⟩ := eq
      simpa [project, mark, h2Obs] using path_snoc (w.engines side n) legal
    · have other : ¬ (ep = side ∧ id = n) := fun ⟨a, b⟩ => eq ⟨a.symm, b.symm⟩
      simpa [project, mark, h2Obs, eq, other] using w.engines side n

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
    (apps : ∀ ep id, h2Obs ep id c = none := by intro _ _; rfl)
    (localStep : Administrative c := by trivial) : Program Unit :=
  modify fun w => w.note c other apps localStep

def setupLink (ep : Side) : Program Unit := do
  for o in (linkStart ep).out do
    note (.link ep .drain (some o))
  note (.link ep .drain none)
  note (.link ep (.arp (arp ep)) none)

def fresh (frames : List Bytes) : Program Unit := do
  note (.ingress frames)
  modify fun w => { w with persisted := w.persisted ++ frames.map (.attempt 0) }

def taken (w : Trace) : Nat :=
  (project w.calls fun | .network ⟨.step _ _ bs, _⟩ => some bs.length | _ => none).sum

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

def transfer (ep : Side) (id ident : Nat) (r : ByteStream.Service.Range) :
    Program (SentFrame × ByteStream.Service.Range) := do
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

structure Passage where
  flight : SentFrame
  delivered : Bytes

/-- Octets written into one socket cross the stream, TCP, IPv4, the link and
the medium, and come out of the peer's stream as one owned range. -/
def pass (ep : Side) (id ident : Nat) (bytes : Bytes) : Program Passage := do
  let fromWriter ← streamPair ep id ⟨bytes,bytes.length⟩ true
  let (flight, read) ← transfer ep id ident fromWriter
  let toReader ← streamPair (peer ep) id read false
  drainAcks (peer ep) 6
  return ⟨flight,toReader.bytes⟩

def finishWrite (ep : Side) (id : Nat) : Program Unit := do
  let (ack, sealed) := ByteStream.Service.call streamCfg {} (.submit .finishWrite)
  let (out, _) := ByteStream.Service.call streamCfg sealed .transmit
  guard (ack == .submitted true && out == .wire (some .finishWrite))
  note (.stream ep id (.submit .finishWrite) ack)
  note (.stream ep id .transmit out)
  command ep id .close

/-! ## The HTTP/2 endpoints -/

/-- One accepted engine step other than `drainWire` and `drainEvent`. -/
def submit (ep : Side) (id : Nat) (input : Http2Spec.Interface.Input) : Program Unit := do
  let w ← get
  let mo := w.apps ep id
  if notWire : input ≠ .drainWire then
    if notEvent : input ≠ .drainEvent then
      match checked : stepChecked mo input with
      | none => failure
      | some (accepted, next) =>
        guard accepted
        set (w.app ep id (.step input accepted) next ⟨notWire, notEvent, step_of_checked checked⟩)
    else failure
  else failure

/-- Poll and drain the wire queue until it is idle or closes the transport. -/
def flush (ep : Side) (id : Nat) : Nat → Program (Bytes × Bool)
  | 0 => failure
  | n + 1 => do
    let w ← get
    let mo := w.apps ep id
    let out := model.poll mo
    match out with
    | .idle => return ([], false)
    | _ =>
      match checked : stepChecked mo .drainWire with
      | none => failure
      | some (accepted, next) =>
        guard accepted
        set (w.app ep id (.write out accepted) next ⟨rfl, step_of_checked checked⟩)
        match out with
        | .octets bs => do
          let (more, closed) ← flush ep id n
          return (bs ++ more, closed)
        | _ => return ([], true)

/-- Read and step every complete frame of `bs`; the last read waits. -/
def feed (ep : Side) (id : Nat) (bs : Bytes) : Nat → Program Unit
  | 0 => failure
  | n + 1 => do
    let w ← get
    let mo := w.apps ep id
    match checked : readChecked mo bs with
    | none => failure
    | some r =>
      set (w.app ep id (.read bs r) mo ⟨read_of_checked checked, rfl⟩)
      match r with
      | none => guard bs.isEmpty
      | some (input, used) =>
        submit ep id input
        feed ep id (bs.drop used) n

/-- The application takes every queued notice, each with the drain that
removes it. -/
def notices (ep : Side) (id : Nat) : Nat → Program (List Notice)
  | 0 => failure
  | n + 1 => do
    let w ← get
    let mo := w.apps ep id
    match next : model.event mo with
    | none =>
      set (w.app ep id (.event none) mo ⟨next, rfl⟩)
      return []
    | some e =>
      match checked : stepChecked mo .drainEvent with
      | none => failure
      | some (accepted, after) =>
        if taken : accepted = true then
          set (w.app ep id (.event (some e)) after ⟨next, taken ▸ step_of_checked checked⟩)
          let rest ← notices ep id n
          return e :: rest
        else failure

/-- Everything `ep` has to write crosses to the peer, which reads all of it. -/
def send (ep : Side) (id ident : Nat) : Program (Bytes × Bool) := do
  let (bs, closed) ← flush ep id 8
  guard (!bs.isEmpty)
  let p ← pass ep id ident bs
  feed (peer ep) id p.delivered 8
  return (p.delivered, closed)

/-! ## The exchanges -/

def getFields : List Field := [⟨ascii ":method", ascii "GET"⟩, ⟨ascii ":scheme", ascii "http"⟩,
  ⟨ascii ":path", ascii "/"⟩, ⟨ascii ":authority", ascii "a"⟩]
def okFields : List Field := [⟨ascii ":status", ascii "200"⟩]
def body : Bytes := ascii "ok"

/-- RFC 9113 §6.5: a SETTINGS frame whose length, 7, is not a multiple of 6. -/
def malformed : Bytes := [0, 0, 7, 4, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0]

structure Wires where
  frames : List Bytes
  serverNotices : List Notice
  clientNotices : List Notice

/-- Connection preface and SETTINGS exchange (RFC 9113 §3.4, §6.5). -/
def preface (id ident : Nat) : Program (List Bytes) := do
  let (a, _) ← send .agent id ident
  let (b, _) ← send .server id (ident + 1)
  return [a, b]

/-- GET on `stream`, answered with 200 in HEADERS and DATA with END_STREAM. -/
def exchange (id ident stream : Nat) : Program Wires := do
  submit .agent id (.sendHeaders stream true getFields)
  let (q, _) ← send .agent id ident
  let s1 ← notices .server id 8
  submit .server id (.endStream stream)
  submit .server id (.sendHeaders stream false okFields)
  submit .server id (.sendData stream true none body)
  let (r, _) ← send .server id (ident + 1)
  submit .server id (.closed stream)
  let s2 ← notices .server id 8
  let c1 ← notices .agent id 8
  submit .agent id (.deliver stream body.length)
  submit .agent id (.endStream stream)
  submit .agent id (.closed stream)
  let c2 ← notices .agent id 8
  return ⟨[q, r], s1 ++ s2, c1 ++ c2⟩

/-- The agent writes the malformed frame on its socket. The server answers
with GOAWAY and closes its side of the transport. -/
def reject (id ident : Nat) : Program Wires := do
  let p ← pass .agent id ident malformed
  feed .server id p.delivered 8
  let sn ← notices .server id 8
  let (g, closed) ← send .server id (ident + 1)
  guard closed
  finishWrite .server id
  let fin ← cross .server (ident + 2)
  guard fin.segment.header.flags.fin
  drainAcks .agent 6
  let cn ← notices .agent id 8
  return ⟨[p.delivered, g], sn, cn⟩

structure Outcome where
  first : List Bytes
  get1 : Wires
  get3 : Wires
  bad : Wires
  again : List Bytes
  get1again : Wires

def exercise : Program Outcome := do
  setupLink .agent
  setupLink .server
  connect 0 50000
  let p ← preface 0 4
  let a ← exchange 0 6 1
  let b ← exchange 0 8 3
  let c ← reject 0 10
  connect 1 50001
  let q ← preface 1 13
  let d ← exchange 1 15 1
  fresh [[]]
  return ⟨p, a, b, c, q, d⟩

def expectedRun := exercise.run empty

end

end EndToEnd.Http2.Control
