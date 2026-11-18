import SshEndHistory
import HttpWiring
import HttpRelease

/-! # The SSH release statement and its named driver contracts

The contracts are HTTP/1's six (`DriverLayers`, `CanCapture`,
`ClockContract`, `RecorderContract`, `Wiring`, `RunsControl`) on the SSH
history, and one of SSH's own, `EngineContract`: the server's SSH engine is
an implementation of the engine API (`SshSpec.Interface.Engine`) whose
configuration is valid and which meets the engine's obligations
(`SshSpec.Interface.Obligations`) under the profile's primitives. Those
primitives (`Ssh.Prims`: SHA-1, MD5, the block ciphers, ARCFOUR, zlib and
the signature schemes, and the random source) stay named contracts: the
obligations hold for whatever primitives the profile names, and
`CryptoContract` is the part of the obligations that ties the
configuration's hashing and host-key signing to them. -/

namespace EndToEnd.SecureShell
open Composition SshSpec SshSpec.Interface
open Http (Side TcpCall TcpCalled Queues Transfer ValidTransfers emptyQueues InitialHost)

/-! ## Lower-layer projections -/

def lowerObs {A : Type} (f : Http.Call → Option A) (c : Call) : Option A := c.lower.bind f

theorem project_lowered {A : Type} (f : Http.Call → Option A) (h : List Event) :
    project h (lowerObs f) = Http.project (lowered h) f := by
  unfold project Http.project lowered
  rw [List.filterMap_filterMap]
  congr 1
  funext e
  unfold lowerObs Event.lower
  rcases e.call.lower with _ | x <;> rfl

/-- The lower-layer state paths at one endpoint, as in the HTTP/1 history. -/
structure EndpointRun (side : Side) (ipCfg : IpSpec.Config) (iss : TcpSpec.IssSource)
    (h : List Event) : Prop where
  link : ∃ s t, LinkEngineSpec.Initial s ∧
    Path (fun x (p : LinkEngineSpec.Action × Option LinkEngineSpec.Output) y =>
      LinkEngineSpec.Transition x p.1 p.2 y) s (Http.project (lowered h) (Http.linkObs side)) t
  ip : ∃ s t, IpSpec.Initial ipCfg s ∧
    Path (Http.IpStep ipCfg) s (Http.project (lowered h) (Http.ipObs side)) t
  tcp : ∃ start last : TcpSpec.Host, InitialHost start ∧
    Path (TcpCalled iss) start (Http.project (lowered h) (Http.tcpObs side)) last

/-- Every SSH server socket's calls are spec moves from the configuration's
initial state. -/
def ServerRun (pr : Profile) (cfg : Config) (h : List Event) : Prop :=
  ∀ id, ∃ t, Path (SshMove pr cfg) (initial cfg) (project h (sshObs id)) t

def StreamRun (h : List Event) : Prop := Http.StreamRun (lowered h)

def edgeHistory (h : List Event) : History := Http.edgeHistory (lowered h)

def ingressObs : Call → Option (List Bytes)
  | .ingress bs => some bs | _ => none

/-! ## Timing -/

structure ClockView where
  last : Nat := 0
  tick : Nat → Nat := fun _ => 0

def ClockView.after (v : ClockView) (e : Event) : ClockView :=
  ⟨e.time, fun id => match e.call with
    | .ssh n (.step (.tick _) _) => if n = id then e.time else v.tick id
    | _ => v.tick id⟩

/-- Calls are in time order within the network's range. The medium, IPv4 and
TCP clocks follow the call times, and each SSH server's `tick` advances its
milliseconds exactly to the call time. -/
def ClockView.permits (v : ClockView) (e : Event) : Prop :=
  v.last ≤ e.time ∧ e.time < NetworkSpec.Limit ∧ match e.call with
  | .network ⟨.step now _ _, _⟩ | .ip _ (.tick now) _ _ => now = e.time
  | .tcp _ (.step before after) => before.now ≤ after.now ∧ after.now ≤ e.time ∧
      (before.now ≠ after.now → after.now = e.time)
  | .ssh id (.step (.tick elapsed) _) => v.tick id + elapsed = e.time
  | _ => True

def Timely (v : ClockView) : List Event → Prop
  | [] => True
  | e :: rest => v.permits e ∧ Timely (v.after e) rest

theorem Timely.ordered {v : ClockView} {h : List Event} (ok : Timely v h) :
    (h.map Event.time).Pairwise (· ≤ ·) ∧ ∀ e ∈ h, v.last ≤ e.time := by
  induction h generalizing v with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨allowed, tail⟩ := ok
    obtain ⟨ordered, later⟩ := ih tail
    refine ⟨List.pairwise_cons.mpr ⟨?_,ordered⟩, ?_⟩
    · intro time mem
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
      exact later e he
    · intro e mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact allowed.1
      · exact Nat.le_trans allowed.1 (later e rest)

/-! ## The coupling of the byte stream to the SSH server -/

/-- The octets and values a socket holds between the stream and its SSH
engine: every octet read from the stream; where the binary packets start,
once the identification line is read; how many payloads the packet reader
has given; a payload taken and not yet delivered; a peer input read and not
yet stepped; the transport outputs drained; the writer's octets for them;
how many of those octets the stream has taken; and whether the engine has
closed the transport. -/
structure Buffers where
  inbox : Bytes := []
  start : Option Nat := none
  read : Nat := 0
  taken : Option Bytes := none
  pending : Option Input := none
  outputs : List TransportOutput := []
  written : Bytes := []
  sent : Nat := 0
  closing : Bool := false
  serialized : Nat := 0
  report : Option (Nat × Nat) := none

def packetOf : TransportOutput → Option Packet
  | .packet p => some p
  | _ => none

/-- RFC 4253 §6.4, §9: after a write, the epoch and extent of the one packet
it serialized, which the next `transmitted` report must name; a write that
serializes no packet keeps the report owed, and one that serializes more
than one leaves none to report. -/
def reportAfter (b : Buffers) (outs : List TransportOutput) (bs : Bytes) : Option (Nat × Nat) :=
  match (outs.drop b.serialized).filterMap packetOf with
  | [] => b.report
  | [p] => some (p.epoch, bs.length - b.written.length)
  | _ => none

/-- The inputs only the peer's octets can supply: its identification line
and its packets. -/
def peerInput : Input → Bool
  | .peerIdentification _ | .invalidIdentification | .receive _ | .transportError _ => true
  | _ => false

/-- The socket a stream or SSH call acts on. -/
def socketCalled : Call → Option (Side × Nat)
  | .stream p n _ _ => some (p, n)
  | .ssh n _ => some (.server, n)
  | _ => none

/-- RFC 4253 §4.2, §6, §11.1: one call on a socket's buffers. Octets read
from the stream reach the reader in order. The identification reader reads
from the first octet, and the packet reader reads everything after the
identification line, its payloads one at a time and in order. Each payload
is delivered once, and each peer input (the identification's, or a
payload's) is accepted once, in order: a refused step keeps it pending for a
retry, and the engine takes no peer input otherwise. Drained transport
outputs reach the writer in order, and the writer's octets only grow. A
write that serializes one packet owes one `transmitted` report naming that
packet's epoch and octet count (RFC 4253 §6.4, §9). The stream takes the
written octets in order. The write side finishes only after the engine
closes the transport, every drained output (the close included) has been
through the writer, and the stream has taken every written octet (§11.1).
The agent writes octets of its own choosing, and may finish its write side.
A result of none is a call these laws forbid. -/
def codecNext (ep : Side) (b : Buffers) : Call → Option Buffers
  | .stream _ _ .pull (.event (some (.data r))) => some { b with inbox := b.inbox ++ r.bytes }
  | .ssh _ (.identify bs r) =>
    if bs = b.inbox ∧ b.start = none ∧ b.pending = none then
      match r with
      | some (input, rest) =>
        some { b with start := some (bs.length - rest.length), pending := some input }
      | none => some b
    else none
  | .ssh _ (.payload _ _ wire i p) =>
    match b.start with
    | some k => if wire = b.inbox.drop k ∧ i = b.read ∧ b.taken = none then
        some { b with read := b.read + 1, taken := some p } else none
    | none => none
  | .ssh _ (.deliver p input) =>
    if b.taken = some p ∧ b.pending = none then some { b with taken := none, pending := some input }
    else none
  | .ssh _ (.step input r) =>
    if peerInput input then
      if b.pending = some input then
        some { b with pending := if r.isSome then none else b.pending }
      else none
    else match input, r with
      | .drainTransport, some (.transport (some out)) =>
        some { b with outputs := b.outputs ++ [out], closing := b.closing || out matches .close }
      | .transmitted e n, _ =>
        if b.report = some (e, n) then
          some { b with report := if r.isSome then none else b.report }
        else none
      | _, _ => some b
  | .ssh _ (.write outs bs) =>
    if outs = b.outputs ∧ b.written <+: bs then
      some { b with written := bs, serialized := outs.length, report := reportAfter b outs bs }
    else none
  | .stream _ _ (.submit (.write range)) (.submitted accepted) =>
    if ep = .agent then some b
    else if range.bytes <+: b.written.drop b.sent then
      some { b with sent := if accepted then b.sent + range.bytes.length else b.sent }
    else none
  | .stream _ _ (.submit .finishWrite) _ =>
    if ep = .agent ∨ (b.closing = true ∧ b.serialized = b.outputs.length ∧ b.sent = b.written.length)
    then some b else none
  | _ => some b

/-! ### The laws, checked on the cases a review raised -/

/-- A refused peer input stays pending: the same input can be stepped again
when there is room, exactly once, and only then can the next payload be
taken. -/
theorem refusal_retained (n : Nat) (b : Buffers) (i : Input) (peer : peerInput i = true)
    (held : b.pending = some i) :
    codecNext .server b (.ssh n (.step i none)) = some b ∧
    codecNext .server b (.ssh n (.step i (some .none))) = some { b with pending := none } := by
  refine ⟨?_, by simp [codecNext, peer, held]⟩
  cases b
  simp_all [codecNext]

/-- The write side cannot finish while a drained output (a DISCONNECT, a
close) has not been through the writer. -/
theorem finish_after_serialization (b : Buffers) (unwritten : b.serialized ≠ b.outputs.length)
    (n : Nat) (r : ByteStream.Service.Output) :
    codecNext .server b (.stream .server n (.submit .finishWrite) r) = none := by
  cases r <;> simp [codecNext, unwritten]

/-- A transmitted report must name the epoch and extent of the one packet
the last write serialized. -/
theorem report_checked (b : Buffers) (e k : Nat) (wrong : b.report ≠ some (e, k)) (n : Nat)
    (r : Option Observation) :
    codecNext .server b (.ssh n (.step (.transmitted e k) r)) = none := by
  cases r <;> simp [codecNext, peerInput, wrong]

/-- A call on another socket, or on none, leaves these buffers alone. -/
def codecStep (ep : Side) (id : Nat) (b : Buffers) (c : Call) (z : Buffers) : Prop :=
  if socketCalled c = some (ep, id) then codecNext ep b c = some z else z = b

/-- The HTTP/1 history's FIFO transfers, on the lower-layer calls. -/
def transfers (iss : Side → TcpSpec.IssSource) (before after : Side → TcpSpec.Host) (c : Call) :
    List Transfer :=
  match c.lower with
  | some l => Http.transfers iss before after l
  | none => []

def tcpObs (side : Side) : Call → Option TcpCall := lowerObs (Http.tcpObs side)

structure BoundaryState where
  queues : Queues
  codec : Side → Nat → Buffers
  tcp : Side → TcpSpec.Host
  apps : Nat → State

/-- One call on the joined stack: the physical and socket FIFO laws, each
socket's codec buffers, each TCP host's transition and each SSH server's
spec move, all on the same call. -/
def Joined (iss : Side → TcpSpec.IssSource) (pr : Profile) (cfg : Config)
    (x : BoundaryState) (e : Event) (y : BoundaryState) : Prop :=
  ValidTransfers x.queues (transfers iss x.tcp y.tcp e.call) y.queues ∧ (∀ ep,
    (match tcpObs ep e.call with
      | none => y.tcp ep = x.tcp ep
      | some c => TcpCalled (iss ep) (x.tcp ep) c (y.tcp ep)) ∧
    ∀ id, codecStep ep id (x.codec ep id) e.call (y.codec ep id)) ∧
  ∀ id, match sshObs id e.call with
    | none => y.apps id = x.apps id
    | some c => SshMove pr cfg (x.apps id) c (y.apps id)

def Coupled (iss : Side → TcpSpec.IssSource) (pr : Profile) (cfg : Config) (h : List Event) :
    Prop :=
  ∃ s t, s.queues = emptyQueues ∧ (∀ ep id, s.codec ep id = {}) ∧ (∀ ep, InitialHost (s.tcp ep)) ∧
    (∀ id, s.apps id = initial cfg) ∧ Path (Joined iss pr cfg) s h t

/-! ## The driver and its contracts -/

structure Driver (S : Type) where
  start : S
  call : S → Event → S → Prop
  persisted : S → List Entry

def Driver.executes (d : Driver S) (h : List Event) (log : List Entry) : Prop :=
  ∃ last, Path d.call d.start h last ∧ log = d.persisted last

abbrev Tracks (d : Driver S) (view : S → V) (obs : Call → Option E) (step : V → E → V → Prop) :=
  ProjectsCall d.call view (fun e => obs e.call) step

theorem Tracks.path {d : Driver S} {view : S → V} {obs : Call → Option E} {step : V → E → V → Prop}
    (track : Tracks d view obs step) (run : Path d.call s h t) :
    Path step (view s) (project h obs) (view t) :=
  project_history (call := d.call) (view := view) (observe := fun e => obs e.call) (step := step) track run

/-- The crypto contract: the configuration's hashing, host-key signing and
authentication-signature verification compute the profile's primitives
(RFC 4253 §6.6, §7.2, §8, RFC 4252 §7, §9), and its encodings are the
protocol's. The primitives themselves stay abstract. -/
def CryptoContract (pr : Profile) (cfg : Config) : Prop := ServiceObligations pr.prims cfg

/-- SSH's own contract: the server's configuration is valid, and its engine
meets the engine's obligations (RFC 4253, 4252 and 4254 as
`SshSpec.Interface.Obligations`) under the profile. The obligations include
the crypto contract. -/
structure EngineContract {σ : Type} (pr : Profile) (cfg : Config) (engine : Engine σ) : Prop where
  valid : cfg.Valid
  obligations : Obligations pr.prims pr.mode pr.own pr.peer cfg engine

theorem EngineContract.crypto {σ : Type} {pr : Profile} {cfg : Config} {engine : Engine σ}
    (c : EngineContract pr cfg engine) : CryptoContract pr cfg := c.obligations.services

/-- Each layer owner supplies actual state views, constructor evidence and one
observation-preserving refinement per call, as for HTTP/1. Each SSH server
socket is the implementation `engine`, started by its constructor from the
configuration, and every call on it is a call of that implementation. -/
structure DriverLayers {σ : Type} (d : Driver S) (ipCfg : Side → IpSpec.Config)
    (iss : Side → TcpSpec.IssSource) (cfg : Config) (engine : Engine σ) where
  net : S → NetRefines.translated.Machine
  link : Side → S → LinkEngineSpec.State
  ip : Side → S → IpSpec.Machine
  tcp : Side → S → TcpSpec.Host
  app : Nat → S → σ
  stream : Side → Nat → S → ByteStream.Service.State
  streamCfg : Side → Nat → ByteStream.Service.Config
  netStart : NetRefines.translated.create medium = some (net d.start)
  linkStart : ∀ ep, LinkEngineSpec.Initial (link ep d.start)
  ipStart : ∀ ep, IpSpec.Initial (ipCfg ep) (ip ep d.start)
  tcpStart : ∀ ep, InitialHost (tcp ep d.start)
  appStart : ∀ id, app id d.start = engine.start cfg
  streamStart : ∀ ep id, stream ep id d.start = {}
  limits : ∀ ep id, (streamCfg ep id).send.Valid ∧ (streamCfg ep id).recv.Valid
  netCall : Tracks d net (lowerObs Http.netObs) NetCall
  linkCall : ∀ ep, Tracks d (link ep) (lowerObs (Http.linkObs ep))
    (fun s p t => LinkEngineSpec.Transition s p.1 p.2 t)
  ipCall : ∀ ep, Tracks d (ip ep) (lowerObs (Http.ipObs ep)) (Http.IpStep (ipCfg ep))
  tcpCall : ∀ ep, Tracks d (tcp ep) (tcpObs ep) (TcpCalled (iss ep))
  appCall : ∀ id, Tracks d (app id) (sshObs id) (EngineCall engine)
  streamCall : ∀ ep id, Tracks d (stream ep id) (lowerObs (Http.streamObs ep id))
    (fun s p t => ByteStream.Service.call (streamCfg ep id) s p.1 = (p.2, t))

theorem edge_projections (h : List Event) :
    networkCalls (edgeHistory h) = project h (lowerObs Http.netObs) := by
  rw [project_lowered]
  exact Http.edge_projections _

theorem DriverLayers.paths {σ : Type} {d : Driver S} {cfg : Config} {engine : Engine σ}
    {pr : Profile} (l : DriverLayers d ipCfg iss cfg engine) (contract : EngineContract pr cfg engine)
    (run : Path d.call d.start h t) :
    (∀ ep, EndpointRun ep (ipCfg ep) (iss ep) h) ∧ ServerRun pr cfg h ∧ StreamRun h ∧
    ∃ m, NetworkSpec.Execution NetRefines.translated medium m (networkCalls (edgeHistory h)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ep
    refine ⟨⟨_, l.link ep t, l.linkStart ep, ?_⟩, ⟨_, l.ip ep t, l.ipStart ep, ?_⟩,
      ⟨_, l.tcp ep t, l.tcpStart ep, ?_⟩⟩
    · rw [← project_lowered]; exact Tracks.path (l.linkCall ep) run
    · rw [← project_lowered]; exact Tracks.path (l.ipCall ep) run
    · rw [← project_lowered]; exact Tracks.path (l.tcpCall ep) run
  · intro id
    have calls := Tracks.path (l.appCall id) run
    rw [l.appStart id] at calls
    exact ⟨_, engine_start_path contract.valid contract.obligations calls⟩
  · intro ep id
    refine ⟨l.streamCfg ep id, l.stream ep id t, (l.limits ep id).1, (l.limits ep id).2, ?_⟩
    rw [← l.streamStart ep id, ← project_lowered]
    exact Tracks.path (l.streamCall ep id) run
  · refine ⟨l.net t, ?_⟩
    rw [edge_projections]
    have execution := Tracks.path l.netCall run
    simpa only [List.nil_append] using net_path execution (.initial l.netStart)

/-- The agents may always offer another batch at capture, including duplicate
and empty frames. -/
def CanCapture (d : Driver S) := ∀ s (batch : List Bytes), ∃ t time, d.call s ⟨time, .ingress batch⟩ t

theorem admits_ingress {d : Driver S} (capture : CanCapture d) (offers : List (List Bytes)) :
    ∃ h log, d.executes h log ∧ project h ingressObs = offers := by
  suffices ∀ s, ∃ h t, Path d.call s h t ∧ project h ingressObs = offers by
    obtain ⟨h,t,path,eq⟩ := this d.start
    exact ⟨h, d.persisted t, ⟨t,path,rfl⟩, eq⟩
  induction offers with
  | nil => intro s; exact ⟨[], s, .nil, rfl⟩
  | cons first rest ih =>
    intro s
    obtain ⟨t, time, next⟩ := capture s first
    obtain ⟨tail, last, path, eq⟩ := ih t
    exact ⟨_::tail, last, .cons next path, congrArg (List.cons first) eq⟩

structure RecorderContract (d : Driver S) : Prop where
  start : d.persisted d.start = []
  append : ∀ {s e t}, d.call s e t → d.persisted t = d.persisted s ++ capture e

theorem RecorderContract.log {d : Driver S} (r : RecorderContract d) (run : Path d.call d.start h t) :
    d.persisted t = h.flatMap capture := by
  simpa [r.start] using persisted_path (@r.append) run

structure ClockContract (d : Driver S) where
  view : S → ClockView
  start : view d.start = {}
  stamp : ∀ {s e t}, d.call s e t → (view s).permits e ∧ view t = (view s).after e

theorem ClockContract.path {d : Driver S} (c : ClockContract d) (p : Path d.call s h t) :
    Timely (c.view s) h := by
  induction p with
  | nil => trivial
  | cons called _ ih =>
    obtain ⟨permitted, next⟩ := c.stamp called
    exact ⟨permitted, next ▸ ih⟩

/-- The evaluator relates its real queues and socket buffers to the FIFO and
codec laws on each call, acting on the actual TCP hosts the layers supply. -/
structure Wiring {σ : Type} {d : Driver S} {cfg : Config} {engine : Engine σ}
    (l : DriverLayers d ipCfg iss cfg engine) where
  represents : S → Queues × (Side → Nat → Buffers) → Prop
  start : represents d.start (emptyQueues, fun _ _ => {})
  step : ∀ {s e t q}, d.call s e t → represents s q → ∃ z, represents t z ∧
    ValidTransfers q.1 (transfers iss (fun ep => l.tcp ep s) (fun ep => l.tcp ep t) e.call) z.1 ∧
    ∀ ep id, codecStep ep id (q.2 ep id) e.call (z.2 ep id)

theorem Wiring.coupled {σ : Type} {d : Driver S} {cfg : Config} {engine : Engine σ} {pr : Profile}
    {l : DriverLayers d ipCfg iss cfg engine} (contract : EngineContract pr cfg engine)
    (wire : Wiring l) (run : Path d.call d.start h last) : Coupled iss pr cfg h := by
  let view (s : S) (q : Queues × (Side → Nat → Buffers)) : BoundaryState :=
    ⟨q.1, q.2, fun ep => l.tcp ep s, fun id => engine.view (l.app id s)⟩
  suffices ∀ {s cs t}, Path d.call s cs t → (∀ id, engine.Reachable cfg (l.app id s)) →
      ∀ q, wire.represents s q → ∃ z, Path (Joined iss pr cfg) (view s q) cs (view t z) by
    obtain ⟨z, path⟩ := this run (fun id => by rw [l.appStart id]; exact .start) _ wire.start
    refine ⟨_, _, rfl, fun _ _ => rfl, l.tcpStart, fun id => ?_, path⟩
    simp only [view, l.appStart id]
    exact contract.obligations.start contract.valid
  intro s cs t path
  induction path with
  | nil => intro _ q _; exact ⟨q, .nil⟩
  | @cons s e t rest endState call _ ih =>
    intro reach q rel
    obtain ⟨mid, rel', fifo, codec⟩ := wire.step call rel
    have reach' : ∀ id, engine.Reachable cfg (l.app id t) := by
      intro id
      have track := l.appCall id call
      cases obs : sshObs id e.call with
      | none => simp only [obs] at track; rw [track]; exact reach id
      | some c =>
        simp only [obs] at track
        exact (engine_move contract.valid contract.obligations (reach id) track).2
    obtain ⟨last, tail⟩ := ih reach' mid rel'
    refine ⟨last, .cons ⟨fifo, fun ep => ⟨?_, fun id => codec ep id⟩, fun id => ?_⟩ tail⟩
    · have step := l.tcpCall ep call
      cases eq : tcpObs ep e.call <;> simpa [eq, view] using step
    · have track := l.appCall id call
      cases obs : sshObs id e.call with
      | none => simp only [obs] at track; simp [view, track]
      | some c =>
        simp only [obs] at track
        exact (engine_move contract.valid contract.obligations (reach id) track).1

def RunsControl (d : Driver S) (chosen : List Event) : Prop := ∃ s, Path d.call d.start chosen s

end EndToEnd.SecureShell
