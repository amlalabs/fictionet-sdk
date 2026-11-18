import H2History
import HttpWiring
import HttpRelease

/-! # The HTTP/2 release statement and its named driver contracts

The contracts are HTTP/1's six (`DriverLayers`, `CanCapture`,
`ClockContract`, `RecorderContract`, `Wiring`, `RunsControl`) on the HTTP/2
history, and one of HTTP/2's own, `EngineContract`: every HTTP/2 endpoint is
an implementation of the engine API (`Http2Spec.Interface.Engine`) that meets
the engine's obligations (`Http2Spec.Interface.Obligations`). -/

namespace EndToEnd.Http2
open Composition Http2Spec.Interface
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

/-- The lower-layer state paths at one endpoint, as in the HTTP/1 history, and
every HTTP/2 endpoint's calls as spec moves from the configuration's start. -/
structure EndpointRun (side : Side) (ipCfg : IpSpec.Config) (iss : TcpSpec.IssSource)
    (cfg : Config) (h : List Event) : Prop where
  link : ∃ s t, LinkEngineSpec.Initial s ∧
    Path (fun x (p : LinkEngineSpec.Action × Option LinkEngineSpec.Output) y =>
      LinkEngineSpec.Transition x p.1 p.2 y) s (Http.project (lowered h) (Http.linkObs side)) t
  ip : ∃ s t, IpSpec.Initial ipCfg s ∧
    Path (Http.IpStep ipCfg) s (Http.project (lowered h) (Http.ipObs side)) t
  tcp : ∃ start last : TcpSpec.Host, InitialHost start ∧
    Path (TcpCalled iss) start (Http.project (lowered h) (Http.tcpObs side)) last
  http2 : ∃ s₀, cfg.start = some s₀ ∧ ∀ id, ∃ t,
    Path (H2Move cfg) (Socket.start cfg s₀) (project h (h2Obs side id)) t

def StreamRun (h : List Event) : Prop := Http.StreamRun (lowered h)

def edgeHistory (h : List Event) : History := Http.edgeHistory (lowered h)

def ingressObs : Call → Option (List Bytes)
  | .ingress bs => some bs | _ => none

/-! ## Timing -/

structure ClockView where
  last : Nat := 0
  tick : Side → Nat → Nat := fun _ _ => 0

def ClockView.after (v : ClockView) (e : Event) : ClockView :=
  ⟨e.time, fun ep id => match e.call with
    | .h2 side n (.step (.tick _) _) => if side = ep ∧ n = id then e.time else v.tick ep id
    | _ => v.tick ep id⟩

/-- Calls are in time order within the network's range. The medium, IPv4 and
TCP clocks follow the call times, and each HTTP/2 endpoint's `tick` advances
its milliseconds exactly to the call time. -/
def ClockView.permits (v : ClockView) (e : Event) : Prop :=
  v.last ≤ e.time ∧ e.time < NetworkSpec.Limit ∧ match e.call with
  | .network ⟨.step now _ _, _⟩ | .ip _ (.tick now) _ _ => now = e.time
  | .tcp _ (.step before after) => before.now ≤ after.now ∧ after.now ≤ e.time ∧
      (before.now ≠ after.now → after.now = e.time)
  | .h2 ep id (.step (.tick elapsed) _) => v.tick ep id + elapsed = e.time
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

/-! ## The coupling of the byte stream to the HTTP/2 endpoints -/

/-- The octets an endpoint holds between the stream and its engine:
received octets its reader has not consumed, written octets the stream has
not taken, and whether the engine has closed the transport. -/
structure Buffers where
  inbox : Bytes := []
  outbox : Bytes := []
  closing : Bool := false
  deriving DecidableEq

/-- The socket a stream or HTTP/2 call acts on. -/
def socketCalled : Call → Option (Side × Nat)
  | .stream p n _ _ | .h2 p n _ => some (p, n)
  | _ => none

/-- RFC 9113 §3.4, §4.1, §5.4.1, §6.8: one call on a socket's buffers.
Received octets reach the reader in order, and a read consumes exactly the
prefix it used; written octets reach the stream in order, and a write the
stream takes is a prefix of them; the write side finishes only after the
engine closes the transport with nothing left unwritten. The agent may also
write octets of its own choosing straight into its socket, and finish its
write side, when its engine has nothing unwritten. A result of none is a call these
laws forbid. -/
def codecNext (ep : Side) (b : Buffers) : Call → Option Buffers
  | .stream _ _ .pull (.event (some (.data r))) => some { b with inbox := b.inbox ++ r.bytes }
  | .h2 _ _ (.read bs r) =>
    if bs = b.inbox then
      some { b with inbox := match r with | some (_, used) => b.inbox.drop used | none => b.inbox }
    else none
  | .h2 _ _ (.write (.octets bs) _) => some { b with outbox := b.outbox ++ bs }
  | .h2 _ _ (.write .close _) => some { b with closing := true }
  | .stream _ _ (.submit (.write range)) (.submitted accepted) =>
    if range.bytes.isPrefixOf b.outbox then
      some { b with outbox := if accepted then b.outbox.drop range.bytes.length else b.outbox }
    else if ep = .agent ∧ b.outbox = [] then some b else none
  | .stream _ _ (.submit .finishWrite) _ =>
    if (b.closing = true ∨ ep = .agent) ∧ b.outbox = [] then some b else none
  | _ => some b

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
  apps : Side → Nat → Socket

/-- One call on the joined stack: the physical and socket FIFO laws, each
socket's codec buffers, each TCP host's transition and each HTTP/2
endpoint's spec move, all on the same call. -/
def Joined (iss : Side → TcpSpec.IssSource) (cfg : Side → Config)
    (x : BoundaryState) (e : Event) (y : BoundaryState) : Prop :=
  ValidTransfers x.queues (transfers iss x.tcp y.tcp e.call) y.queues ∧ ∀ ep,
    (match tcpObs ep e.call with
      | none => y.tcp ep = x.tcp ep
      | some c => TcpCalled (iss ep) (x.tcp ep) c (y.tcp ep)) ∧
    ∀ id, codecStep ep id (x.codec ep id) e.call (y.codec ep id) ∧
      match h2Obs ep id e.call with
      | none => y.apps ep id = x.apps ep id
      | some c => H2Move (cfg ep) (x.apps ep id) c (y.apps ep id)

def Coupled (iss : Side → TcpSpec.IssSource) (cfg : Side → Config) (h : List Event) : Prop :=
  ∃ s t, s.queues = emptyQueues ∧ (∀ ep id, s.codec ep id = {}) ∧ (∀ ep, InitialHost (s.tcp ep)) ∧
    (∀ ep, ∃ s₀, (cfg ep).start = some s₀ ∧ ∀ id, s.apps ep id = Socket.start (cfg ep) s₀) ∧
    Path (Joined iss cfg) s h t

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

/-- HTTP/2's own contract: every endpoint implementation meets the engine's
obligations (RFC 9113 and RFC 7541 as `Http2Spec.Interface.Obligations`). -/
def EngineContract {σ : Type} (engine : Side → Engine σ) : Prop := ∀ ep, Obligations (engine ep)

/-- Each layer owner supplies actual state views, constructor evidence and one
observation-preserving refinement per call, as for HTTP/1. Each HTTP/2
endpoint is the implementation `engine ep`, started by its constructor from
the configuration, and every call on it is a call of that implementation. -/
structure DriverLayers {σ : Type} (d : Driver S) (ipCfg : Side → IpSpec.Config)
    (iss : Side → TcpSpec.IssSource) (cfg : Side → Config) (engine : Side → Engine σ) where
  net : S → NetRefines.translated.Machine
  link : Side → S → LinkEngineSpec.State
  ip : Side → S → IpSpec.Machine
  tcp : Side → S → TcpSpec.Host
  app : Side → Nat → S → σ
  stream : Side → Nat → S → ByteStream.Service.State
  streamCfg : Side → Nat → ByteStream.Service.Config
  netStart : NetRefines.translated.create medium = some (net d.start)
  linkStart : ∀ ep, LinkEngineSpec.Initial (link ep d.start)
  ipStart : ∀ ep, IpSpec.Initial (ipCfg ep) (ip ep d.start)
  tcpStart : ∀ ep, InitialHost (tcp ep d.start)
  appStart : ∀ ep id, (engine ep).start (cfg ep) = some (app ep id d.start)
  streamStart : ∀ ep id, stream ep id d.start = {}
  limits : ∀ ep id, (streamCfg ep id).send.Valid ∧ (streamCfg ep id).recv.Valid
  netCall : Tracks d net (lowerObs Http.netObs) NetCall
  linkCall : ∀ ep, Tracks d (link ep) (lowerObs (Http.linkObs ep))
    (fun s p t => LinkEngineSpec.Transition s p.1 p.2 t)
  ipCall : ∀ ep, Tracks d (ip ep) (lowerObs (Http.ipObs ep)) (Http.IpStep (ipCfg ep))
  tcpCall : ∀ ep, Tracks d (tcp ep) (tcpObs ep) (TcpCalled (iss ep))
  appCall : ∀ ep id, Tracks d (app ep id) (h2Obs ep id) (EngineCall (engine ep))
  streamCall : ∀ ep id, Tracks d (stream ep id) (lowerObs (Http.streamObs ep id))
    (fun s p t => ByteStream.Service.call (streamCfg ep id) s p.1 = (p.2, t))

theorem edge_projections (h : List Event) :
    networkCalls (edgeHistory h) = project h (lowerObs Http.netObs) := by
  rw [project_lowered]
  exact Http.edge_projections _

/-- An endpoint's state at every point of a run is reachable from its
constructor, and its calls are spec moves. -/
theorem app_path {σ : Type} {ep : Side} {id : Nat} {d : Driver S} {engine : Side → Engine σ} {cfg : Side → Config}
    {view : S → σ} (ob : Obligations (engine ep)) (track : Tracks d view (h2Obs ep id) (EngineCall (engine ep)))
    (run : Path d.call s h t) (reach : (engine ep).Reachable (cfg ep) (view s)) :
    Path (H2Move (cfg ep)) (socketOf (engine ep) (view s)) (project h (h2Obs ep id))
      (socketOf (engine ep) (view t)) := by
  have calls := Tracks.path track run
  exact engine_path ob reach calls

theorem DriverLayers.paths {σ : Type} {d : Driver S} {engine : Side → Engine σ}
    (l : DriverLayers d ipCfg iss cfg engine) (contract : EngineContract engine)
    (run : Path d.call d.start h t) :
    (∀ ep, EndpointRun ep (ipCfg ep) (iss ep) (cfg ep) h) ∧ StreamRun h ∧
    ∃ m, NetworkSpec.Execution NetRefines.translated medium m (networkCalls (edgeHistory h)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ep
    refine ⟨⟨_, l.link ep t, l.linkStart ep, ?_⟩, ⟨_, l.ip ep t, l.ipStart ep, ?_⟩,
      ⟨_, l.tcp ep t, l.tcpStart ep, ?_⟩, ?_⟩
    · rw [← project_lowered]; exact Tracks.path (l.linkCall ep) run
    · rw [← project_lowered]; exact Tracks.path (l.ipCall ep) run
    · rw [← project_lowered]; exact Tracks.path (l.tcpCall ep) run
    · have made := l.appStart ep 0
      have view := (contract ep).start (cfg ep)
      rw [made, Option.map_some] at view
      refine ⟨_, view.symm, fun id => ⟨socketOf (engine ep) (l.app ep id t), ?_⟩⟩
      have start := l.appStart ep id
      obtain ⟨dec, enc⟩ := (contract ep).contexts (cfg ep) _ start
      have same : (engine ep).view (l.app ep id d.start) = (engine ep).view (l.app ep 0 d.start) := by
        have a := (contract ep).start (cfg ep)
        rw [start, Option.map_some] at a
        exact Option.some.inj (a.trans view.symm)
      have path := app_path (cfg := cfg) (contract ep) (l.appCall ep id) run (.start _ start)
      simpa [socketOf, Socket.start, dec, enc, same] using path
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
structure Wiring {σ : Type} {d : Driver S} {engine : Side → Engine σ}
    (l : DriverLayers d ipCfg iss cfg engine) where
  represents : S → Queues × (Side → Nat → Buffers) → Prop
  start : represents d.start (emptyQueues, fun _ _ => {})
  step : ∀ {s e t q}, d.call s e t → represents s q → ∃ z, represents t z ∧
    ValidTransfers q.1 (transfers iss (fun ep => l.tcp ep s) (fun ep => l.tcp ep t) e.call) z.1 ∧
    ∀ ep id, codecStep ep id (q.2 ep id) e.call (z.2 ep id)

theorem Wiring.coupled {σ : Type} {d : Driver S} {engine : Side → Engine σ}
    {l : DriverLayers d ipCfg iss cfg engine} (contract : EngineContract engine)
    (wire : Wiring l) (run : Path d.call d.start h last) : Coupled iss cfg h := by
  let view (s : S) (q : Queues × (Side → Nat → Buffers)) : BoundaryState :=
    ⟨q.1, q.2, fun ep => l.tcp ep s, fun ep id => socketOf (engine ep) (l.app ep id s)⟩
  suffices ∀ {s cs t}, Path d.call s cs t → (∀ ep id, (engine ep).Reachable (cfg ep) (l.app ep id s)) →
      ∀ q, wire.represents s q → ∃ z, Path (Joined iss cfg) (view s q) cs (view t z) by
    obtain ⟨z, path⟩ := this run (fun ep id => .start _ (l.appStart ep id)) _ wire.start
    refine ⟨_, _, rfl, fun _ _ => rfl, l.tcpStart, fun ep => ?_, path⟩
    have made := l.appStart ep 0
    have view0 := (contract ep).start (cfg ep)
    rw [made] at view0
    refine ⟨_, view0.symm, fun id => ?_⟩
    have start := l.appStart ep id
    obtain ⟨dec, enc⟩ := (contract ep).contexts (cfg ep) _ start
    have a := (contract ep).start (cfg ep)
    rw [start] at a
    have same := Option.some.inj (a.trans view0.symm)
    simp [view, socketOf, Socket.start, dec, enc, same]
  intro s cs t path
  induction path with
  | nil => intro _ q _; exact ⟨q, .nil⟩
  | @cons s e t rest endState call _ ih =>
    intro reach q rel
    obtain ⟨mid, rel', fifo, codec⟩ := wire.step call rel
    have reach' : ∀ ep id, (engine ep).Reachable (cfg ep) (l.app ep id t) := by
      intro ep id
      have track := l.appCall ep id call
      cases obs : h2Obs ep id e.call with
      | none => simp only [obs] at track; rw [track]; exact reach ep id
      | some c => simp only [obs] at track; exact (engine_move (contract ep) (reach ep id) track).2
    obtain ⟨last, tail⟩ := ih reach' mid rel'
    refine ⟨last, .cons ⟨fifo, fun ep => ⟨?_, fun id => ⟨codec ep id, ?_⟩⟩⟩ tail⟩
    · have step := l.tcpCall ep call
      cases eq : tcpObs ep e.call <;> simpa [eq, view] using step
    · have track := l.appCall ep id call
      cases obs : h2Obs ep id e.call with
      | none => simp only [obs] at track; simp [view, track]
      | some c =>
        simp only [obs] at track
        exact (engine_move (contract ep) (reach ep id) track).1

def RunsControl (d : Driver S) (chosen : List Event) : Prop := ∃ s, Path d.call d.start chosen s

end EndToEnd.Http2
