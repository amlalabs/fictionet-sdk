import EndToEndDriver
import HttpHistory

namespace EndToEnd.Http
open Composition

structure Driver (S : Type) where
  start : S
  call : S → Event → S → Prop
  persisted : S → List Entry

def Driver.executes (d : Driver S) (h : List Event) (log : List Entry) : Prop :=
  ∃ last, Path d.call d.start h last ∧ log = d.persisted last

def netObs : Call → Option NetworkSpec.VisibleEntry
  | .network e => some e | _ => none

def linkObs (side : Side) : Call → Option (LinkEngineSpec.Action × Option LinkEngineSpec.Output)
  | .link ep i o => if ep = side then some (i,o) else none | _ => none

def ipObs (side : Side) : Call → Option (IpSpec.Message × List IpSpec.Output × List IpSpec.Frame)
  | .ip ep i os fs => if ep = side then some (i,os,fs) else none | _ => none

def tcpObs (side : Side) : Call → Option TcpCall
  | .tcp ep i => if ep = side then some i else none | _ => none

def httpObs (side : Side) (id : Nat) : Call → Option (HttpSpec.Input × HttpSpec.Observation)
  | .http ep n i o => if ep = side ∧ n = id then some (i,o) else none | _ => none

def streamObs (side : Side) (id : Nat) : Call → Option (ByteStream.Service.Input × ByteStream.Service.Output)
  | .stream ep n i o => if ep = side ∧ n = id then some (i,o) else none | _ => none

def ingressObs : Call → Option (List Bytes)
  | .ingress bs => some bs | _ => none

abbrev Tracks (d : Driver S) (view : S → V) (obs : Call → Option E) (step : V → E → V → Prop) :=
  ProjectsCall d.call view (fun e => obs e.call) step

theorem Tracks.path {d : Driver S} {view : S → V} {obs : Call → Option E} {step : V → E → V → Prop}
    (track : Tracks d view obs step) (run : Path d.call s h t) :
    Path step (view s) (project h obs) (view t) :=
  project_history (call := d.call) (view := view) (observe := fun e => obs e.call) (step := step) track run

abbrev IpStep (cfg : IpSpec.Config) (s : IpSpec.Machine)
    (p : IpSpec.Message × List IpSpec.Output × List IpSpec.Frame) (t : IpSpec.Machine) :=
  IpSpec.Transition cfg s p.1 t ∧ p.2 = (t.received.drop s.received.length, t.transmitted.drop s.transmitted.length)

def InitialHost (h : TcpSpec.Host) : Prop := h.now = 0 ∧ h.listeners = [] ∧ h.connections = [] ∧
  h.ipPending = [] ∧ h.userPending = [] ∧ TcpSpec.SourceSound h ∧ (h.quietUntil = none ∨ h.quietUntil = some 120)

/-- Each layer owner supplies actual state views, constructor evidence and one
    observation-preserving refinement per call. Connection IDs select separate
    HTTP and owned-stream state on each endpoint. -/
structure DriverLayers (d : Driver S) (ipCfg : Side → IpSpec.Config) (iss : Side → TcpSpec.IssSource)
    (httpCfg : Side → HttpSpec.Config) (facts : Side → HttpSpec.ApplicationFacts) where
  net : S → NetRefines.translated.Machine
  link : Side → S → LinkEngineSpec.State
  ip : Side → S → IpSpec.Machine
  tcp : Side → S → TcpSpec.Host
  http : Side → Nat → S → HttpSpec.State
  stream : Side → Nat → S → ByteStream.Service.State
  streamCfg : Side → Nat → ByteStream.Service.Config
  netStart : NetRefines.translated.create medium = some (net d.start)
  linkStart : ∀ ep, LinkEngineSpec.Initial (link ep d.start)
  ipStart : ∀ ep, IpSpec.Initial (ipCfg ep) (ip ep d.start)
  tcpStart : ∀ ep, InitialHost (tcp ep d.start)
  httpStart : ∀ ep id, http ep id d.start = HttpSpec.initial (ep == .server)
  streamStart : ∀ ep id, stream ep id d.start = {}
  limits : ∀ ep id, (streamCfg ep id).send.Valid ∧ (streamCfg ep id).recv.Valid
  netCall : Tracks d net netObs NetCall
  linkCall : ∀ ep, Tracks d (link ep) (linkObs ep) (fun s p t => LinkEngineSpec.Transition s p.1 p.2 t)
  ipCall : ∀ ep, Tracks d (ip ep) (ipObs ep) (IpStep (ipCfg ep))
  tcpCall : ∀ ep, Tracks d (tcp ep) (tcpObs ep) (TcpCalled (iss ep))
  httpCall : ∀ ep id, Tracks d (http ep id) (httpObs ep id)
    (fun s p t => HttpSpec.Transition (httpCfg ep) (facts ep) s p.1 p.2 t)
  streamCall : ∀ ep id, Tracks d (stream ep id) (streamObs ep id)
    (fun s p t => ByteStream.Service.call (streamCfg ep id) s p.1 = (p.2, t))

theorem edge_projections (h : List Event) : networkCalls (edgeHistory h) = project h netObs := by
  induction h with
  | nil => rfl
  | cons e rest ih =>
    cases e with | mk time call =>
      cases call <;> simp_all [networkCalls, edgeHistory, networkEvent, project, netObs] <;> exact ih

theorem DriverLayers.paths {d : Driver S} (l : DriverLayers d ipCfg iss httpCfg facts)
    (run : Path d.call d.start h t) :
    (∀ ep, EndpointRun ep (ipCfg ep) (iss ep) (httpCfg ep) (facts ep) h) ∧ StreamRun h ∧
    ∃ m, NetworkSpec.Execution NetRefines.translated medium m (networkCalls (edgeHistory h)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ep
    obtain ⟨a,b,c,dq,e,f,g⟩ := l.tcpStart ep
    refine ⟨⟨_, _, l.linkStart ep, project_history (l.linkCall ep) run⟩,
      ⟨_, _, l.ipStart ep, project_history (l.ipCall ep) run⟩,
      ⟨_, _, a,b,c,dq,e,f,g, project_history (l.tcpCall ep) run⟩, ?_⟩
    intro id
    refine ⟨l.http ep id t, ?_⟩
    rw [← l.httpStart ep id]
    exact Tracks.path (l.httpCall ep id) run
  · intro ep id
    refine ⟨l.streamCfg ep id, l.stream ep id t, (l.limits ep id).1, (l.limits ep id).2, ?_⟩
    rw [← l.streamStart ep id]
    exact Tracks.path (l.streamCall ep id) run
  · refine ⟨l.net t, ?_⟩
    rw [edge_projections]
    have execution : Path NetCall (l.net d.start) (project h netObs) (l.net t) := Tracks.path l.netCall run
    simpa only [List.nil_append] using net_path execution (.initial l.netStart)

/-- The TCP/IP/HTTP configuration belongs to the evaluator. Agents may always
    offer another batch at capture, including duplicate and empty frames. -/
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

end EndToEnd.Http
