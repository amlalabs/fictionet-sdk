import HttpWiring

namespace EndToEnd.Http
open Composition

structure ClockView where
  last : Nat := 0
  tick : Side → Nat → Nat := fun _ _ => 0

def ClockView.after (v : ClockView) (e : Event) : ClockView :=
  ⟨e.time, fun ep id => match e.call with
    | .http side n (.tick _) _ => if side = ep ∧ n = id then e.time else v.tick ep id
    | _ => v.tick ep id⟩

def ClockView.permits (v : ClockView) (e : Event) : Prop :=
  v.last ≤ e.time ∧ e.time < NetworkSpec.Limit ∧ match e.call with
  | .network ⟨.step now _ _, _⟩ | .ip _ (.tick now) _ _ => now = e.time
  | .tcp _ (.step before after) => before.now ≤ after.now ∧ after.now ≤ e.time ∧
      (before.now ≠ after.now → after.now = e.time)
  | .http ep id (.tick elapsed) _ => v.tick ep id + elapsed = e.time
  | _ => True

def Timely (v : ClockView) : List Event → Prop
  | [] => True
  | e :: rest => v.permits e ∧ Timely (v.after e) rest

structure ClockContract (d : Driver S) where
  view : S → ClockView
  start : view d.start = {}
  stamp : ∀ {s e t}, d.call s e t → (view s).permits e ∧ view t = (view s).after e

theorem ClockContract.path {d : Driver S} (c : ClockContract d) (p : Path d.call s h t) :
    Timely (c.view s) h := by
  induction p with
  | nil => trivial
  | cons called _ ih =>
    obtain ⟨permitted,next⟩ := c.stamp called
    exact ⟨permitted, next ▸ ih⟩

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

variable {ipCfg : Side → IpSpec.Config}

/-- The evaluator relates real queues to pending frames, retained IP deliveries,
    encoded writes, sockets and decoder positions. A contract step acts on the
    actual TCP and HTTP states supplied by the layer refinements. -/
structure Wiring {d : Driver S} (l : DriverLayers d ipCfg iss httpCfg facts)
    (codec : Side → Http1Spec.Interface.DecoderConfig) where
  sendFacts : Side → HttpSpec.Interface.SendFacts
  codecLaw : ∀ ep, Http1Spec.Interface.CodecObligations Http1Spec.Ref.refDec (codec ep)
    (ep == .server) Http1Spec.Ref.refEnc
  represents : S → Buffers → Prop
  start : represents d.start {}
  step : ∀ {s e t b}, d.call s e t → represents s b → ∃ z, represents t z ∧
    Boundaries iss codec httpCfg facts sendFacts
      ⟨b, fun ep => l.tcp ep s, fun ep id => l.http ep id s⟩ e
      ⟨z, fun ep => l.tcp ep t, fun ep id => l.http ep id t⟩

theorem Wiring.coupled {d : Driver S} {l : DriverLayers d ipCfg iss httpCfg facts}
    (wire : Wiring l codec) (run : Path d.call d.start h last) : Coupled iss codec httpCfg facts h := by
  let view (s : S) (b : Buffers) : BoundaryState := ⟨b, fun ep => l.tcp ep s, fun ep id => l.http ep id s⟩
  refine ⟨wire.codecLaw, wire.sendFacts, view d.start {}, ?_⟩
  suffices ∀ {s cs t}, Path d.call s cs t → ∀ b, wire.represents s b → ∃ z, Path
      (Joined iss codec httpCfg facts wire.sendFacts)
      (view s b) cs (view t z) by
    obtain ⟨z, path⟩ := this run {} wire.start
    exact ⟨view last z, rfl, l.tcpStart, l.httpStart, path⟩
  intro s cs t path
  induction path with
  | nil => intro b _; exact ⟨b,.nil⟩
  | @cons s e t rest endState call _ ih =>
    intro b rel
    obtain ⟨mid, all, localStep⟩ := wire.step call rel
    obtain ⟨last, tail⟩ := ih mid all
    refine ⟨last, .cons ⟨localStep, ?_⟩ tail⟩
    intro ep
    constructor
    · have step := l.tcpCall ep call
      cases eq : tcpObs ep e.call <;> simpa [eq,view] using step
    · intro id
      have step := l.httpCall ep id call
      cases eq : httpObs ep id e.call with
      | none => simpa [eq,view] using step
      | some p => cases p; simpa [eq,view] using step

def RunsControl (d : Driver S) (chosen : List Event) : Prop := ∃ s, Path d.call d.start chosen s

def HttpEndToEnd (executes : List Event → List Entry → Prop) (outside : Nat → Prop)
    (ipCfg : Side → IpSpec.Config) (iss : Side → TcpSpec.IssSource)
    (httpCfg : Side → HttpSpec.Config) (facts : Side → HttpSpec.ApplicationFacts)
    (codec : Side → Http1Spec.Interface.DecoderConfig) : Prop :=
  (∀ offers : List (List Bytes), ∃ h log, executes h log ∧ project h ingressObs = offers) ∧
  (∀ h log, executes h log → Timely {} h ∧ (h.map Event.time).Pairwise (· ≤ ·) ∧
    (∀ ep, EndpointRun ep (ipCfg ep) (iss ep) (httpCfg ep) (facts ep) h) ∧ StreamRun h ∧
    (∃ m, NetworkSpec.Execution NetRefines.translated medium m (networkCalls (edgeHistory h))) ∧
    Coupled iss codec httpCfg facts h ∧ log = h.flatMap capture ∧
    (Attachment outside (edgeHistory h) → NoEgress (edgeHistory h))) ∧
  ∃ h log, executes h log ∧ Controls codec h ∧ log = h.flatMap capture

/-- Finite-prefix release. The scheduler binds the chosen transcript to a real
    run. Its control behavior is verified separately, independently of scheduling. -/
theorem http_end_to_end (d : Driver S) (outside : Nat → Prop)
    (layers : DriverLayers d ipCfg iss httpCfg facts) (edge : CanCapture d)
    (clock : ClockContract d) (recorder : RecorderContract d) (wire : Wiring layers codec)
    (scheduled : RunsControl d chosen) (control : Controls codec chosen) :
    HttpEndToEnd d.executes outside ipCfg iss httpCfg facts codec := by
  refine ⟨admits_ingress edge, ?_, ?_⟩
  · rintro h log ⟨last, run, rfl⟩
    obtain ⟨endpoints, stream, net⟩ := layers.paths run
    have timely : Timely {} h := clock.start ▸ clock.path run
    exact ⟨timely, timely.ordered.1, endpoints, stream, net, wire.coupled run, recorder.log run,
      no_egress net⟩
  · obtain ⟨s,run⟩ := scheduled
    exact ⟨chosen, d.persisted s, ⟨s,run,rfl⟩, control, recorder.log run⟩

#print axioms http_end_to_end

end EndToEnd.Http
