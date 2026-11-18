import ControlProof
import OrderedComposition

namespace EndToEnd
open Composition Aeneas Aeneas.Std UdpClosed

/-- The untranslated evaluator supplies this interface. A call label is an
observed invocation and result; the persisted read is independent of it. -/
structure Driver (S : Type) where
  start : S
  call : S → TimedCall → S → Prop
  persisted : S → List Record

def Driver.executes (d : Driver S) (h : History) : Prop :=
  ∃ s, Path d.call d.start h.calls s ∧ h.persisted = d.persisted s

/-- One projected call either advances this machine or leaves it alone. -/
def ProjectsCall {S C V E : Type} (call : S → C → S → Prop) (view : S → V)
    (observe : C → Option E) (step : V → E → V → Prop) : Prop :=
  ∀ {s e t}, call s e t → match observe e with
    | none => view t = view s
    | some event => step (view s) event (view t)

theorem project_history {S C V E : Type} {call : S → C → S → Prop} {view : S → V}
    {observe : C → Option E} {step : V → E → V → Prop}
    {s t : S} {h : List C} (contract : ProjectsCall call view observe step) (run : Path call s h t) :
    Path step (view s) (h.filterMap observe) (view t) := by
  induction run with
  | nil => exact .nil
  | @cons s e m rest t called _ ih =>
    have move := contract called
    cases val : observe e with
    | none => simp only [val] at move; simpa [val, move] using ih
    | some x => simp only [val] at move; simpa [val] using Path.cons move ih

abbrev Projects {V E : Type} (d : Driver S) (view : S → V) (observe : TimedCall → Option E)
    (step : V → E → V → Prop) := ProjectsCall d.call view observe step

theorem project_calls {d : Driver S} {V E : Type} {view : S → V}
    {observe : TimedCall → Option E} {step : V → E → V → Prop} (contract : Projects d view observe step)
    (run : Path d.call s h t) : Path step (view s) (h.filterMap observe) (view t) :=
  project_history contract run

def NetCall (s : NetRefines.translated.Machine) (e : NetworkSpec.VisibleEntry)
    (t : NetRefines.translated.Machine) : Prop :=
  ∃ c : NetworkSpec.Call NetRefines.translated, c.action = e.action ∧
    NetworkSpec.invoke NetRefines.translated s c = some (t, e.output)

def IpCall (s : IpSpec.Machine) (e : IpSpec.Message × List IpSpec.Output × List IpSpec.Frame)
    (t : IpSpec.Machine) : Prop :=
  IpSpec.Transition ipConfig s e.1 t ∧ e.2 =
    (t.received.drop s.received.length, t.transmitted.drop s.transmitted.length)

/-- An observed UDP call: the action it takes, what it returned, and, for a
`set_ip` call, the IP law of the new value for the view it gives
(`UdpMachine.Call.Lawful`), which the host owes. -/
def UdpCall (s : UdpRuntime) (e : UdpSpec.Action × UdpSpec.Observation) (t : UdpRuntime) : Prop :=
  UdpMachine.actionsOf bytesOf (callOf e.1) = [e.1] ∧
    UdpMachine.run1 bytesOf ipI asRef s (callOf e.1) = .ok (t, [e.2]) ∧
    (callOf e.1).Lawful ipI

/-- These obligations concern initial values and individual observed calls.
Construction fixes the UDP host, storage, and source. Its call conversions
are checked against the observed Rust actions. -/
structure DriverLayers (d : Driver S) where
  net : S → NetRefines.translated.Machine
  ip : S → IpSpec.Machine
  udp : S → UdpRuntime
  dns : S → DnsEngine.State
  newNet : NetRefines.translated.create medium = some (net d.start)
  newIp : IpSpec.Initial ipConfig (ip d.start)
  newUdp : UdpClosed.start udpConfig [serverAddress] services = some (udp d.start)
  newDns : dns d.start = {}
  netCall : Projects d net networkEvent NetCall
  ipCall : Projects d ip ipEvent IpCall
  udpCall : Projects d udp udpEvent UdpCall
  dnsCall : Projects d dns dnsEvent
    (fun x p y => DnsEngine.Transition DnsEngine.Satisfiable.modelConfig x p.1 p.2 y)

theorem net_path (run : Path NetCall s events t)
    (before : NetworkSpec.Execution NetRefines.translated medium s pre) :
    NetworkSpec.Execution NetRefines.translated medium t (pre ++ events) := by
  induction run generalizing pre with
  | nil => simpa using before
  | @cons s e m rest t step _ ih =>
    obtain ⟨c, ha, call⟩ := step
    obtain ⟨a, o⟩ := e
    cases ha
    cases c <;> simpa only [NetworkSpec.Call.action, List.append_assoc, List.singleton_append] using ih (.call before call)

private theorem ip_path (run : Path IpCall s events t) : IpCalls s events t := by
  induction run with
  | nil => exact .nil _
  | @cons s e m rest t step _ ih =>
    obtain ⟨a, os, frames⟩ := e
    rcases step with ⟨move, eq⟩
    cases eq
    exact .cons move ih

private theorem udp_path (run : Path UdpCall s events t) :
    UdpMachine.run bytesOf ipI asRef s ((events.map Prod.fst).map callOf) =
      .ok (t, events.map Prod.snd) ∧
    (((events.map Prod.fst).map callOf).flatMap (UdpMachine.actionsOf bytesOf)) =
      events.map Prod.fst ∧
    ∀ c ∈ (events.map Prod.fst).map callOf, c.Lawful ipI := by
  induction run with
  | nil => exact ⟨rfl, rfl, fun _ hc => by cases hc⟩
  | cons one _ ih =>
    refine ⟨by simp [UdpMachine.run, one.2.1, -List.map_map, ih.1],
      by simp [one.1, -List.map_map, ih.2.1], fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | later
    · exact one.2.2
    · exact ih.2.2 c later

private theorem dns_path (run : Path (fun x (p : DnsEngine.Input × Option DnsEngine.Output) y =>
    DnsEngine.Transition DnsEngine.Satisfiable.modelConfig x p.1 p.2 y) s events t) :
    DnsEngine.Interface.Run DnsEngine.Satisfiable.modelConfig s (events.map Prod.fst)
      (events.map Prod.snd) t := by
  induction run with
  | nil => exact .nil _
  | cons one _ ih => exact .cons _ _ _ _ _ _ _ one ih

theorem DriverLayers.conforms {d : Driver S} (layers : DriverLayers d) (exec : d.executes h) :
    Conforms h := by
  obtain ⟨s, run, _⟩ := exec
  obtain ⟨calls, actions, lawful⟩ := udp_path (project_calls layers.udpCall run)
  have good := (start_inv udpConfig [serverAddress] services _ layers.newUdp).2.2.2
  obtain ⟨_, _, a, eq, _, meaning⟩ := UdpMachine.machine_refines bytesOf ipI asRef asRef_law
    _ _ _ good.rel good.law lawful
  rw [calls] at eq
  simp only [Result.ok.injEq, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  rw [actions] at meaning
  exact ⟨⟨_, _, layers.newUdp, calls⟩,
    ⟨_, by simpa only [networkCalls, List.nil_append] using net_path (project_calls layers.netCall run) (.initial layers.newNet)⟩,
    ⟨_, _, layers.newIp, ip_path (project_calls layers.ipCall run)⟩, ⟨a, meaning⟩,
    ⟨_, layers.newDns ▸ dns_path (project_calls layers.dnsCall run)⟩⟩

structure RecorderContract (d : Driver S) : Prop where
  start : d.persisted d.start = []
  append : ∀ {s e t}, d.call s e t → d.persisted t = d.persisted s ++ capture e

theorem persisted_path {S C R : Type} {call : S → C → S → Prop}
    {persisted : S → List R} {capture : C → List R}
    {s t : S} {events : List C} (append : ∀ {s e t}, call s e t → persisted t = persisted s ++ capture e)
    (run : Path call s events t) : persisted t = persisted s ++ events.flatMap capture := by
  induction run with
  | nil => simp
  | cons called _ ih => simp [ih, append called, List.append_assoc]

theorem RecorderContract.path {d : Driver S} (recorder : RecorderContract d)
    (run : Path d.call s events t) : d.persisted t = d.persisted s ++ events.flatMap capture :=
  persisted_path (@recorder.append) run

theorem RecorderContract.log {d : Driver S} (recorder : RecorderContract d) (exec : d.executes h) :
    h.persisted = h.calls.flatMap capture := by
  obtain ⟨last, run, eq⟩ := exec
  simpa [eq, recorder.start] using recorder.path run

/-- The evaluator owns the capture point before admission. An ingress batch
can always be recorded there, even when protocol work must be deferred. -/
def CanCapture (d : Driver S) : Prop :=
  ∀ s (batch : List Bytes), ∃ t now, d.call s ⟨now, .ingress batch⟩ t

theorem admits_ingress {d : Driver S} (edge : CanCapture d) : AdmitsIngress d.executes := by
  intro offers
  suffices ∀ s, ∃ tail last, Path d.call s tail last ∧
      tail.filterMap (fun e => match e.call with | .ingress bs => some bs | _ => none) = offers by
    obtain ⟨tail, last, run, eq⟩ := this d.start
    exact ⟨⟨tail, d.persisted last⟩, ⟨last, run, rfl⟩, eq⟩
  induction offers with
  | nil => intro s; exact ⟨[], s, .nil, rfl⟩
  | cons b bs ih =>
    intro s
    obtain ⟨t, now, called⟩ := edge s b
    obtain ⟨tail, last, run, eq⟩ := ih t
    exact ⟨_ :: tail, last, .cons called run, congrArg (List.cons b) eq⟩

#print axioms DriverLayers.conforms
#print axioms RecorderContract.log
end EndToEnd
