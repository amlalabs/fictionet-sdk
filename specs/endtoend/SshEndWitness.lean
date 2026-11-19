import SshEndControl
import HttpWitness

/-! # The control run's layer paths

Every layer's path on the control history: the link, IPv4 and owned-stream
machines replayed call by call; TCP from the trace's checked host steps;
the SSH server from the control engine's calls and its obligations; the
routed medium from the translated network implementation.

The replays, the medium's evaluation, the clock and the log are tested
together (`layersOk`), so the kernel evaluates the run once for all of
them. -/

namespace EndToEnd.SecureShell.Control
open Http.Transport Composition
open Http (Side TcpCall TcpCalled)
open Http.Control (Checked replay replay_path checkLink)
open SshSpec.Interface SshSpec.Satisfiable

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

noncomputable section

/-- The adapter profile of the example engine: its primitives, strict
identification lines, and its own and assumed peer limits. -/
def profile : Profile := ⟨Session.prims, identMode, ownLimits, Ssh.defaultPeerLimits⟩

theorem tcpView_lower (ep : Side) : tcpView ep = lowerObs (Http.tcpObs ep) := by
  funext c
  cases c <;> rfl

def checkStream : Checked (fun s (p : ByteStream.Service.Input × ByteStream.Service.Output) t =>
    ByteStream.Service.call streamCfg s p.1 = (p.2,t)) := fun s (i,o) =>
  let next := ByteStream.Service.call streamCfg s i
  if eq : next.1 = o then some ⟨next.2, Prod.ext eq rfl⟩ else none

def identifier : Http.Call → Option Nat
  | .stream _ id .. => some id
  | _ => none

def netFits : NetworkSpec.Action → Bool
  | .step t _ bs => t < NetworkSpec.Limit && bs.all (fun b => b.length < 2^32)
  | _ => true

instance (v : ClockView) (e : Event) : Decidable (v.permits e) := by
  unfold ClockView.permits
  split <;> infer_instance

def checkTime (v : ClockView) : List Event → Bool
  | [] => true
  | e :: rest => decide (v.permits e) && checkTime (v.after e) rest

theorem checkTime_sound {h : List Event} {v : ClockView} (ok : checkTime v h = true) :
    Timely v h := by
  induction h generalizing v with
  | nil => trivial
  | cons e rest ih =>
    have both := Bool.and_eq_true_iff.mp ok
    exact ⟨of_decide_eq_true both.1, ih both.2⟩

def netActions (h : List Event) : List NetworkSpec.Action :=
  (project h (lowerObs Http.netObs)).map NetworkSpec.VisibleEntry.action

/-- Every test of the run's layers at once. -/
def layersOk (h : List Event) (recs : List Entry) : Bool :=
  let low := lowered h
  (replay (checkIp .agent) IpSpec.RfcExamples.start (Http.project low (Http.ipObs .agent))).isSome &&
  (replay (checkIp .server) IpSpec.RfcExamples.start (Http.project low (Http.ipObs .server))).isSome &&
  (replay checkLink (linkStart .agent) (Http.project low (Http.linkObs .agent))).isSome &&
  (replay checkLink (linkStart .server) (Http.project low (Http.linkObs .server))).isSome &&
  (Http.project low identifier).all (· ≤ 1) &&
  (replay checkStream {} (Http.project low (Http.streamObs .agent 0))).isSome &&
  (replay checkStream {} (Http.project low (Http.streamObs .agent 1))).isSome &&
  (replay checkStream {} (Http.project low (Http.streamObs .server 0))).isSome &&
  (replay checkStream {} (Http.project low (Http.streamObs .server 1))).isSome &&
  (netActions h).all netFits &&
  decide ((evaluateCalls (NetworkSpec.initial medium) (netActions h)).map NetworkSpec.Entry.erase =
    project h (lowerObs Http.netObs)) &&
  checkTime {} h &&
  decide (recs = h.flatMap capture)

theorem all_ok : expectedRun.map (fun r => layersOk r.2.calls r.2.persisted) = some true := by
  decide +kernel

theorem finished : expectedRun.isSome = true := by
  have := all_ok
  revert this
  cases expectedRun <;> simp

def run := expectedRun.get finished
def history := run.2.calls
def records := run.2.persisted

theorem run_eq : expectedRun = some run := (Option.some_get finished).symm

theorem layers_ok : layersOk history records = true := by
  have h : Option.map (fun r => layersOk r.2.calls r.2.persisted) (some run) = some true :=
    run_eq ▸ all_ok
  exact Option.some.inj h

private theorem ok_list :
    let low := lowered history
    (replay (checkIp .agent) IpSpec.RfcExamples.start (Http.project low (Http.ipObs .agent))).isSome = true ∧
    (replay (checkIp .server) IpSpec.RfcExamples.start (Http.project low (Http.ipObs .server))).isSome = true ∧
    (replay checkLink (linkStart .agent) (Http.project low (Http.linkObs .agent))).isSome = true ∧
    (replay checkLink (linkStart .server) (Http.project low (Http.linkObs .server))).isSome = true ∧
    (Http.project low identifier).all (· ≤ 1) = true ∧
    (replay checkStream {} (Http.project low (Http.streamObs .agent 0))).isSome = true ∧
    (replay checkStream {} (Http.project low (Http.streamObs .agent 1))).isSome = true ∧
    (replay checkStream {} (Http.project low (Http.streamObs .server 0))).isSome = true ∧
    (replay checkStream {} (Http.project low (Http.streamObs .server 1))).isSome = true ∧
    (netActions history).all netFits = true ∧
    (evaluateCalls (NetworkSpec.initial medium) (netActions history)).map NetworkSpec.Entry.erase =
      project history (lowerObs Http.netObs) ∧
    checkTime {} history = true ∧ records = history.flatMap capture := by
  have h := layers_ok
  simp only [layersOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, i⟩, j⟩, k⟩, l⟩, m⟩, n⟩ := h
  exact ⟨a, b, c, d, e, f, g, i, j, k, l, m, n⟩

/-! ## Lower layers -/

private theorem ipPath (ep : Side) : ∃ t, Path (Http.Transport.IpMove ep) IpSpec.RfcExamples.start
    (Http.project (lowered history) (Http.ipObs ep)) t := by
  apply replay_path (checkIp ep)
  cases ep
  · exact ok_list.1
  · exact ok_list.2.1

private theorem linkPath (ep : Side) :
    ∃ t, Path (fun s (p : LinkEngineSpec.Action × Option LinkEngineSpec.Output) t =>
      LinkEngineSpec.Transition s p.1 p.2 t) (linkStart ep) (Http.project (lowered history) (Http.linkObs ep)) t := by
  apply replay_path checkLink
  cases ep
  · exact ok_list.2.2.1
  · exact ok_list.2.2.2.1

private theorem ids : (Http.project (lowered history) identifier).all (· ≤ 1) = true :=
  ok_list.2.2.2.2.1

private theorem otherIds {id : Nat} (past : 1 < id) {f : Http.Call → Option α}
    (needs : ∀ c, (f c).isSome → identifier c = some id) : Http.project (lowered history) f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x mem
  obtain ⟨e,he,out⟩ := List.mem_filterMap.mp mem
  have used : (f e.call).isSome := by change f e.call = some x at out; simp [out]
  have listed : id ∈ Http.project (lowered history) identifier :=
    List.mem_filterMap.mpr ⟨e, he, needs e.call used⟩
  have small := List.all_eq_true.mp ids id listed
  simp only [decide_eq_true_eq] at small
  omega

theorem streamPath : StreamRun history := by
  intro ep id
  suffices ∃ t, Path (fun x (p : ByteStream.Service.Input × ByteStream.Service.Output) y =>
      ByteStream.Service.call streamCfg x p.1 = (p.2, y)) {}
      (Http.project (lowered history) (Http.streamObs ep id)) t by
    obtain ⟨t, run⟩ := this
    exact ⟨streamCfg, t, by unfold ByteStream.Ownership.Limits.Valid; decide,
      by unfold ByteStream.Ownership.Limits.Valid; decide, run⟩
  apply replay_path checkStream
  match id with
  | 0 => cases ep
         · exact ok_list.2.2.2.2.2.1
         · exact ok_list.2.2.2.2.2.2.2.1
  | 1 => cases ep
         · exact ok_list.2.2.2.2.2.2.1
         · exact ok_list.2.2.2.2.2.2.2.2.1
  | n+2 =>
    rw [otherIds (id := n+2) (by omega)]
    · rfl
    · intro c found
      cases c <;> simp [Http.streamObs, identifier] at found ⊢
      exact found.2

theorem endpoints (ep : Side) : EndpointRun ep (Http.ipCfg ep) (iss ep) history := by
  obtain ⟨l, link⟩ := linkPath ep
  obtain ⟨i, ip⟩ := ipPath ep
  refine ⟨⟨_, l, link_initial ep, link⟩, ⟨_, i, ip_initial ep, ip⟩,
    ⟨host ep, run.2.hosts ep, ⟨rfl,rfl,rfl,rfl,rfl,source_sound ep,.inl rfl⟩, ?_⟩⟩
  rw [← project_lowered, ← tcpView_lower]
  exact run.2.valid ep

/-! ## The SSH server -/

/-- The control engine's calls on every connection are spec moves from the
configuration's initial state. -/
theorem server : ServerRun profile config history := fun id =>
  ⟨_, engine_start_path config_valid ctl_obligations (run.2.engines id)⟩

/-! ## The medium -/

theorem routed : ∃ m, NetworkSpec.Execution NetRefines.translated medium m
    (networkCalls (edgeHistory history)) := by
  let events := project history (lowerObs Http.netObs)
  let acts := netActions history
  have fits : acts.all netFits = true := ok_list.2.2.2.2.2.2.2.2.2.1
  have run := translated_calls acts (by
    intro t p bs member
    have bound := List.all_eq_true.mp fits _ member
    simpa [netFits, List.all_eq_true] using bound)
  rw [edge_projections]
  have eq : (evaluateCalls (NetworkSpec.initial medium) acts).map NetworkSpec.Entry.erase = events :=
    ok_list.2.2.2.2.2.2.2.2.2.2.1
  change ∃ m, NetworkSpec.Execution NetRefines.translated medium m events
  rw [← eq]
  exact run

/-! ## Time and the log -/

theorem clocked : Timely {} history := checkTime_sound ok_list.2.2.2.2.2.2.2.2.2.2.2.1

theorem exact_log : records = history.flatMap capture := ok_list.2.2.2.2.2.2.2.2.2.2.2.2

end

end EndToEnd.SecureShell.Control
