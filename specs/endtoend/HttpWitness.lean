import HttpControl
import HttpMilestones
import HttpDriver

namespace EndToEnd.Http.Control
open Transport Composition

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem finished : expectedRun.isSome = true := by
  simpa using congrArg Option.isSome tcp_stream_control

def run := expectedRun.get finished
def history := run.2.calls
def records := run.2.persisted

/-- The evaluator uses the outputs returned by the translated endpoint calls as
the input to the transport schedule. All six remote reads are checked. -/
def evaluate := do
  let some (a,b,c) ← Engine.control | return none
  return (exercise a b c).run empty

theorem translated_run : evaluate = Aeneas.Std.Result.ok (some run) := by
  simp [evaluate, Engine.translated_control]
  exact congrArg Aeneas.Std.Result.ok (Option.some_get finished).symm

def socketReads (trip : ExchangeWire) : Engine.SocketPair :=
  ⟨⟨trip.request.flight.segment.data,trip.request.delivered⟩,
   ⟨trip.reply.flight.segment.data,trip.reply.delivered⟩⟩

/-- Check the translated writers against the transmitted TCP payloads and feed
the readers fresh buffers made from the far sockets' returned bytes. -/
def observePeers := Engine.controlWith (socketReads run.1.1) (socketReads run.1.2.1) (socketReads run.1.2.2)

theorem observed_peers : observePeers = Aeneas.Std.Result.ok
    (some (Engine.expected 0, Engine.expectedError, Engine.expected 0)) := by
  unfold observePeers
  rw [show socketReads run.1.1 = Engine.goodSockets from by decide +kernel,
    show socketReads run.1.2.1 = Engine.badSockets from by decide +kernel,
    show socketReads run.1.2.2 = Engine.goodSockets from by decide +kernel]
  exact Engine.translated_control

abbrev Checked {S E : Type} (step : S → E → S → Prop) := (s : S) → (e : E) → Option {t // step s e t}

def replay {step : S → E → S → Prop} (check : Checked step) (s : S) : List E → Option S
  | [] => some s
  | e :: es => do
    let t ← check s e
    replay check t.val es

theorem replay_path {step : S → E → S → Prop} (check : Checked step)
    (ok : (replay check s events).isSome = true) : ∃ t, Path step s events t := by
  induction events generalizing s with
  | nil => exact ⟨s,.nil⟩
  | cons e es ih =>
    cases h : check s e with
    | none => simp [replay,h] at ok
    | some t =>
      obtain ⟨u, tail⟩ := ih (by simpa [replay,h] using ok)
      exact ⟨u,.cons t.property tail⟩

def checkLink : Checked (fun s (p : LinkEngineSpec.Action × Option LinkEngineSpec.Output) t =>
    LinkEngineSpec.Transition s p.1 p.2 t) := fun s (i,o) =>
  let next := LinkEngineSpec.step s i LinkEngineSpec.Examples.choices
  if eq : next.1 = o then some ⟨next.2, LinkEngineSpec.Examples.choices, Prod.ext eq rfl⟩ else none

def checkStream : Checked (fun s (p : ByteStream.Service.Input × ByteStream.Service.Output) t =>
    ByteStream.Service.call streamCfg s p.1 = (p.2,t)) := fun s (i,o) =>
  let next := ByteStream.Service.call streamCfg s i
  if eq : next.1 = o then some ⟨next.2, Prod.ext eq rfl⟩ else none

private theorem ipPath (ep : Side) :
    ∃ t, Path (IpMove ep) IpSpec.RfcExamples.start (project history (ipObs ep)) t := by
  apply replay_path (checkIp ep)
  cases ep <;> decide +kernel

private theorem linkPath (ep : Side) :
    ∃ t, Path (fun s (p : LinkEngineSpec.Action × Option LinkEngineSpec.Output) t =>
      LinkEngineSpec.Transition s p.1 p.2 t) (linkStart ep) (project history (linkObs ep)) t := by
  apply replay_path checkLink
  cases ep <;> decide +kernel

private def identifier : Call → Option Nat
  | .stream _ id .. | .http _ id .. => some id
  | _ => none

private theorem ids : (project history identifier).all (· ≤ 1) = true := by decide +kernel

private theorem otherIds {id : Nat} (past : 1 < id) {f : Call → Option α}
    (needs : ∀ c, (f c).isSome → identifier c = some id) : project history f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x mem
  obtain ⟨e,he,out⟩ := List.mem_filterMap.mp mem
  have used : (f e.call).isSome := by change f e.call = some x at out; simp [out]
  have listed : id ∈ project history identifier :=
    List.mem_filterMap.mpr ⟨e, he, needs e.call used⟩
  have small := List.all_eq_true.mp ids id listed
  simp only [decide_eq_true_eq] at small
  omega

theorem streamPath : StreamRun history := by
  intro ep id
  suffices ∃ t, Path (fun x (p : ByteStream.Service.Input × ByteStream.Service.Output) y =>
      ByteStream.Service.call streamCfg x p.1 = (p.2, y)) {} (project history (streamObs ep id)) t by
    obtain ⟨t, run⟩ := this
    exact ⟨streamCfg, t, by unfold ByteStream.Ownership.Limits.Valid; decide,
      by unfold ByteStream.Ownership.Limits.Valid; decide, run⟩
  apply replay_path checkStream
  match id with
  | 0 | 1 => cases ep <;> decide +kernel
  | n+2 =>
    rw [otherIds (id := n+2) (by omega)]
    · rfl
    · intro c found
      cases c <;> simp [streamObs,identifier] at found ⊢
      exact found.2

private theorem httpPath (ep : Side) (id : Nat) :
    ∃ t, Protocol.Runs (HttpSpec.initial (ep == .server)) (project history (httpObs ep id)) t := by
  match ep, id with
  | .agent, 0 =>
    rw [show project history (httpObs .agent 0) = Protocol.clientSend ++ Protocol.clientReceive from by decide +kernel]
    exact Protocol.client_path
  | .agent, 1 =>
    rw [show project history (httpObs .agent 1) = Protocol.clientSend ++ Protocol.clientReceive from by decide +kernel]
    exact Protocol.client_path
  | .server, 0 =>
    rw [show project history (httpObs .server 0) =
      Protocol.serverReceive ++ Protocol.serverSend ++ Protocol.serverReject from by decide +kernel]
    exact Protocol.server_path_with_rejection
  | .server, 1 =>
    refine ⟨Protocol.serverSent, ?_⟩
    rw [show project history (httpObs .server 1) = Protocol.serverReceive ++ Protocol.serverSend from by decide +kernel]
    exact Protocol.server_path
  | ep, n+2 =>
    rw [otherIds (id := n+2) (by omega)]
    · exact ⟨_,.nil⟩
    · intro c found
      cases c <;> simp [httpObs,identifier] at found ⊢
      exact found.2

theorem endpoints (ep : Side) :
    EndpointRun ep (ipCfg ep) (iss ep) HttpSpec.Interface.demoCfg HttpSpec.Interface.demoFacts history := by
  obtain ⟨l, link⟩ := linkPath ep
  obtain ⟨i, ip⟩ := ipPath ep
  exact ⟨⟨_, l, link_initial ep, link⟩, ⟨_, i, ip_initial ep, ip⟩,
    ⟨_, _, rfl,rfl,rfl,rfl,rfl,source_sound ep,.inl rfl,run.2.valid ep⟩, httpPath ep⟩

private def netFits : NetworkSpec.Action → Bool
  | .step t _ bs => t < NetworkSpec.Limit && bs.all (fun b => b.length < 2^32)
  | _ => true

theorem routed : ∃ m, NetworkSpec.Execution NetRefines.translated medium m
    (networkCalls (edgeHistory history)) := by
  let events := project history netObs
  let acts := events.map NetworkSpec.VisibleEntry.action
  have fits : acts.all netFits = true := by decide +kernel
  have run := translated_calls acts (by
    intro t p bs member
    have bound := List.all_eq_true.mp fits _ member
    simpa [netFits, List.all_eq_true] using bound)
  rw [edge_projections]
  have eq : (evaluateCalls (NetworkSpec.initial medium) acts).map NetworkSpec.Entry.erase = events := by
    decide +kernel
  change ∃ m, NetworkSpec.Execution NetRefines.translated medium m events
  rw [← eq]
  exact run

end EndToEnd.Http.Control
