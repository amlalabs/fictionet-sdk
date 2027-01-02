import UdpLayer.Top.Form.Retained

/-! # The sizes in force after a run

A socket has queues of the octets last asked for: by its last `Udp::refit` that was done, or at the start. That is read
from the events alone (`octetsNow`), and `rfc/udp` judges by just these (`octets_of_run`). -/

open Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

/-- The octets of each socket's queues after one more event. -/
def octetsAfter (octets : List Nat) : RetainedUdpEvent → List Nat
  | .configured .grow => octets ++ [0]
  | .configured (.refit slot asked true) => octets.set slot asked.octets
  | _ => octets

/-- The octets of each socket's queues after `run`, which began with the sockets `start`. -/
def octetsNow (start : Sockets) (run : List RetainedUdpEvent) : List Nat := run.foldl octetsAfter (start.map (·.octets))

private theorem sizes_of_bind (sockets : Sockets) (slot : Nat) (port : ReceivePort) :
    (sockets.bind slot port).map (·.toQueueSize) = sockets.map (·.toQueueSize) :=
  List.ext_getElem? fun i => by grind [Sockets.bind]

private theorem octets_of_refit (sockets : Sockets) (slot : Nat) (size : QueueSize) :
    (sockets.refit slot size).map (·.octets) = (sockets.map (·.octets)).set slot size.octets :=
  List.ext_getElem? fun i => by grind [Sockets.refit]

/-- An event of the layer as it was built keeps the sizes. -/
theorem sizes_of_base {facts : Facts} {event : ResolutionEvent UdpLayerSim.Msg} {before after : RunWithResolution}
    (step : event.step facts before after) :
    after.udp.sockets.map (·.toQueueSize) = before.udp.sockets.map (·.toQueueSize) := by
  obtain ⟨-, -, step⟩ := step
  cases event with
  | notice => rw [step.1]
  | refill =>
    generalize before.pending = pending, after.pending = left, after.udp = now at step ⊢
    cases step
    rfl
  | ordinary e =>
    obtain ⟨-, run, -⟩ := step
    cases e <;> simp only [RunStep] at run
    case step e _ =>
      rw [run.2.2.2.2.2.2.2]
      cases e <;> simp [nextSockets, Sockets.close, Function.comp_def, apply_ite SocketMemory.toQueueSize]
    case bound => rw [run.2.2.2.2.2, sizes_of_bind]
    all_goals simp_all

/-- The sockets of a run have the sizes last asked for. -/
theorem octets_of_run {facts : Facts} {c : UdpLayerSim.Cfg} {run : List RetainedUdpEvent} {q : RunWithConfig}
    (runs : Machines.Rfc.Runs (udpConfiguredInit facts) (RetainedUdpEvent.step facts c) run q) :
    q.res.udp.sockets.map (·.octets) = octetsNow facts.sockets run := by
  induction runs with
  | nil start => rw [start.2]; rfl
  | @snoc _ before _ _ _ step sizes =>
    rw [octetsNow, List.foldl_append, List.foldl_cons, List.foldl_nil, ← octetsNow, ← sizes]
    rename_i event _
    cases event with
    | configured event =>
      cases event with
      | pull event => cases event with
        | base => simpa [octetsAfter, Function.comp_def] using congrArg (List.map QueueSize.octets) (sizes_of_base step.2)
        | reportPull => rw [show _ = _ from step]; rfl
      | configure => rw [show _ = _ from step]; rfl
      | grow => rw [show _ = _ from step]; simp [RunWithConfig.withSockets, Sockets.grow, octetsAfter]
      | refit slot =>
        obtain ⟨sockets, refits, rfl⟩ := step
        cases refits with
        | refused => rfl
        | done => exact octets_of_refit ..
    | refresh => rw [show _ = _ from step]; rfl
    | retainedSend | retainedRefuse =>
      obtain ⟨-, -, -, -, _, _, _, -, -, -, -, -, -, now⟩ := step
      rw [now]; rfl

end UdpLayerTop
