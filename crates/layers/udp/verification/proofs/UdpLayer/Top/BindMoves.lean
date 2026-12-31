import UdpLayer.Lemmas.Rfc.Ended
import UdpLayer.Step.BindStep

/-! # What a bind is in a run that waits for link addresses

A bind reads no send queue. So one that was read with none (`BindStep`) is that BIND in the run with its sends. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls
open Udp.Host hiding BindRequest
open fictionet_interface_datagrams_with_ports (BindRequest)

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- **The run moves on that BIND with an answer** (`bindTold`), and its sends stay. `udp` is the run after it without them. -/
theorem _root_.UdpLayerSim.BindStep.moves {c : Cfg} {facts : Facts} (rules : LayerFactsOf c facts) {q : RunWithResolution}
    (agrees : q.agrees) {s next : Udp X M P R AD} {ups : List Up'} {n : Usize} {g : Nat → List Taken} {req : BindRequest}
    {out : Slice U8} {answer : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg)}
    (bind : BindStep mem facts c s { q.udp with sending := [] } ups n g req out answer next) :
    ∃ place reply udp, let event := bindTold c q.udp req place reply
      ResolutionEvent.step facts q (.ordinary event) { q with udp := { udp with sending := q.udp.sending } } ∧
      event.below = [] ∧ event.above = [.bind (bindOf req)] ∧ List.Forall₂ answerUp [(answer, out)] event.up ∧
      event.down = [] ∧ Sim mem c next udp (ups ++ [.answer (answer, out)]) n := by
  obtain ⟨_, udp, call, -⟩ := bind
  obtain ⟨place, reply, rfl⟩ := call.bind_told rules
  have ⟨factual, step, below, above, up, down, sim⟩ := call
  refine ⟨place, reply, udp, ⟨agrees, agrees, ?_⟩, below, above, up, down, sim⟩
  cases reply with
  | bound port =>
    exact ⟨factual, runStep_bound_iff.mpr { runStep_bound_iff.mp step with sending := rfl }, rfl⟩
  | refused why =>
    exact ⟨factual, runStep_step_iff.mpr
        { runStep_step_iff.mp step with sending := (sending_after_eq_self (fun _ is => by cases is) _).symm },
      (pending_after_eq_self (fun _ is => by cases is) _).symm⟩

end UdpLayerTop
