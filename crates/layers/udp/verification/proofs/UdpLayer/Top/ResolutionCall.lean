import UdpLayer.Inv.CallRel
import UdpLayer.Lemmas.Bridge
import UdpLayer.Lemmas.Sim.Answer

/-! # The history of a call that is answered

A call that is one event of `rfc/udp` (`CallStep`) adds the request and the answer to the history. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

theorem ResolutionCallRel.answered {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize} {s next : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c ledger n s l h q tagged) {ask : Qy} {call : Udp.Host.Call}
    (asks : callOf (ups h) ask = call)
    {answer : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg)} {out : Slice U8}
    {event : Udp.Host.Ev Msg} {udp : Run} (step : CallStep mem facts q.udp call answer out c next (ups h) n event udp)
    {after : RunWithResolution} (moves : ResolutionEvent.step facts q (.ordinary event) after) :
    ledger.Holds (l ++ [.ordinary event]) (h ++ [.above (.call ask), .up (.answer (answer, out))]) after := by
  refine ledger.extend _ related.held (runs_one moves) ?_ ?_ ?_ ?_
  · change event.below.map Sum.inl ++ [] = []
    rw [step.below]
    rfl
  · change event.above ++ [] = [udpReading.above (ups h) (.call ask)]
    rw [step.above, udpReading_above_call_eq, asks]
    rfl
  · change List.Forall₂ udpResolutionReading.up [.answer (answer, out)] (event.up ++ [])
    rw [List.append_nil]
    change List.Forall₂ udpReading.up ([(answer, out)].map Told.answer) event.up
    rw [List.forall₂_map_left_iff]
    exact step.up.imp fun a u read => (udpReading_up_iff (.answer a) u).2 read
  · change List.Forall₂ udpResolutionReading.down [] (event.down ++ [])
    rw [step.down]
    exact .nil

end UdpLayerTop
