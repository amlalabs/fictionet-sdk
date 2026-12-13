import UdpLayer.Inv.Sim

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls
set_option autoImplicit false
namespace UdpLayerTop
variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What `udp_meets_rfc` relates a layer state `s`, an RFC log `l` and what
crossed `h` by, at the RFC run state `q`: the run reaches `q` from the empty
host under `facts`, the log is kept against `h`, and `s` simulates `q`. -/
structure CallRel (c : Cfg) (facts : Udp.Host.Facts) (n : Usize) (s : Udp X M P R AD)
    (l : List (Udp.Host.Ev Msg))
    (h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr))
    (q : Udp.Host.Run) : Prop where
  /-- The RFC run reaches `q`. -/
  run : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
    (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') l q
  /-- The log is allowed and given. -/
  kept : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading l h
  /-- The layer state simulates `q`. -/
  sim : Sim mem c s q (ups h) n

theorem CallRel.clear_report {c facts n s l h q}
    (i : CallRel mem c facts n s l h q) :
    CallRel mem c facts n {s with too_big := none} l h q := by
  refine ⟨i.run,i.kept,?_⟩
  cases i.sim
  constructor <;> assumption

#print axioms CallRel.clear_report
end UdpLayerTop
