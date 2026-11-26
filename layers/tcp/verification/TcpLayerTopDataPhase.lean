import TcpLayerTopDataRecv
import TcpLayerTopDataSend

open Aeneas.Std
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopAssembly

set_option autoImplicit false

namespace TcpLayerTopDataPhase

/-- Assemble the data phase from its arrival proof and the native host calls. -/
theorem phase_two_data {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    (arrive : ∀ {s l h} (now : U64) (b : Bl),
      TcpTopRel mem laws config key s l h →
      IsPhase2Arrival mem s b → ArriveObl mem laws config key s l h now b) :
    Phase2Data mem laws config key where
  arrive_data := arrive
  call_send := TcpLayerTopDataSend.call_send
  call_receive := TcpLayerTopDataRecv.call_receive

#print axioms phase_two_data

end TcpLayerTopDataPhase
