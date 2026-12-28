import TcpLayer.Inv.TopInv.RowDefs.RowMatchesIncDef
import TcpLayer.Inv.TopInv.RowDefs.WindowWaits

/-! # Nothing waits for the window before the connection stands -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {deviceMtu : U32} {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem not_established_of_opening (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (opening : row.state = .Listen ∨ row.state = .SynSent ∨ row.state = .SynReceived) :
    established inc.agreed inc.proto ≠ true := fun stands => by
  have phase := matched.phase_eq.symm.trans (phase_synchronized_of_established stands)
  unfold rowPhase at phase
  rcases opening with state | state | state <;> rw [state] at phase <;> grind

theorem WindowWaits.of_opening (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (opening : row.state = .Listen ∨ row.state = .SynSent ∨ row.state = .SynReceived)
    (persist : row.state = .SynSent → row.timers.persist = seq.FAR := by grind) :
    WindowWaits row inc.agreed (entries inc.log) :=
  .of_idle (fun idle => not_established_of_opening matched opening idle.1) persist

end TcpLayerTopInv
