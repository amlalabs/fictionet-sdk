import TcpLayer.Inv.TopInv.RowDefs.RowMatchesIncDef
import TcpLayer.Inv.TopInv.RowDefs.WindowWaits

/-! # Nothing waits for the window before the connection stands -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerTopInv

variable {deviceMtu : U32} {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem WindowWaits.of_opening (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (opening : row.state = .SynSent ∨ row.state = .SynReceived) :
    WindowWaits row inc.agreed (entries inc.log) :=
  .of_idle fun ⟨stands, _⟩ => by
    have phase := matched.phase_eq
    unfold TcpProtoSpec.phase at phase
    rw [show established inc.agreed inc.proto = true from stands] at phase
    rcases opening with state | state <;> simp [rowPhase, state] at phase

end TcpLayerTopInv
