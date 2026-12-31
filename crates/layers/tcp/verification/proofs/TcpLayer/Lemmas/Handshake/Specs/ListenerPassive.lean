import TcpLayer.Inv.TopInv.RowsInv

/-! # A row in LISTEN was opened passively -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeSpecs

variable {M Bf Rn Rw Ow : Type} {deviceMtu : U32}

/-- A row in LISTEN was opened passively: the log of its record is one of a listener. -/
theorem opened_of_listens {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {l : List (CallsEv Msg)}
    {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc) (listens : row.state = .Listen) :
    row.opened = .Passive := by
  have logListens := (matched.listen_sync listens).2.1
  unfold listening at logListens
  simp only [Bool.and_eq_true, beq_iff_eq] at logListens
  have passive : openedPassively (entries inc.log) = true := by
    unfold openedPassively
    exact beq_iff_eq.mpr logListens.1.1.1
  have native := matched.settings_sync.2.2.2.2.2.2.2.2.2
  rw [passive] at native
  cases mode : row.opened with
  | Active => rw [mode] at native; cases native
  | Passive => rfl

end TcpLayerTopHandshakeSpecs
