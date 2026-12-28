import TcpLayer.Inv.TopInv.RowDefs.RowMatchesIncDef
import TcpLayer.Inv.TopInv.RowDefs.WindowProbeSync
import TcpLayer.Lemmas.Row.Reads.ZeroWindow
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval

/-! # A row whose window is closed with nothing in flight has a log that says so (`Shut`) -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

variable {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg} {deviceMtu : Aeneas.Std.U32}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat}

theorem shut_of_zeroWindow
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (open_ : row.state ≠ .TimeWait) (issUna : row.send.iss.val ≤ row.send.una.val) (idle : row.send.una = row.send.max)
    (acked : row.send.una ≠ row.send.iss) (zero : row.send.window = 0#u64) : Shut inc.agreed (entries inc.log) := by
  have flat := congrArg UScalar.val idle
  constructor
  · exact (TcpLayerTopDataArriveQuietResidual.zeroWindowRegime_of_row_snd_sync (nm := nm) (l := l) (lwB := lwB) (lwE := lwE)
      (deviceMtu := deviceMtu) matched.snd_sync four open_
      (issUna.lt_of_ne fun same => acked (UScalar.eq_of_val_eq same.symm)) flat.le).trans (decide_eq_true zero)
  · have flat : row.incarnation.send.una.val = row.incarnation.send.max.val := flat
    have none_ := TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four issUna flat.le (by omega)
    rw [ite_eq_right flat.not_lt] at none_
    exact congrArg Option.isNone none_

end TcpLayerTopRowRecovery
