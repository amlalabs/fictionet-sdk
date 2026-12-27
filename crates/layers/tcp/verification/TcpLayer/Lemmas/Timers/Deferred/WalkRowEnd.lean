import TcpLayer.Inv.TopInv.RowDefs.RowEnd
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound

/-! # `RowEnd` of a row the deferred walk cleared -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines.Calls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersDeferred

theorem rowEnd_walkRow {Bf Rn : Type} {bR : core.convert.AsRef Bf (Slice U8)}
    {bM : core.convert.AsMut Bf (Slice U8)} {lwB : PoolProofs.Lawful bR bM} {b : Bool}
    {row : conn.Conn Bf Rn} {L : List (TcpProtoSpec.HostForm.Inc Msg)} (old : RowEnd lwB row L) :
    RowEnd lwB (walkRow b row) L := by
  obtain ⟨_, _, same⟩ := walkRow_eq b row
  rw [same]
  exact old.of_kept rfl rfl rfl rfl id rfl

#print axioms rowEnd_walkRow

end TcpLayerTopTimersDeferred
