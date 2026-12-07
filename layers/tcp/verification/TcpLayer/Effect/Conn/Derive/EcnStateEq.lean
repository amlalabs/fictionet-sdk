import FictionetLayerTcp.Groups.conn_EcnState_Insts_CoreCmpPartialEqEcnState_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality of EcnState values follows the translated field comparisons. -/
theorem conn.EcnState.eq_eq (left right : conn.EcnState) :
    conn.EcnState.Insts.CoreCmpPartialEqEcnState.eq left right =
      (do
    if left.ece_owed = right.ece_owed
    then
      if left.cwr_owed = right.cwr_owed
      then
        if left.reduced_until = right.reduced_until
        then
          if left.timer_hold = right.timer_hold
          then conn.Ecn.Insts.CoreCmpPartialEqEcn.eq left.enabled right.enabled
          else ok false
        else ok false
      else ok false
    else ok false) := by
  unfold conn.EcnState.Insts.CoreCmpPartialEqEcnState.eq
  rfl

end fictionet_layer_tcp
