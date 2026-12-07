import FictionetLayerTcp.Groups.conn_RecoveryExit_Insts_CoreCmpPartialEqRecoveryExit_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality of RecoveryExit values follows the translated field comparisons. -/
theorem conn.RecoveryExit.eq_eq (left right : conn.RecoveryExit) :
    conn.RecoveryExit.Insts.CoreCmpPartialEqRecoveryExit.eq left right =
      (do
    if left.cwnd = right.cwnd
    then
      if left.ssthresh = right.ssthresh
      then ok (left.mss = right.mss)
      else ok false
    else ok false) := by
  unfold conn.RecoveryExit.Insts.CoreCmpPartialEqRecoveryExit.eq
  rfl

end fictionet_layer_tcp
