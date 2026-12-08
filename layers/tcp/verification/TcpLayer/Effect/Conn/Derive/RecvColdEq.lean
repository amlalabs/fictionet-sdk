import FictionetLayerTcp.Groups.conn_RecvCold_Insts_CoreCmpPartialEqRecvCold_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality of RecvCold values follows the translated field comparisons. -/
theorem conn.RecvCold.eq_eq (left right : conn.RecvCold) :
    conn.RecvCold.Insts.CoreCmpPartialEqRecvCold.eq left right =
      (do
    if left.consumed = right.consumed
    then
      if left.urgent_signaled = right.urgent_signaled
      then
        if left.ts_recent_at = right.ts_recent_at
        then
          if left.early_fin = right.early_fin
          then
            if left.invalid_ack_at = right.invalid_ack_at
            then
              if left.early_last = right.early_last
              then
                let b ←
                  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
                    left.sack_recent right.sack_recent
                if b
                then ok (left.sack_recent_len = right.sack_recent_len)
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false) := by
  unfold conn.RecvCold.Insts.CoreCmpPartialEqRecvCold.eq
  rfl

end fictionet_layer_tcp
