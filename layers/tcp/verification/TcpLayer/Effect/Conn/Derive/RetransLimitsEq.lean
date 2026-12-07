import FictionetLayerTcp.Groups.conn_RetransLimits_Insts_CoreCmpPartialEqRetransLimits_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality of RetransLimits values follows the translated field comparisons. -/
theorem conn.RetransLimits.eq_eq (left right : conn.RetransLimits) :
    conn.RetransLimits.Insts.CoreCmpPartialEqRetransLimits.eq left right =
      (do
    if left.r2_syn_ms = right.r2_syn_ms
    then
      if left.una_since = right.una_since
      then
        if left.retry_since = right.retry_since
        then
          if left.probe_since = right.probe_since
          then
            if left.retransmissions = right.retransmissions
            then
              if left.r1_advised = right.r1_advised
              then
                if left.probe_seen = right.probe_seen
                then
                  if left.probe_at = right.probe_at
                  then
                    if left.negative_advice_owed = right.negative_advice_owed
                    then
                      conn.FirstHandoff.Insts.CoreCmpPartialEqFirstHandoff.eq
                        left.first_handoff right.first_handoff
                    else ok false
                  else ok false
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false) := by
  unfold conn.RetransLimits.Insts.CoreCmpPartialEqRetransLimits.eq
  rfl

end fictionet_layer_tcp
