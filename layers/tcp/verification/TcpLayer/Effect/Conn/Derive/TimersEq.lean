import FictionetLayerTcp.Groups.conn_Timers_Insts_CoreCmpPartialEqTimers_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality of Timers values follows the translated field comparisons. -/
theorem conn.Timers.eq_eq (left right : conn.Timers) :
    conn.Timers.Insts.CoreCmpPartialEqTimers.eq left right =
      (do
    if left.retransmit = right.retransmit
    then
      if left.persist = right.persist
      then
        if left.time_wait = right.time_wait
        then
          if left.ack = right.ack
          then
            if left.idle = right.idle
            then ok (left.wake = right.wake)
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false) := by
  unfold conn.Timers.Insts.CoreCmpPartialEqTimers.eq
  rfl

end fictionet_layer_tcp
