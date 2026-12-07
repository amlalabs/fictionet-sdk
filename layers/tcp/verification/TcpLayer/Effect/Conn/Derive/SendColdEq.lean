import FictionetLayerTcp.Groups.conn_SendCold_Insts_CoreCmpPartialEqSendCold_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality of SendCold values follows the translated field comparisons. -/
theorem conn.SendCold.eq_eq (left right : conn.SendCold) :
    conn.SendCold.Insts.CoreCmpPartialEqSendCold.eq left right =
      (do
    if left.urgent = right.urgent
    then
      if left.urgent_active = right.urgent_active
      then
        if left.rxt = right.rxt
        then
          if left.room = right.room
          then
            if left.prev_loss_start = right.prev_loss_start
            then
              if left.prev_loss_end = right.prev_loss_end
              then
                if left.loss_flight = right.loss_flight
                then
                  if left.sack_resent = right.sack_resent
                  then
                    if left.ep_seg_budget = right.ep_seg_budget
                    then
                      if left.ep_seg_sent = right.ep_seg_sent
                      then
                        if left.limited_sent = right.limited_sent
                        then
                          if left.limited_credit = right.limited_credit
                          then
                            if left.iw_sent = right.iw_sent
                            then
                              if left.ep_last_seq = right.ep_last_seq
                              then
                                if left.ep_min_until = right.ep_min_until
                                then
                                  if left.ep_round_until = right.ep_round_until
                                  then
                                    if left.timer_resent_end =
                                      right.timer_resent_end
                                    then
                                      if left.path_mss = right.path_mss
                                      then
                                        if left.largest_flight_segment =
                                          right.largest_flight_segment
                                        then
                                          if left.ts_bytes_at = right.ts_bytes_at
                                          then
                                            if left.ts_bytes = right.ts_bytes
                                            then
                                              if left.ts_offset = right.ts_offset
                                              then
                                                let b ←
                                                  conn.PartialAck.Insts.CoreCmpPartialEqPartialAck.eq
                                                    left.ep_partial
                                                    right.ep_partial
                                                if b
                                                then
                                                  let b1 ←
                                                    conn.SynTimestampOffer.Insts.CoreCmpPartialEqSynTimestampOffer.eq
                                                      left.active_ts_offer
                                                      right.active_ts_offer
                                                  if b1
                                                  then
                                                    let b2 ←
                                                      conn.Crossing.Insts.CoreCmpPartialEqCrossing.eq
                                                        left.crossing
                                                        right.crossing
                                                    if b2
                                                    then
                                                      conn.FirstSynAck.Insts.CoreCmpPartialEqFirstSynAck.eq
                                                        left.first_syn_ack
                                                        right.first_syn_ack
                                                    else ok false
                                                  else ok false
                                                else ok false
                                              else ok false
                                            else ok false
                                          else ok false
                                        else ok false
                                      else ok false
                                    else ok false
                                  else ok false
                                else ok false
                              else ok false
                            else ok false
                          else ok false
                        else ok false
                      else ok false
                    else ok false
                  else ok false
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false) := by
  unfold conn.SendCold.Insts.CoreCmpPartialEqSendCold.eq
  rfl

end fictionet_layer_tcp
