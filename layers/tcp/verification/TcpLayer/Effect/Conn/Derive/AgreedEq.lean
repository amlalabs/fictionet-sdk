import FictionetLayerTcp.Groups.conn_Agreed_Insts_CoreCmpPartialEqAgreed_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality of Agreed values follows the translated field comparisons. -/
theorem conn.Agreed.eq_eq (left right : conn.Agreed) :
    conn.Agreed.Insts.CoreCmpPartialEqAgreed.eq left right =
      (do
    if left.send_mss = right.send_mss
    then
      if left.receive_mss = right.receive_mss
      then
        if left.send_shift = right.send_shift
        then
          if left.receive_shift = right.receive_shift
          then
            let b ←
              conn.Stamps.Insts.CoreCmpPartialEqStamps.eq left.stamps
                right.stamps
            if b
            then
              let b1 ←
                conn.Scaling.Insts.CoreCmpPartialEqScaling.eq left.scaling
                  right.scaling
              if b1
              then
                let b2 ←
                  conn.Sack.Insts.CoreCmpPartialEqSack.eq left.sack right.sack
                if b2
                then conn.Ecn.Insts.CoreCmpPartialEqEcn.eq left.ecn right.ecn
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false) := by
  unfold conn.Agreed.Insts.CoreCmpPartialEqAgreed.eq
  rfl

end fictionet_layer_tcp
