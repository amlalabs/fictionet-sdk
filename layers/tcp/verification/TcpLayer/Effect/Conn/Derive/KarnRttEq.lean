import FictionetLayerTcp.Groups.conn_KarnRtt_Insts_CoreCmpPartialEqKarnRtt_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality of KarnRtt values follows the translated field comparisons. -/
theorem conn.KarnRtt.eq_eq (left right : conn.KarnRtt) :
    conn.KarnRtt.Insts.CoreCmpPartialEqKarnRtt.eq left right =
      (do
    if left.seq = right.seq
    then
      if left.sent_at = right.sent_at
      then ok (left.active = right.active)
      else ok false
    else ok false) := by
  unfold conn.KarnRtt.Insts.CoreCmpPartialEqKarnRtt.eq
  rfl

end fictionet_layer_tcp
