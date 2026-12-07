import FictionetLayerTcp.Groups.conn_Ends_Insts_CoreCmpPartialEqEnds_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality of Ends values follows the translated field comparisons. -/
theorem conn.Ends.eq_eq (left right : conn.Ends) :
    conn.Ends.Insts.CoreCmpPartialEqEnds.eq left right =
      (do
    if left.local_port = right.local_port
    then
      if left.remote_port = right.remote_port
      then
        fictionet_proto_tcp.segment.Network.Insts.CoreCmpPartialEqNetwork.eq
          left.network right.network
      else ok false
    else ok false) := by
  unfold conn.Ends.Insts.CoreCmpPartialEqEnds.eq
  rfl

end fictionet_layer_tcp
