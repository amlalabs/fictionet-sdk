import FictionetLayerTcp.Groups.conn_SynTimestampOffer_Insts_CoreCmpPartialEqSynTimestampOffer_eq

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Equality compares the two timestamp offer discriminants. -/
theorem conn.SynTimestampOffer.eq_eq (left right : conn.SynTimestampOffer) :
    conn.SynTimestampOffer.Insts.CoreCmpPartialEqSynTimestampOffer.eq left right = ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.SynTimestampOffer.Insts.CoreCmpPartialEqSynTimestampOffer.eq
  rfl

end fictionet_layer_tcp
