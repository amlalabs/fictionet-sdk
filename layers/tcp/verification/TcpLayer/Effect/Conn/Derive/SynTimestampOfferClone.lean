import FictionetLayerTcp.Groups.conn_SynTimestampOffer_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a SynTimestampOffer value preserves it. -/
theorem conn.SynTimestampOffer.clone_eq (value : conn.SynTimestampOffer) :
    conn.SynTimestampOffer.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.SynTimestampOffer.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
