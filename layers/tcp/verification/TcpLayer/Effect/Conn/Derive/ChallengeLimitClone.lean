import FictionetLayerTcp.Groups.conn_ChallengeLimit_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a ChallengeLimit value preserves it. -/
theorem conn.ChallengeLimit.clone_eq (value : conn.ChallengeLimit) :
    conn.ChallengeLimit.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.ChallengeLimit.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
