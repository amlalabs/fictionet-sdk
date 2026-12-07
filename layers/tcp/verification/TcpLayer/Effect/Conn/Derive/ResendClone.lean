import FictionetLayerTcp.Groups.conn_Resend_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Resend value preserves it. -/
theorem conn.Resend.clone_eq (value : conn.Resend) :
    conn.Resend.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Resend.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
