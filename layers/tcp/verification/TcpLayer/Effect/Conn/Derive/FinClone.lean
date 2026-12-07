import FictionetLayerTcp.Groups.conn_Fin_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Fin value preserves it. -/
theorem conn.Fin.clone_eq (value : conn.Fin) :
    conn.Fin.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Fin.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
