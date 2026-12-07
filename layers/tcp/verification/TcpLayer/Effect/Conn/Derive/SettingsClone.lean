import FictionetLayerTcp.Groups.conn_Settings_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Settings value preserves it. -/
theorem conn.Settings.clone_eq (value : conn.Settings) :
    conn.Settings.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Settings.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
