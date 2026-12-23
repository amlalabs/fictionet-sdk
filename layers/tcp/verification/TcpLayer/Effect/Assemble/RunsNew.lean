import FictionetLayerTcp.Groups.assemble_Runs_new

/-! # `Runs::new`: an empty run table on the storage given

The one place its body is opened. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem runs_new_eq {E : Type} (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (rows : E) :
    assemble.Runs.new eR eM rows = ok { rows, len := 0#usize, dropped := 0#u64 } := by
  unfold assemble.Runs.new
  rfl

end TcpEffect
