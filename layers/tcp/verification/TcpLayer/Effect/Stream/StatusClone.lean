import FictionetLayerTcp.Groups.stream_Status

/-! Cloning a status snapshot copies its value.
`status_clone_eq` is the only proof that unfolds the translated clone. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem status_clone_eq (s : stream.Status) : stream.Status.Insts.CoreCloneClone.clone s = ok s := by
  unfold stream.Status.Insts.CoreCloneClone.clone
  rfl

end TcpEffect
