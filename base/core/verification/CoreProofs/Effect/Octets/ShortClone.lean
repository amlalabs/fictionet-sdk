module

public import FictionetCore.Groups.byte_stream_octets_Short

@[expose] public section

/-! # `Short::clone`, the one place proofs read it

`Short::clone` answers the short value as it is.

`short_clone_eq` states the call. It is the only proof that unfolds
`byte_stream.octets.Short.Insts.CoreCloneClone.clone`. -/

open Aeneas Aeneas.Std Result
open fictionet_core byte_stream.octets

set_option autoImplicit false

namespace CoreEffect.Octets

theorem short_clone_eq (s : Short) : Short.Insts.CoreCloneClone.clone s = ok s := by
  unfold Short.Insts.CoreCloneClone.clone
  rfl

end CoreEffect.Octets
