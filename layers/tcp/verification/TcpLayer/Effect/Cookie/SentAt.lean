import FictionetLayerTcp.Groups.Prepared

/-! # When a host last sent a cookie

The host keeps the clock it wrote its last cookie `<SYN,ACK>` at since its
key was set, `none` before the first (`cookie_sent_at`). `cookieSentAt` names
it; proofs read the host's cookie time through it.
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

namespace fictionet_layer_tcp

variable {M Bf Rn Rw Ow : Type _}

/-- The time the host wrote its last cookie `<SYN,ACK>`, if it has written one
since its key was set. -/
@[reducible] def Tcp.cookieSentAt (s : Tcp M Bf Rn Rw Ow) : Option U64 :=
  s.cookie_sent_at

@[simp] theorem Tcp.cookieSentAt_none (s : Tcp M Bf Rn Rw Ow) :
    ({ s with cookie_sent_at := none } : Tcp M Bf Rn Rw Ow).cookieSentAt = none := rfl

@[simp] theorem Tcp.cookieSentAt_some (s : Tcp M Bf Rn Rw Ow) (t : U64) :
    ({ s with cookie_sent_at := some t } : Tcp M Bf Rn Rw Ow).cookieSentAt = some t := rfl

end fictionet_layer_tcp
