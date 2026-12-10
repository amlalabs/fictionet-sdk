import FictionetLayerTcp.Groups.CookieSent

/-! # When a host last sent a cookie, as one value

The host keeps whether it has written a cookie `<SYN,ACK>` since its key was
set (`cookie_sent`) apart from the clock it wrote the last one at
(`cookie_sent_at`, read only when `cookie_sent` is `Sent`). `cookieSentAt` is
the two as one `Option`: `none` before the first cookie, `some` its time after.
Proofs read the host's cookie time through it.
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

namespace fictionet_layer_tcp

variable {M Bf Rn Rw Ow : Type _}

/-- The time the host wrote its last cookie `<SYN,ACK>`, if it has written one
since its key was set. -/
@[reducible] def Tcp.cookieSentAt (s : Tcp M Bf Rn Rw Ow) : Option U64 :=
  match s.cookie_sent with
  | .Never => none
  | .Sent => some s.cookie_sent_at

@[simp] theorem Tcp.cookieSentAt_never (s : Tcp M Bf Rn Rw Ow) :
    ({ s with cookie_sent := .Never } : Tcp M Bf Rn Rw Ow).cookieSentAt = none := rfl

@[simp] theorem Tcp.cookieSentAt_sent (s : Tcp M Bf Rn Rw Ow) (t : U64) :
    ({ s with cookie_sent := .Sent, cookie_sent_at := t } : Tcp M Bf Rn Rw Ow).cookieSentAt =
      some t := rfl

theorem Tcp.cookieSentAt_none_iff (s : Tcp M Bf Rn Rw Ow) :
    s.cookieSentAt = none ↔ s.cookie_sent = .Never := by
  unfold Tcp.cookieSentAt; cases s.cookie_sent <;> simp

theorem Tcp.cookieSentAt_some_iff (s : Tcp M Bf Rn Rw Ow) (t : U64) :
    s.cookieSentAt = some t ↔ s.cookie_sent = .Sent ∧ s.cookie_sent_at = t := by
  unfold Tcp.cookieSentAt; cases s.cookie_sent <;> simp

end fictionet_layer_tcp
