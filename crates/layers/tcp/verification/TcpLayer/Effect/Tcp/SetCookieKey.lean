import FictionetLayerTcp.Groups.Tcp_set_cookie_key
import TcpLayer.Effect.Cookie.CodecNew

/-! # `Tcp::set_cookie_key`, the one place proofs read it

`set_cookie_key` installs the cookie codec of the caller's key
(`TcpEffect.Cookie.codecOf`) and forgets when a cookie was last sent, so no
segment is read as a cookie confirmation until a cookie has been sent under
this key. Every other field is kept (`keyed`).

`set_cookie_key_eq` states the call. It is the only proof that unfolds
`Tcp.set_cookie_key`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The host with the codec of `key` and no cookie sent. -/
def keyed (s : Tcp M Bf Rn Rw Ow) (key : fictionet_core.entropy.CookieKey) : Tcp M Bf Rn Rw Ow :=
  { s with cookies := some (Cookie.codecOf key), cookie_sent_at := none }

/-- The effect lemma of `Tcp::set_cookie_key`. -/
theorem set_cookie_key_eq (s : Tcp M Bf Rn Rw Ow) (key : fictionet_core.entropy.CookieKey) :
    Tcp.set_cookie_key mem s key = ok (keyed s key) := by
  unfold Tcp.set_cookie_key keyed
  rw [Cookie.codec_new_eq, bind_ok]

end TcpEffect
