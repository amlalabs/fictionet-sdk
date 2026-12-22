import FictionetLayerTcp.Groups.cookie_CookieCodec
import CoreProofs.Effect.Entropy.CookieKeyIntoKey
import FictionetLayerTcp.Groups.cookie_CookieCodec_new

/-! # `CookieCodec::new`, the one place proofs read it

`CookieCodec::new` makes the codec a host signs its cookies with: it keeps the
key's 32 seed octets as the SipHash key (`codecOf`). The key is the caller's,
passed in through `Tcp::set_cookie_key`; nothing is drawn here.

`codec_new_eq` states the call. It is the only proof that unfolds
`cookie.CookieCodec.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Cookie

/-- The codec of a cookie key: its seed, as the SipHash key. -/
def codecOf (key : fictionet_core.entropy.CookieKey) : cookie.CookieCodec := { key := key.seed }

/-- The effect lemma of `CookieCodec::new`: the key is stored. -/
theorem codec_new_eq (key : fictionet_core.entropy.CookieKey) :
    cookie.CookieCodec.new key = ok (codecOf key) := by
  unfold cookie.CookieCodec.new
  rw [CoreEffect.Entropy.cookie_key_into_key_eq, bind_ok]
  rfl

theorem codecOf_key (key : fictionet_core.entropy.CookieKey) : (codecOf key).key = key.seed := rfl

end TcpEffect.Cookie
