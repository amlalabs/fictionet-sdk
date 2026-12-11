import FictionetLayerTcpCounted.Tcp_set_cookie_key
import StackWork.Tcp.Bounds

/-! # The work of `set_cookie_key`

`set_cookie_key` sets the cookie codecs: a numeral, for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `set_cookie_key` sets the cookie codecs: a numeral, for any state. -/
theorem tcp_set_cookie_key_work (s : Tcp M Bf Rn Rw Ow) (key : fictionet_core.entropy.CookieKey) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.set_cookie_key mem s key) setCookieKeyBound :=
  (fictionet_layer_tcp.Counted.Tcp.set_cookie_key.bounded mem s key).mono (by unfold setCookieKeyBound; bound_le)

end StackWork.Tcp
