import FictionetLayerTcpCounted.cookie_Tcp_confirms_cookie
import TcpWork.Calls.CookieTcpCookieOf

/-! # The work of `cookie.Tcp.confirms_cookie`

A row read, and a cookie checked if the row is in LISTEN. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem cookie.Tcp.confirms_cookie.work {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (self : Tcp M Bf Rn Rw Ow) (found : Option Std.Usize) (ends : conn.Ends) (segment : Slice Std.U8) (now : Std.U64) :
    Bounded (cookie.Tcp.confirms_cookie mem self found ends segment now) 760 := by
  unfold cookie.Tcp.confirms_cookie
  bound_walk
  bound_prep
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
