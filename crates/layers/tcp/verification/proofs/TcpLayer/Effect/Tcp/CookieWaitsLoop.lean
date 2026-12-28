import FictionetLayerTcp.Groups.Tcp_cookie_waits_loop

/-! Read one iteration of `Tcp.cookie_waits_loop` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.cookie_waits_loop_eq
    (ends : conn.Ends) (places : Slice Owed) (size : Std.Usize) («at» : Std.Usize) (seen : Std.Usize) (limit : Std.Usize) :
    fictionet_layer_tcp.Tcp.cookie_waits_loop ends places size «at» seen limit =
      ((do
      if seen < limit
      then
        let owed ← Slice.index_usize places «at»
        let b ← arrive.has owed.flags arrive.SYN
        if b
        then
          let b1 ← same_ends owed.ends ends
          if b1
          then ok true
          else
            let at1 ← after «at» size
            let seen1 ← seen + 1#usize
            Tcp.cookie_waits_loop ends places size at1 seen1 limit
        else
          let at1 ← after «at» size
          let seen1 ← seen + 1#usize
          Tcp.cookie_waits_loop ends places size at1 seen1 limit
      else ok false
      ) : Result Bool) := fictionet_layer_tcp.Tcp.cookie_waits_loop.eq_def ends places size «at» seen limit

end TcpEffect
