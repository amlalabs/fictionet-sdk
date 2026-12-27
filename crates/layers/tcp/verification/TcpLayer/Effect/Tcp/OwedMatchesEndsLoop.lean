import FictionetLayerTcp.Groups.Tcp_owed_matches_ends_loop

/-! Read one iteration of `Tcp.owed_matches_ends_loop` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.owed_matches_ends_loop_eq
    (ends : conn.Ends) (places : Slice Owed) (size : Std.Usize) («at» : Std.Usize) (seen : Std.Usize) (limit : Std.Usize) :
    fictionet_layer_tcp.Tcp.owed_matches_ends_loop ends places size «at» seen limit =
      ((do
      if seen < limit
      then
        let o ← Slice.index_usize places «at»
        let b ← same_ends o.ends ends
        if b
        then ok true
        else
          let at1 ← after «at» size
          let seen1 ← seen + 1#usize
          Tcp.owed_matches_ends_loop ends places size at1 seen1 limit
      else ok false
      ) : Result Bool) := fictionet_layer_tcp.Tcp.owed_matches_ends_loop.eq_def ends places size «at» seen limit

end TcpEffect
