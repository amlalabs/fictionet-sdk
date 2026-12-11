import TcpWork.Calls.CookieTcpOpenCookieListener

/-! # The work of `cookie.Tcp.confirm_cookie`

A segment with ACK and without SYN or RST, once cookies are on, may confirm
a cookie: the listener it names opened (`open_cookie_listener`), at the
device MTU or the one a cookie's ACK was taken with. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

theorem cookie.Tcp.confirm_cookie.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow)
    («at» : Std.Usize) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (syns : Syns)
    (now : Std.U64) (mtu : Std.U32) (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K L : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K L) (hh : RowsHeld memoryMemoryInst P n self.rows) :
    Bounded (cookie.Tcp.confirm_cookie memoryMemoryInst self «at» network decoded seg syns
      now mtu) (810 + 2 * K) := by
  unfold cookie.Tcp.confirm_cookie
  bound_walk
  all_goals (try held_close rw)
  bound_prep
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
