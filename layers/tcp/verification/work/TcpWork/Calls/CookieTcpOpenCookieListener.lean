import FictionetLayerTcpCounted.syn_source_unspecified
import TcpWork.Calls.CookieTcpCookieOf
import TcpWork.Hosts.HeldSteps
import FictionetLayerTcpCounted.cookie_Tcp_open_cookie_listener

/-! # The work of `cookie.Tcp.open_cookie_listener`

A completing ACK whose cookie checks opens the listener it names: the cookie
checked (`cookie_of`), then the listener's accept and ISS seat (row-level,
`K` each). The row it writes back still satisfies `P`
(`confirm_cookie_held`, in `TcpWork.Hosts.HeldSteps`, for the confirmation that calls it). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

theorem cookie.Tcp.open_cookie_listener.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow)
    («at» : Std.Usize) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (syns : Syns)
    (now : Std.U64) (mtu : Std.U32) (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K L : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K L) (hh : RowsHeld memoryMemoryInst P n self.rows) :
    Bounded (cookie.Tcp.open_cookie_listener memoryMemoryInst self «at» network decoded seg syns
      now mtu) (800 + 2 * K) := by
  have hcookie := cookie.Tcp.cookie_of.work memoryMemoryInst self
  have accept := rw.accept
  have seat := rw.seat
  have r_row := @rule_row _ _ _ _ _ memoryMemoryInst P n laws
  have r_accept := @rule_accept _ _ _ _ _ memoryMemoryInst P F K L rw
  unfold cookie.Tcp.open_cookie_listener
  bound_walk
  all_goals (try held_forward [r_row, r_accept])
  all_goals first | (bound_prep; scalar_tac) | held_close rw

end fictionet_layer_tcp.Counted
