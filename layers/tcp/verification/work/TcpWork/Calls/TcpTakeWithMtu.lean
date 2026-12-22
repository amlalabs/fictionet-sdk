import TcpWork.Calls.TcpTakeCookieAck
import FictionetLayerTcpCounted.Tcp_take_with_mtu

/-! # The work of `Tcp.take_with_mtu`

`take_with_ce`, `take_cookie_ack` or the general path, by the device MTU,
the segment's flags and whether a cookie was sent. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

theorem Tcp.take_with_mtu.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8) (syns : Syns)
    (ce : Bool) (now : Std.U64) (mtu : Std.U32)
    (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K L : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K L) (hh : RowsHeld memoryMemoryInst P n self.rows)
    (hL : bytes.length ≤ L) :
    Bounded (Tcp.take_with_mtu memoryMemoryInst self network bytes syns ce now mtu)
      (11 * bytes.length + 20 * n.val + 4 * K + 4600) := by
  have r_clock := @rule_clock _ _ _ _ _ memoryMemoryInst P n
  have r_fast := @rule_predicted _ _ _ _ _ memoryMemoryInst P n laws
  unfold Tcp.take_with_mtu
  bound_walk
  all_goals (try held_forward [r_clock, r_fast])
  all_goals (try held_close rw)
  bound_prep
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
