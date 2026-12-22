import TcpWork.Calls.TcpTakeWithCe
import FictionetLayerTcpCounted.Tcp_take_cookie_ack

/-! # The work of `Tcp.take_cookie_ack`

A segment without SYN once a cookie SYN,ACK was sent: `take` with the device
MTU kept for the cookie's seating (`cookie_ack_mtu`, which changes no row),
or `take_with_ce`, or for a segment marked Congestion Experienced the general
path. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

theorem Tcp.take_cookie_ack.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8) (syns : Syns)
    (ce : Bool) (now : Std.U64) (mtu : Std.U32)
    (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K L : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K L) (hh : RowsHeld memoryMemoryInst P n self.rows)
    (hL : bytes.length ≤ L) :
    Bounded (Tcp.take_cookie_ack memoryMemoryInst self network bytes syns ce now mtu)
      (11 * bytes.length + 20 * n.val + 4 * K + 4550) := by
  unfold Tcp.take_cookie_ack
  bound_walk
  all_goals (try held_close rw)
  bound_prep
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
