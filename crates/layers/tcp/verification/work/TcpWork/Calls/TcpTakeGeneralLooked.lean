import TcpWork.Calls.TcpTakeGeneralLookedHandTail
import ProtoTcpWork.Calls.SegmentDecodeReceived
import TcpWork.Calls.TcpFindFor
import TcpWork.Calls.CookieTcpCookieOverflow
import TcpWork.Calls.CookieTcpConfirmCookie
import TcpWork.Calls.TcpTimeWaitHandoff
import TcpWork.Hosts.HeldSteps

/-! # The work of `Tcp.take_general_looked`

The general path: the segment decoded (its checksum over the `L` octets and
its options), its row found (a scan of the `n` rows, or the caller's lookup),
the row ticked and, if that closed it, found again; a SYN cookie's
confirmation (`confirm_cookie`), a TIME-WAIT row's SYN handed to the listener (a scan of
the rows), and the rest (`handTail`, with the row step's `K`). A segment no
row takes is answered with a cookie (a scan of the rows for the listener) or
a reset. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.take_general_looked.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8) (syns : Syns)
    (traffic : U8) (now : Std.U64) (mtu : Std.U32) (looked : Lookup)
    (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K L : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K L) (hh : RowsHeld memoryMemoryInst P n self.rows)
    (hL : bytes.length ≤ L) :
    Bounded (Tcp.take_general_looked memoryMemoryInst self network bytes syns traffic now mtu looked)
      (9 * bytes.length + 15 * n.val + 3 * K + 2000) := by
  have dec := fictionet_proto_tcp.Counted.segment.decode_received.work
  unfold fictionet_proto_tcp.Counted.segment.decodeWork at dec
  have hc := hh.count
  have r_tick := @rule_tick _ _ _ _ _ memoryMemoryInst P n F K L laws rw
  have r_confirm := @rule_confirm _ _ _ _ _ memoryMemoryInst P n F K L laws rw
  rw [Tcp.take_general_looked.folded]
  bound_walk
  all_goals (try held_forward [r_tick, r_confirm])
  all_goals (try held_close rw)
  all_goals (try unfold Tcp.take_general_looked.handTailWork at *)
  all_goals (try unfold Tcp.take_general_looked.rowTailWork at *)
  all_goals (try unfold fictionet_proto_tcp.Counted.segment.decodeWork)
  bound_prep
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
