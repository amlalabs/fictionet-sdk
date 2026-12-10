import FictionetLayerTcpCounted.Tcp_tick_row_for_take
import ProtoTcpWork.Calls.SegmentDecodeReceived
import TcpWork.Calls.TcpFindFor
import TcpWork.Calls.CookieTcpCookieOverflow
import TcpWork.Calls.CookieTcpOpenCookieListener
import TcpWork.Calls.TcpTimeWaitHandoff
import TcpWork.Hosts.HeldSteps

/-! # The work of `Tcp.take_general_looked`

The general path: the segment decoded (its checksum over the `L` octets and
its options), its row found (a scan of the `n` rows, or the caller's lookup),
the row ticked and, if that closed it, found again; a SYN cookie's
confirmation opened, a TIME-WAIT row's SYN handed to the listener (a scan of
the rows), and the row step (`K`). A segment no row takes is answered with a
cookie (a scan of the rows for the listener) or a reset. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

set_option warningAsError false in
theorem Tcp.take_general_looked.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8) (syns : Syns)
    (ce : Bool) (now : Std.U64) (mtu : Std.U32) (looked : Lookup)
    (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K) (hh : RowsHeld memoryMemoryInst P n self.rows) :
    Bounded (Tcp.take_general_looked memoryMemoryInst self network bytes syns ce now mtu looked)
      (9 * bytes.length + 15 * n.val + 3 * K + 2000) := by
  -- Not proved: see the arrive-host lane's report (#341 W-T T2).
  sorry

end fictionet_layer_tcp.Counted
