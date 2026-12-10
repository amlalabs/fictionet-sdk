import TcpWork.Calls.TcpTakesArrive
import StackWork.Tcp.Bounds
import StackWork.Tcp.Facts.RowsHeld

/-! # The work of `arrive`, as a bound

With the host's rows counting `n`, every row satisfying `P`, and the row-level
work `ArriveRowWork` (the row step and the steps before it, each at most `K`,
the flight at most `F` groups), the counted run of `arrive` takes at most
`arriveBound`: `L` the length of the packet the segment arrives in. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type}

theorem tcp_arrive_bounded (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s : Tcp M Bf Rn Rw Ow} {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {P : conn.Conn Bf Rn → Prop} {F K : Nat} (rw : Counted.ArriveRowWork mem P F K)
    (hP : ∀ i row, SlotSome mem s i row → P row) (now : U64)
    (below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem s now below) (arriveBound n.val F (Counted.belowLen below) K) := by
  refine (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive.work
    mem s now below hRows rw (rowsHeld_of_slots mem hRows hn hP)).mono ?_
  unfold arriveBound
  omega

end StackWork.Tcp
