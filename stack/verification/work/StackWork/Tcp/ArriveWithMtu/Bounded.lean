import TcpWork.Calls.TcpArriveWithMtu
import StackWork.Tcp.Bounds
import StackWork.Tcp.Facts.RowsHeld

/-! # The work of `arrive_with_mtu`, as a bound

As `arrive` (`StackWork.Tcp.Arrive.Bounded`), with a device MTU for the MSS
of a passive open. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type}

theorem tcp_arrive_with_mtu_bounded (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s : Tcp M Bf Rn Rw Ow} {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {P : conn.Conn Bf Rn → Prop} {F K : Nat} (rw : Counted.ArriveRowWork mem P F K)
    (hP : ∀ i row, SlotSome mem s i row → P row) (now : U64)
    (below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) (mtu : U32) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.arrive_with_mtu mem s now below mtu)
      (arriveWithMtuBound n.val F (Counted.belowLen below) K) := by
  refine (fictionet_layer_tcp.Counted.Tcp.arrive_with_mtu.work mem s now below mtu hRows rw
    (rowsHeld_of_slots mem hRows hn hP)).mono ?_
  unfold arriveWithMtuBound
  omega

end StackWork.Tcp
