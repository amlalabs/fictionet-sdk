import TcpWork.Calls.TcpArriveWithMtu
import StackWork.Tcp.Facts.ArriveSteps
import StackWork.Tcp.Facts.RowsHeld

/-! # The work of `arrive_with_mtu`, as a bound

As `arrive` (`StackWork.Tcp.Arrive.Bounded`), with a device MTU for the MSS
of a passive open and a cookie's seat. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem tcp_arrive_with_mtu_bounded {s : Tcp M Bf Rn Rw Ow} {l : _} {h : _}
    (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {R E F : Nat}
    (hR : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.sacked.rows).length ≤ R)
    (hE : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.early.rows).length ≤ E)
    (hF : ∀ i row, SlotSome mem s i row → flightPlaces (runsLaw laws) row.flight ≤ F)
    (S V : Nat) (now : U64)
    (below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) (mtu : U32) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.arrive_with_mtu mem s now below mtu)
      (arriveWithMtuBound n.val R E F S V (Counted.belowLen below)) := by
  refine (fictionet_layer_tcp.Counted.Tcp.arrive_with_mtu.work mem s now below mtu laws.rows
    (arrive_row_work mem R E F S V (Counted.belowLen below))
    (rowsHeld_of_slots mem laws.rows hn (arrive_sized_of_inv inv hR hE hF))
    (Nat.le_refl _)).mono ?_
  unfold arriveWithMtuBound
  omega

end StackWork.Tcp
