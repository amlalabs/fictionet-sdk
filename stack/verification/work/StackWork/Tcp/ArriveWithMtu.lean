import StackWork.Tcp.ArriveWithMtu.Bounded

/-! # The work of `arrive_with_mtu`

No lemma states that `arrive_with_mtu` returns under the layer's invariant
(only `Takes::arrive`, through `tcp_meets_rfc_plus`), so its work is stated
as a bound on every run that returns, as `udp_call_work` is: over lawful
storage, with the rows counting `n` and each satisfying `P`, at most
`arriveWithMtuBound` steps. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type}

theorem tcp_arrive_with_mtu_work (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {P : conn.Conn Bf Rn → Prop} {F K : Nat} (rw : Counted.ArriveRowWork mem P F K)
    (hP : ∀ i row, SlotSome mem s i row → P row) (now : U64) (below : Bl) (mtu : U32) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.arrive_with_mtu mem s now below mtu)
      (arriveWithMtuBound n.val F (Counted.belowLen below) K) :=
  tcp_arrive_with_mtu_bounded mem laws.rows hn rw hP now below mtu

end StackWork.Tcp
