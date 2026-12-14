import StackWork.Tcp.ArriveWithMtu.Bounded

/-! # The work of `arrive_with_mtu`

No lemma states that `arrive_with_mtu` returns under the layer's invariant
(only `Takes::arrive`, through `tcp_meets_rfc_plus`), so its work is stated
as a bound on every run that returns, as `udp_call_work` is: under the
invariant, with `n` rows, each seated row's scoreboard, early runs and
flight of at most `R`, `E` and `F` places, its send and receive buffers of
`S` and `V` octets, and `L` the length of the packet the segment arrives in,
at most `arriveWithMtuBound` steps. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem tcp_arrive_with_mtu_work {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {l : _} {h : _}
    (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (now : U64) (below : Bl)
    (mtu : U32) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {R E F : Nat}
    (hR : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.sacked.rows).length ≤ R)
    (hE : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.early.rows).length ≤ E)
    (hF : ∀ i row, SlotSome mem s i row → flightPlaces (runsLaw laws) row.flight ≤ F)
    (S V : Nat) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.arrive_with_mtu mem s now below mtu)
      (arriveWithMtuBound n.val R E F S V (Counted.belowLen below)) :=
  tcp_arrive_with_mtu_bounded inv hn hR hE hF S V now below mtu

end StackWork.Tcp
