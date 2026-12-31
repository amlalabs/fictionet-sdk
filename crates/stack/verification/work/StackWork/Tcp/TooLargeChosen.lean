import TcpWork.Calls.TcpTooLargeChosen
import StackWork.Tcp.Facts.Owed
import StackWork.Tcp.Facts.RowReads
import StackWork.Tcp.Bounds
import FictionetLayerTcpCounted.Tcp_too_large_chosen

/-! # The work of `Tcp.too_large_chosen`

IP refused the segment `prepare` chose as too large: the chosen row's segment
size lowered to the path's and, unless that shrank it, the segment dropped
as unsent (`Tcp.too_large_chosen.work`). Under the invariant the row's flight
table and scoreboard fit their `F` and `R` places.

`MeetsRfc` does not cover this call, and no lemma on this branch states that
it returns under the invariant, so the bound is stated as UDP's `udp_new_work`
is: every run that returns takes at most `tooLargeChosenBound`. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem tcp_too_large_chosen_work {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {l : _} {h : _}
    (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) {F R : Nat}
    (hF : ∀ i row, SlotSome mem s i row → flightPlaces (runsLaw laws) row.flight ≤ F)
    (hR : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.sacked.rows).length ≤ R) (now : U64) (limit : icmp.Limit) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.too_large_chosen mem s now limit)
      (tooLargeChosenBound ((owedLaw laws).view s.owed).length F R) := by
  refine (fictionet_layer_tcp.Counted.Tcp.too_large_chosen.work mem laws.rows s
    (read_flight_le inv hn hF) (read_sacked_le inv hn hR) (owed_places_mut laws s.owed) now limit).mono ?_
  unfold tooLargeChosenBound
  bound_le

end StackWork.Tcp
