import TcpWork.Calls.TcpTakesArrive
import StackWork.Tcp.Facts.ArriveSteps
import StackWork.Tcp.Facts.RowsHeld

/-! # The work of `arrive`, as a bound

Under the invariant, with each seated row's scoreboard, early runs and
flight within `R`, `E` and `F` places, the counted run of `arrive` takes at
most `arriveBound`: `n` rows, the owed ring's places, `L` the length of the packet the segment
arrives in. The row-level steps are `arrive_row_work`'s, on rows within those
places (`arrive_sized_of_inv`). -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem tcp_arrive_bounded {s : Tcp M Bf Rn Rw Ow} {l : _} {h : _}
    (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {R E F : Nat}
    (hR : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.sacked.rows).length ≤ R)
    (hE : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.early.rows).length ≤ E)
    (hF : ∀ i row, SlotSome mem s i row → flightPlaces (runsLaw laws) row.flight ≤ F)
    (S V : Nat) (now : U64)
    (below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive
      mem s now below) (arriveBound n.val ((owedLaw laws).view s.owed).length R E F S V (Counted.belowLen below)) := by
  refine (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive.work
    mem s now below laws (arrive_row_work mem R E F S V (Counted.belowLen below))
    (rowsHeld_of_slots mem laws.rows hn (arrive_sized_of_inv inv hR hE hF))
    (Nat.le_refl _) (O := ((owedLaw laws).view s.owed).length)
    (fun p lent => by rw [Library.ok_inj (((owedLaw laws).as_ref _).symm.trans lent)])).mono ?_
  unfold arriveBound
  omega

end StackWork.Tcp
