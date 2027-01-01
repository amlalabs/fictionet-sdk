import TcpWork.Calls.TcpInstsFictionetCoreLayerLayerNoUnitIpSendU32LeadingSendRefusalUnsent
import StackWork.Tcp.Facts.Owed
import StackWork.Tcp.Facts.RowReads
import StackWork.Tcp.Bounds

/-! # The work of `unsent`, bounded

`unsent` drops the segment `prepare` chose: an owed reset, or the chosen
row updated as if sent and then refused (`Tcp.unsent_chosen.work`). Under the
invariant the row's flight table and scoreboard fit their `F` and `R` places
(`read_flight_le`, `read_sacked_le`). -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem tcp_unsent_bounded {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {l : _} {h : _}
    (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) {F R : Nat}
    (hF : ∀ i row, SlotSome mem s i row → flightPlaces (runsLaw laws) row.flight ≤ F)
    (hR : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.sacked.rows).length ≤ R) (now : U64) (why : fictionet_interface_datagrams.SendRefusal) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent mem s now why)
      (unsentBound ((owedLaw laws).view s.owed).length F R) := by
  refine (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent.work mem laws s (read_flight_le inv hn hF) (read_sacked_le inv hn hR)
    (owed_places_mut laws s.owed) now why).mono ?_
  unfold unsentBound
  bound_le

end StackWork.Tcp
