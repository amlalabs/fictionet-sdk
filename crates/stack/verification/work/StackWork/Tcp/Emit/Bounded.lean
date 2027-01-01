import TcpWork.Calls.TcpInstsFictionetCoreLayerLayerNoUnitIpSendU32LeadingSendRefusalEmit
import StackWork.Tcp.Facts.Owed
import StackWork.Tcp.Facts.RowReads
import StackWork.Tcp.Bounds

/-! # The work of `emit`, bounded

`emit` writes the segment `prepare` chose into `out` (`L` octets): an owed
reset, or the chosen row's segment, its text copied from the send buffer, and
the row updated as sent (`Tcp.write_chosen.work`). Under the invariant the
row's flight table, scoreboard and early runs fit their `F`, `R` and `E`
places (`read_flight_le`, `read_sacked_le`, `read_early_le`). -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem tcp_emit_bounded {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {l : _} {h : _}
    (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) {F R : Nat}
    (hF : ∀ i row, SlotSome mem s i row → flightPlaces (runsLaw laws) row.flight ≤ F)
    (hR : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.sacked.rows).length ≤ R) {E : Nat}
    (hE : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.early.rows).length ≤ E)
    (now : U64) (out : Slice U8) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s now out)
      (emitBound ((owedLaw laws).view s.owed).length F R E out.length) := by
  refine (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit.work mem laws s (read_flight_le inv hn hF) (read_sacked_le inv hn hR)
    (read_early_le inv hn hE) (owed_places_mut laws s.owed) now out).mono ?_
  unfold emitBound
  bound_le

end StackWork.Tcp
