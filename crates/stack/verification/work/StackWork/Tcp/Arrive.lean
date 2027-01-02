import StackWork.Tcp.Arrive.Bounded
import TcpLayer.Top.Assembly.Discharges.ArriveReturns
import TcpLayer.Top.Calls.Relation

/-! # The work of `arrive`

In every state that the public calls reach (`TcpTop.TcpRel`) `arrive` returns (`tcp_arrive_returns`), and its
counted run takes at most `arriveBound` steps: `n` rows, the owed ring's places, each seated row's
scoreboard, early runs and flight of at most `R`, `E` and `F` places, its
send and receive buffers of `S` and `V` octets, and `L` the length of the
packet the segment arrives in. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  (laws : TcpStorageLaws mem)
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem tcp_arrive_work {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {log h}
    (rel : TcpTop.TcpRel mem laws config key cookieKey deviceMtu s log h) (now : U64) (below : Bl) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {R E F : Nat}
    (hR : ∀ i row, SlotSome mem s i row →
      ((runsLaw laws).view row.sacked.rows).length ≤ R)
    (hE : ∀ i row, SlotSome mem s i row →
      ((runsLaw laws).view row.early.rows).length ≤ E)
    (hF : ∀ i row, SlotSome mem s i row →
      flightPlaces (runsLaw laws) row.flight ≤ F)
    (S V : Nat) :
    ∃ out w, (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive
      mem s now below).run = ok (out, w) ∧
      w ≤ arriveBound n.val ((owedLaw laws).view s.owed).length R E F S V (Counted.belowLen below) := by
  obtain ⟨_, _, base⟩ := rel
  obtain ⟨a, s', hok⟩ :=
    TcpLayerTopAssemblyDischarges.tcp_arrive_returns base.1 now below base.2.1.released base.leads.free
  obtain ⟨w, hw⟩ := (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive.erase
    mem s now below (a, s')).mp hok
  exact ⟨(a, s'), w, hw, (tcp_arrive_bounded base.1 hn hR hE hF S V now below).run_le hw⟩

end StackWork.Tcp
