import StackWork.Tcp.Arrive.Bounded
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import TcpLayer.Top.Assembly.Discharges.ArriveReturns

/-! # The work of `arrive`

Under the layer's invariant `arrive` returns (`tcp_meets_rfc_plus` on a record
with TCP's arrival evidence, `tcp_arrive_returns_off_device` on one without), and its
counted run takes at most `arriveBound` steps: `n` rows, each seated row's
scoreboard, early runs and flight of at most `R`, `E` and `F` places, its
send and receive buffers of `S` and `V` octets, and `L` the length of the
packet the segment arrives in. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  (hBuf : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst)
  (hRuns : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst)
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
  (hOwed : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst)
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem tcp_arrive_work {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (inv : TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu s l h)
    (now : U64) (below : Bl) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {R E F : Nat}
    (hR : ∀ i row, SlotSome mem s i row →
      ((runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view row.sacked.rows).length ≤ R)
    (hE : ∀ i row, SlotSome mem s i row →
      ((runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view row.early.rows).length ≤ E)
    (hF : ∀ i row, SlotSome mem s i row →
      flightPlaces (runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩) row.flight ≤ F)
    (S V : Nat) :
    ∃ out w, (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem s now below).run = ok (out, w) ∧
      w ≤ arriveBound n.val R E F S V (Counted.belowLen below) := by
  obtain ⟨a, s', hok⟩ : ∃ a s', (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).arrive s now below = ok (a, s') := by
    by_cases evidence : tcpArrivalEvidence deviceMtu below
    swap
    · exact TcpLayerTopAssemblyDischarges.tcp_arrive_returns_off_device inv now below evidence
    obtain ⟨a, s', hok, -⟩ := (TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus
      (cookieKey := cookieKey) (deviceMtu := deviceMtu) mem hBuf hRuns hRows hOwed config key).arrive now below inv evidence
    exact ⟨a, s', hok⟩
  obtain ⟨w, hw⟩ := (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive.erase
    mem s now below (a, s')).mp hok
  exact ⟨(a, s'), w, hw, (tcp_arrive_bounded inv hn hR hE hF S V now below).run_le hw⟩

end StackWork.Tcp
