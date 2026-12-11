import StackWork.Tcp.Arrive.Bounded
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged

/-! # The work of `arrive`

Under the layer's invariant, `arrive` returns (`tcp_meets_rfc_plus`), and its
counted run takes at most `arriveBound` steps: `n` rows, `F` the flight's
groups, `L` the length of the packet the segment arrives in, `K` the
row-level work (`ArriveRowWork`: the row step, a SYN cookie's accept and
seat, SND.UNA's advance), for rows satisfying `P`. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type}

theorem tcp_arrive_work (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hOwed : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (key : Std.Array U8 32#usize) {cookieKey : Option TcpCookieKey}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (inv : TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey s l h)
    {n : Usize} (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {P : conn.Conn Bf Rn → Prop} {F K : Nat} (rw : Counted.ArriveRowWork mem P F K)
    (hP : ∀ i row, SlotSome mem s i row → P row) (now : U64) (below : Bl) :
    ∃ out w, (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem s now below).run = ok (out, w) ∧
      w ≤ arriveBound n.val F (Counted.belowLen below) K := by
  obtain ⟨a, s', hok, -⟩ := (TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus
    (cookieKey := cookieKey) mem hBuf hRuns hRows hOwed config key).arrive now below inv
  obtain ⟨w, hw⟩ := (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive.erase
    mem s now below (a, s')).mp hok
  exact ⟨(a, s'), w, hw, (tcp_arrive_bounded mem hRows hn rw hP now below).run_le hw⟩

end StackWork.Tcp
