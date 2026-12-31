import StackWork.Tcp.Unblocked.Bounded
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged

/-! # The work of `unblocked`

Under the invariant `unblocked` returns (`MeetsRfc.unblocked`), and its
counted run takes at most `unblockedBound` steps. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus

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
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem tcp_unblocked_work {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {l : _} {h : _}
    (inv : TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu s l h) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) :
    ∃ out w, (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s).run = ok (out, w) ∧ w ≤ unblockedBound n.val := by
  obtain ⟨s', hs', -⟩ := (TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus mem hBuf hRuns hRows
    hOwed config key).unblocked inv
  obtain ⟨w, hw⟩ := (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked.erase mem s s').mp hs'
  exact ⟨s', w, hw, (tcp_unblocked_bounded mem s hn).run_le hw⟩

end StackWork.Tcp
