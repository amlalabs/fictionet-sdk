import StackWork.Tcp.Prepare.Bounded
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged

/-! # The work of `prepare`

Under the invariant `prepare` returns (`MeetsRfc.prepare`), and its counted
run takes at most `prepareBound` steps: `n` rows, each row's SACK scoreboard
of at most `R` places, early runs of at most `E`, flight of at most `F` and
send buffer of at most `S` octets. -/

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

theorem tcp_prepare_work {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {l : _} {h : _}
    (inv : TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu s l h)
    (now : Std.U64) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {R E F S : Nat}
    (hR : ∀ i row, SlotSome mem s i row →
      ((runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view row.sacked.rows).length ≤ R)
    (hE : ∀ i row, SlotSome mem s i row →
      ((runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view row.early.rows).length ≤ E)
    (hF : ∀ i row, SlotSome mem s i row →
      flightPlaces (runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩) row.flight ≤ F)
    (hS : ∀ i row, SlotSome mem s i row →
      ((bufLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view row.send_buffer.storage).length ≤ S) :
    ∃ out w, (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now).run = ok (out, w) ∧
      w ≤ prepareBound n.val ((owedLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view s.owed).length R E F S := by
  obtain ⟨o, s', -, hp, -⟩ := (TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus mem hBuf hRuns hRows
    hOwed config key).prepare now inv
  obtain ⟨w, hw⟩ := (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare.erase mem s now (o, s')).mp hp
  exact ⟨(o, s'), w, hw, (tcp_prepare_bounded inv now hn hR hE hF hS).run_le hw⟩

end StackWork.Tcp
