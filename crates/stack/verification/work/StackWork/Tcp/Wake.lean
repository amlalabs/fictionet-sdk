import StackWork.Tcp.Wake.Bounded
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged

/-! # The work of `wake`

Under the invariant `wake` returns (`MeetsRfc.wake`), and its counted run
takes at most `wakeBound` steps: `n` rows, each row's SACK scoreboard of
at most `R` places, flight of at most `F` places and send buffer of at most
`S` octets. -/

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

theorem tcp_wake_work {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {l : _} {h : _}
    (inv : TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu s l h) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) {R F S : Nat}
    (hR : ∀ i row, SlotSome mem s i row →
      ((runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view row.sacked.rows).length ≤ R)
    (hF : ∀ i row, SlotSome mem s i row →
      flightPlaces (runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩) row.flight ≤ F)
    (hS : ∀ i row, SlotSome mem s i row →
      ((bufLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view row.send_buffer.storage).length ≤ S) :
    ∃ out w, (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s).run = ok (out, w) ∧ w ≤ wakeBound n.val R F S := by
  obtain ⟨w0, hw0, -⟩ := (TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus mem hBuf hRuns hRows
    hOwed config key).wake inv
  obtain ⟨w, hw⟩ := (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake.erase mem s w0).mp hw0
  exact ⟨w0, w, hw, (tcp_wake_bounded inv hn hR hF hS).run_le hw⟩

end StackWork.Tcp
