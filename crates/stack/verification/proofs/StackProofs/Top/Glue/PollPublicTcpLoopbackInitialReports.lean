import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSetup
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Effect.Tcp.New
import TcpLayer.Effect.Conn.ResetClosedInPlace
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec

/-! # Empty reports on the actual constructor's first native TCP place -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : _root_.Ip.Calls.IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll

private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem initial_tcp_slot_reports
    {config : memory.Config}
    {arenas : memory.Arenas Unit (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run)
      (alloc.vec.Vec LoopbackTcpRow) (alloc.vec.Vec Owed)}
    {key : Array U8 32#usize} {host : AppVecTcpHost}
    (run : Tcp.new vecTcpMemory config arenas key = ok (some host))
    (slot : Usize) (row : LoopbackTcpRow)
    (present : tcpRows.row host.rows slot = ok (some row))
    (inside : ∃ count, tcpRows.count host.rows = ok count ∧ slot.val < count.val) :
    row.reports = conn.Reports.EMPTY := by
  rw [TcpEffect.Tcp.new_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Result.ok_injective run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, counted, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Result.ok_injective run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  dsimp only at run
  split at run
  · cases Result.ok_injective run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, reset, result⟩ := Library.bind_ok_inv run
    obtain rfl := Option.some.inj (Result.ok_injective result)
    obtain ⟨count, sameCount, each⟩ := inside
    obtain ⟨actualCount, resetEach⟩ := TcpLayerTopStart.reset_rows_spec
      vecTcpStorageLaws.rows counted reset
    have countEq := Result.ok_injective (sameCount.symm.trans actualCount)
    subst count
    obtain ⟨prior, _, rowReset⟩ := resetEach slot each row present
    rw [conn.Conn.reset_closed_in_place_eq] at rowReset
    obtain ⟨_, _, next⟩ := Library.bind_ok_inv rowReset
    obtain ⟨_, _, next⟩ := Library.bind_ok_inv next
    obtain ⟨_, _, next⟩ := Library.bind_ok_inv next
    obtain ⟨_, _, next⟩ := Library.bind_ok_inv next
    obtain ⟨_, _, next⟩ := Library.bind_ok_inv next
    obtain ⟨_, _, finish⟩ := Library.bind_ok_inv next
    exact (congrArg conn.Conn.reports (Result.ok_injective finish)).symm
  · cases Result.ok_injective run

private theorem row_zero (table : alloc.vec.Vec LoopbackTcpRow) :
    tcpRows.row table 0#usize = ok table.val[0]? := by
  change layer.Rows.Blanket.row (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice LoopbackTcpRow) table 0#usize = _
  unfold layer.Rows.Blanket.row
  rw [show (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow).as_ref table = ok table.slice from rfl,
    Std.bind_ok]
  rfl

private theorem row_count (table : alloc.vec.Vec LoopbackTcpRow) :
    tcpRows.count table = ok table.slice.len := by
  change layer.Rows.Blanket.count (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice LoopbackTcpRow) table = _
  unfold layer.Rows.Blanket.count
  rw [show (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow).as_ref table = ok table.slice from rfl,
    Std.bind_ok]

theorem BareIpLoopbackTcpPairFixture.closed_reports
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    (f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids stamp id tcpKey udpKey) :
    f.closedRow.reports = conn.Reports.EMPTY := by
  obtain ⟨_, native⟩ := f.tcpNew
  have rows : f.tcp0.rows = loopbackTwoTcpRows f.closedRow f.closedRow := by
    have equal := Result.ok_injective f.tcpMtu
    rw [← f.tcpRowsEq, ← equal]
  apply initial_tcp_slot_reports native 0#usize f.closedRow
  · rw [rows, row_zero]
    rfl
  · refine ⟨2#usize, ?_, by decide⟩
    rw [rows, row_count]
    rfl

theorem BareIpLoopbackTcpThreeFixture.closed_reports
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    (f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids stamp id tcpKey udpKey) :
    f.closedRow.reports = conn.Reports.EMPTY := by
  obtain ⟨_, native⟩ := f.tcpNew
  have rows : f.tcp0.rows = loopbackThreeTcpRows f.closedRow f.closedRow f.closedRow := by
    have equal := Result.ok_injective f.tcpMtu
    rw [← f.tcpRowsEq, ← equal]
  apply initial_tcp_slot_reports native 0#usize f.closedRow
  · rw [rows, row_zero]
    rfl
  · refine ⟨3#usize, ?_, by decide⟩
    rw [rows, row_count]
    rfl

theorem loopback_native_closed_passive_open_reports
    {row listen : LoopbackTcpRow} {port : U16}
    (closed : row.incarnation.state = .Closed)
    (run : user.Conn.open_passive
      vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
      vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
      vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
      vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst row port .Any 1#u64 =
      ok (.Ok (), listen)) : listen.reports = row.reports := by
  rw [TcpEffect.open_passive_eq, TcpEffect.open_passive_refusal_eq, TcpEffect.openPassiveRefusal,
    closed] at run
  dsimp only at run
  rw [Std.bind_ok, TcpEffect.reset_settings_eq, Std.bind_ok] at run
  obtain ⟨mask, refresh, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec _ _ _ _
    (TcpEffect.passiveInitialState (TcpEffect.settingsReset { row with orphaned := false }))
  rw [refresh, Std.bind_ok, TcpEffect.listen_again_eq, Std.bind_ok] at run
  exact (congrArg (fun x => x.2.reports) (Result.ok_injective run)).symm

#print axioms loopback_native_closed_passive_open_reports
#print axioms BareIpLoopbackTcpPairFixture.closed_reports
#print axioms BareIpLoopbackTcpThreeFixture.closed_reports

end StackGlue.Poll
