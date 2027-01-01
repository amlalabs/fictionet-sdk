import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSetup
import TcpLayer.Effect.Ring.Reset
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Top.Calls.NewHost
import TcpLayer.Top.DeviceMtu.Write

/-! # The rows of the actual constructor's host keep nothing of a connection, and have no report -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : _root_.Ip.Calls.IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll

private theorem first_row_cleared {config : memory.Config}
    {arenas : memory.Arenas Unit (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
      (alloc.vec.Vec Owed)}
    {key : Array U8 32#usize} {tcp host : AppVecTcpHost} (created : Tcp.new vecTcpMemory config arenas key = ok (some tcp))
    (mtu : Tcp.set_device_mtu vecTcpMemory tcp 1500#u32 = ok host) {row : LoopbackTcpRow}
    (first : host.rows.slice.val[0]? = some row) : ∃ was, TcpTop.RowCleared vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst was row := by
  obtain rfl := TcpDeviceMtu.tcp_set_device_mtu_eq.mp mtu
  obtain ⟨was, -, cleared⟩ := (TcpTop.new_is vecTcpStorageLaws.rows created).rows 0#usize row
    ((SameVec.vec_row _ _).trans (congrArg ok first))
  exact ⟨was, cleared⟩

theorem BareIpLoopbackTcpPairFixture.closed_row
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : fictionet_core.Time} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    (f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids stamp id tcpKey udpKey) :
    ∃ was, TcpTop.RowCleared vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst was f.closedRow :=
  have ⟨_, created⟩ := f.tcpNew
  first_row_cleared created f.tcpMtu (by rw [f.tcpRowsEq]; rfl)

theorem BareIpLoopbackTcpPairFixture.closed_reports
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : fictionet_core.Time} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    (f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids stamp id tcpKey udpKey) :
    f.closedRow.reports = conn.Reports.EMPTY :=
  f.closed_row.choose_spec.reports

theorem BareIpLoopbackTcpThreeFixture.closed_row
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : fictionet_core.Time} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    (f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids stamp id tcpKey udpKey) :
    ∃ was, TcpTop.RowCleared vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst was f.closedRow :=
  have ⟨_, created⟩ := f.tcpNew
  first_row_cleared created f.tcpMtu (by rw [f.tcpRowsEq]; rfl)

theorem BareIpLoopbackTcpThreeFixture.closed_reports
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : fictionet_core.Time} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    (f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids stamp id tcpKey udpKey) :
    f.closedRow.reports = conn.Reports.EMPTY :=
  f.closed_row.choose_spec.reports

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
  rw [refresh, Std.bind_ok, TcpEffect.ring_reset_eq _ _ ((TcpLayerTopInv.bufLaw vecTcpStorageLaws).as_ref _), Std.bind_ok,
    TcpEffect.ring_reset_eq _ _ ((TcpLayerTopInv.bufLaw vecTcpStorageLaws).as_ref _), Std.bind_ok, TcpEffect.listen_again_eq, Std.bind_ok] at run
  exact (congrArg (fun x => x.2.reports) (Result.ok_injective run)).symm

#print axioms loopback_native_closed_passive_open_reports
#print axioms BareIpLoopbackTcpPairFixture.closed_reports
#print axioms BareIpLoopbackTcpThreeFixture.closed_reports

end StackGlue.Poll
