import TcpLayer.Top.Join.InPlace.Step
import TcpLayer.Lemmas.Data.Send.SendInPlace
import TcpLayer.Top.Join.ResolutionHost.ConnWaiter

/-! # A SEND on a row of the table keeps the open relation -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopDataRing
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- A SEND of octets that lie in the free room of a row, on the row itself. -/
theorem send_in_place_open
    {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    {nm : fictionet_interface_streams.tcp.TcpName} {data : Slice U8}
    {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows nm.row = ok (some row, back))
    (owned : TcpEffect.ownsName row nm.generation)
    (ran : user.Conn.send_written_urgent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row (Slice.len data) false = ok (.Ok (), row'))
    (written : ∀ lnew : Usize, lnew.val = row.send_buffer.len.val + data.val.length →
      ringBytes (bufLaw laws) { row.send_buffer with len := lnew } =
        ringBytes (bufLaw laws) row.send_buffer ++ data.val) :
    ∃ es, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu
      { s with rows := back (some row') } (log ++ es)
      (h ++ [.above (.call (.inl (.SendWritten nm (Slice.len data) false, data))),
        .up (.answer (.inl (.Taken, [])))]) :=
  related.of_in_place (.inl ⟨_, _, _, rfl⟩)
    (.of_write laws place rfl (.of_waiter (TcpEffect.send_written_urgent_keeps_waiter ran)))
    fun base _ =>
      let ⟨es, after, timed⟩ := TcpLayerTopDataSend.send_in_place_plus base place owned ran written
      ⟨es, _, after, timed, nofun⟩

#print axioms send_in_place_open

end TcpLayerTopJoin
