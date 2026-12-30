import TcpLayer.Effect.RowKept.User.SendWrittenUrgent
import TcpLayer.Top.Join.InPlace.Step
import TcpLayer.Lemmas.Data.Send.SendInPlace
import TcpLayer.Top.Join.ResolutionHost.ConnWaiter

/-! # A SEND on a row of the table keeps the open relation -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopDataRing
open TcpLayerTopRowsInvPlus TcpLayerStepClock

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- A SEND of octets that lie in the free room of a row, on the row itself, at `now`. -/
theorem send_in_place_open
    {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
    (now : U64) (untimed : Bool)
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
      { s with text_untimed := untimed, clock := effNow s now, rows := back (some row') } (log ++ es)
      (h ++ [.above (.call (.inl (.SendWritten nm (Slice.len data) false, data))),
        .up (.answer (.inl (.Taken, [])))]) ∧
      (openResolutionFormWithSettle config deviceMtu key cookieKey).At
        ((openResolutionFormWithSettle config deviceMtu key cookieKey).clock log now) es ∧
      OnTime (openResolutionFormWithSettle config deviceMtu key cookieKey) log es
        ((openResolutionFormWithSettle config deviceMtu key cookieKey).clock log now)
        ((openResolutionFormWithSettle config deviceMtu key cookieKey).clock log now) ∧
      OnlyAborts (project es) :=
  have kept : RowsKept mem s { s with text_untimed := untimed, clock := effNow s now, rows := back (some row') } :=
    .of_write laws place rfl (.of_waiter (TcpEffect.send_written_urgent_keeps_waiter ran))
  related.of_in_place now (kept.taken (taken := 0))
    (TcpLayerSackInv.tablePlaces_some laws place
      (TcpRowKept.«fictionet_layer_tcp.user.Conn.send_written_urgent» (seat := default) ran).runs)
    (.of_write laws place rfl (fun _ _ => rfl) (TcpEffect.send_written_urgent_marker ran))
    fun lasting base names =>
    let ⟨es, is, after, timed, onTime⟩ := TcpLayerTopDataSend.send_in_place_plus now untimed base place owned ran written
    ⟨es, after, timed, onTime, names.of_row_step lasting base.toRel (.inl ⟨_, _, _, rfl⟩) after.toRel kept.taken
      timed (fun _ _ is => nomatch is), is ▸ .send _ _ _ _ _⟩

/-- The SEND that a live row refuses, on the row itself, at the host's clock. -/
theorem send_refused_in_place_open
    {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    {nm : fictionet_interface_streams.tcp.TcpName} {data : Slice U8}
    {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows nm.row = ok (some row, back))
    (owned : TcpEffect.ownsName row nm.generation) (live : row.state ≠ .Closed)
    {e : user.CallError} {te : fictionet_interface_streams.tcp.TcpError} (told : tcp_error_of e = ok te)
    (ran : user.Conn.send_written_urgent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row (Slice.len data) false = ok (.Err e, row')) :
    ∃ es, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu
      { s with rows := back (some row') } (log ++ es)
      (h ++ [.above (.call (.inl (.SendWritten nm (Slice.len data) false, data))),
        .up (.answer (.inl (.Refused te, [])))]) ∧
      (openResolutionFormWithSettle config deviceMtu key cookieKey).At
        ((openResolutionFormWithSettle config deviceMtu key cookieKey).clock log 0#u64) es ∧
      OnTime (openResolutionFormWithSettle config deviceMtu key cookieKey) log es
        ((openResolutionFormWithSettle config deviceMtu key cookieKey).clock log 0#u64)
        ((openResolutionFormWithSettle config deviceMtu key cookieKey).clock log 0#u64) ∧
      OnlyAborts (project es) :=
  have kept : RowsKept mem s { s with rows := back (some row') } :=
    .of_write laws place rfl (.of_waiter (TcpEffect.send_written_urgent_keeps_waiter ran))
  related.of_in_place 0#u64 (kept.taken (taken := 0))
    (TcpLayerSackInv.tablePlaces_some laws place
      (TcpRowKept.«fictionet_layer_tcp.user.Conn.send_written_urgent» (seat := default) ran).runs)
    (.of_write laws place rfl (fun _ _ => rfl) (TcpEffect.send_written_urgent_marker ran))
    fun lasting base names =>
    let ⟨es, is, after, timed, onTime⟩ := TcpLayerTopDataSend.send_refused_in_place_plus base place owned live told ran
    ⟨es, after, timed, onTime, names.of_row_step lasting base.toRel (.inl ⟨_, _, _, rfl⟩) after.toRel kept.taken
      timed (fun _ _ is => nomatch is), is ▸ .send _ _ _ _ _⟩

end TcpLayerTopJoin
