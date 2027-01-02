import StackProofs.Top.Glue.PollTcpTableRan
import StackProofs.Top.Glue.PollTcpTableHostKept
import StackProofs.Top.Glue.PollTcpReadInPlaceCall
import TcpLayer.Top.Calls.RanPlaces
import TcpLayer.Top.Calls.ReadAnyMtu
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_slice

/-! # `recv_slice` as the host's RECEIVE

The table copies unread octets out of the row and consumes them there, in one lookup: a
RECEIVE on the row itself (`TcpTop.CallsRan.of_read`). When it gives no octet it makes no call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open TcpLayerTopInv (bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {log : List TcpLayerTopJoin.TcpSettleEv}
  {events : List TcpLayerTopJoin.LayerEvSettle}
  {ts ts' : sockets.tcp.TcpSockets TM TE B G C O} {out written : Slice U8}

variable (tcp) in
/-- The host calls of `read_into`, read off what `read_recv_at` gave: none when it gave no octet; else
one RECEIVE of the count it gave, of the name of the row at the place, with the octets that row held
unread. -/
noncomputable def tcpReadIntoCalls (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (ts : sockets.tcp.TcpSockets TM TE B G C O) (at_ : Usize) (out : Slice U8) :
    Result (List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)) := do
  let read ← stream.Tcp.read_recv_at tcp.fictionet_layer_tcpmemoryMemoryInst ts.host ts.now at_ out
  let place ← layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
    ts.host.rows at_
  match read.1 with
  | .Err _ => ok []
  | .Ok given =>
    if given.1 = 0#usize then ok []
    else
      match place with
      | none => ok []
      | some row =>
        ok [(.inl (.ReceiveRead ⟨at_, row.generation⟩ given.1, tcpNoOctets),
          .inl (.Received given.1, TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer))]

/-- `read_into` makes the host calls `tcpReadIntoCalls` names. -/
theorem tcp_read_into_calls {at_ : Usize} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (live : TcpTop.TcpRel tcp.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey mtu (tcpAtMtu ts.host mtu) log events)
    (run : sockets.tcp_data.TcpSockets.read_into tcp ts at_ out = ok (answer, ts', written)) :
    ∃ calls, tcpReadIntoCalls tcp laws ts at_ out = ok calls ∧
      TcpTableRanCalls tcp mtu opens ts calls ts' := by
  obtain ⟨said, host, read, last, _⟩ := tcp_read_into_outcome run
  have atMtu := TcpTop.read_recv_at_any_mtu read mtu
  have clock := ((StackEffect.Kept.read_into_leaves (StackEffect.Kept.TableKept.refl _)).of_run run).clock
  have kept := TcpTop.read_recv_at_keeps_mtu read
  rw [← last] at atMtu kept
  obtain ⟨_, _, place, _⟩ := laws.rows.1 ts.host.rows at_
  cases said with
  | Err _ => exact ⟨[], by simp only [tcpReadIntoCalls, read, place, Std.bind_ok], .unread atMtu nofun (.nil _), .inl kept, clock⟩
  | Ok given =>
    obtain ⟨count, _⟩ := given
    by_cases none_ : count = 0#usize
    · exact ⟨[], by simp only [tcpReadIntoCalls, read, place, Std.bind_ok, none_, ↓reduceIte],
        .unread atMtu (fun _ _ is => by cases is; exact none_) (.nil _), .inl kept, clock⟩
    · obtain ⟨_, held, ran⟩ := TcpTop.CallsRan.of_read live tcpNoOctets atMtu none_
      dsimp only at held
      exact ⟨_, by simp only [tcpReadIntoCalls, read, held, Std.bind_ok, none_, ↓reduceIte], ran, .inl kept, clock⟩

variable (tcp) in
/-- The host calls of `recv_slice`, read off its own path: none for a handle the table does not hold
and for a row with nothing ready; else those of `read_into`. -/
noncomputable def tcpRecvSliceCalls (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (ts : sockets.tcp.TcpSockets TM TE B G C O) (h : sockets.TcpHandle) (out : Slice U8) :
    Result (List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)) := do
  let found ← sockets.tcp.TcpSockets.row_of tcp ts h
  match found with
  | .Err _ => ok []
  | .Ok at_ =>
    let ready ← stream.Tcp.row_ready tcp.fictionet_layer_tcpmemoryMemoryInst ts.host at_
    if ready then tcpReadIntoCalls tcp laws ts at_ out else ok []

/-- `recv_slice` makes the host calls `tcpRecvSliceCalls` names. -/
theorem public_tcp_recv_slice_calls {h : sockets.TcpHandle} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (live : TcpTop.TcpRel tcp.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey mtu (tcpAtMtu ts.host mtu) log events)
    (run : sockets.tcp_data.TcpSockets.recv_slice tcp ts h out = ok (answer, ts', written)) :
    ∃ calls, tcpRecvSliceCalls tcp laws ts h out = ok calls ∧
      TcpTableRanCalls tcp mtu opens ts calls ts' := by
  unfold sockets.tcp_data.TcpSockets.recv_slice at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    dsimp only at run
    obtain ⟨_, rest⟩ := Library.ok_pair_inj run
    obtain ⟨rfl, _⟩ := Prod.mk.inj rest
    exact ⟨[], by simp only [tcpRecvSliceCalls, row, Std.bind_ok], .refl _⟩
  | Ok at_ =>
    dsimp only at run
    obtain ⟨_, has, run⟩ := Library.bind_ok_inv run
    split at run
    next yes =>
      obtain ⟨calls, named, ran⟩ := tcp_read_into_calls live run
      exact ⟨calls, by simp only [tcpRecvSliceCalls, row, Std.bind_ok, has, eq_true yes, ↓reduceIte, named], ran⟩
    next no =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      refine ⟨[], by simp only [tcpRecvSliceCalls, row, Std.bind_ok, has, eq_false no, ↓reduceIte], ?_⟩
      split at run <;> obtain ⟨_, _, run⟩ := Library.bind_ok_inv run <;>
        (obtain ⟨-, rest⟩ := Library.ok_pair_inj run; obtain ⟨rfl, -⟩ := Prod.mk.inj rest; exact .refl _)

/-- `recv_slice` makes one RECEIVE of the octets it gave, or none when it gave none. -/
theorem public_tcp_recv_slice_ran {h : sockets.TcpHandle} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (live : TcpTop.TcpRel tcp.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey mtu (tcpAtMtu ts.host mtu) log events)
    (run : sockets.tcp_data.TcpSockets.recv_slice tcp ts h out = ok (answer, ts', written)) :
    TcpTableRan tcp mtu opens ts ts' := by
  obtain ⟨_, _, named⟩ := public_tcp_recv_slice_calls live run
  exact named.ran

#print axioms public_tcp_recv_slice_calls
#print axioms public_tcp_recv_slice_ran

end StackGlue.Poll
