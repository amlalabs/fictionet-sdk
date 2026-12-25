import StackProofs.Top.Glue.PollTcpTableRan
import StackProofs.Top.Glue.PollTcpTableHostKept
import StackProofs.Top.Glue.PollTcpReadInPlaceCall
import StackProofs.Top.Glue.PollTcpRecvNone
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_read_into
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_none
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_slice

/-! # `recv_slice` as the host's RECEIVE

The table copies unread octets out of the row and consumes them there, in one lookup: a
RECEIVE on the row itself (`TcpHostRan.received`), with no premise on the row's clock. When
it gives no octet it makes no call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open TcpLayerTopInv (RingWf bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}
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
    (ready : ∀ row, layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        ts.host.rows at_ = ok (some row) → RingWf (bufLaw laws) row.recv_buffer)
    (run : sockets.tcp_data.TcpSockets.read_into tcp ts at_ out = ok (answer, ts', written)) :
    ∃ calls, tcpReadIntoCalls tcp laws ts at_ out = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens false ts calls ts' := by
  obtain ⟨said, host, read, last, _⟩ := tcp_read_into_outcome run
  cases tcp_read_recv_at_outcome laws.rows (bufLaw laws) ready read with
  | kept rows _ same nothing =>
    obtain ⟨found, _, held, _⟩ := laws.rows.1 ts.host.rows at_
    refine ⟨[], ?_, ?_, .inl (by rw [last]), ((StackEffect.Kept.read_into_leaves (StackEffect.Kept.TableKept.refl _)).of_run run).clock⟩
    · cases said with
      | Err _ => simp only [tcpReadIntoCalls, read, held, Std.bind_ok]
      | Ok given =>
        obtain ⟨count, owes⟩ := given
        obtain ⟨rfl, _⟩ := nothing.zero rfl
        simp only [tcpReadIntoCalls, read, held, Std.bind_ok, ↓reduceIte]
    · rw [last]
      exact .rows (rows := rows) same (.nil _)
  | took row row1 back first second _ count place owned _ counted some_ _ consumed =>
    have held := rowsLawful_row_of_row_mut laws.rows place
    have more : ¬ count = 0#usize := by
      intro none_
      rw [none_] at some_
      exact absurd some_ (by decide)
    have ran := TcpHostRan.received rfl (laws := laws) (deviceMtu := mtu) (opens := opens) (now := ts.now)
      (host := tcpAtMtu ts.host mtu) (nm := ⟨at_, row.generation⟩) (data := tcpNoOctets) place ⟨rfl, owned⟩ some_ (by omega) consumed (.nil _)
    refine ⟨_, ?_, by rw [last]; exact ran, .inl (by rw [last]), ((StackEffect.Kept.read_into_leaves (StackEffect.Kept.TableKept.refl _)).of_run run).clock⟩
    simp only [tcpReadIntoCalls, read, held, Std.bind_ok, eq_false more, ↓reduceIte]

theorem tcp_read_into_ran {at_ : Usize} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (ready : ∀ row, layer.Rows.row
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        ts.host.rows at_ = ok (some row) → RingWf (bufLaw laws) row.recv_buffer)
    (run : sockets.tcp_data.TcpSockets.read_into tcp ts at_ out = ok (answer, ts', written)) :
    TcpTableRan tcp laws mtu opens false ts ts' := by
  obtain ⟨_, _, named⟩ := tcp_read_into_calls (laws := laws) (mtu := mtu) ready run
  exact named.ran

variable (tcp) in
/-- The host calls of `recv_slice`, read off its own path: none for a handle the table does not hold,
for a row that may still receive and has nothing ready, and for a listener; else those of `read_into`. -/
noncomputable def tcpRecvSliceCalls (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (ts : sockets.tcp.TcpSockets TM TE B G C O) (h : sockets.TcpHandle) (out : Slice U8) :
    Result (List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)) := do
  let found ← sockets.tcp.TcpSockets.row_of tcp ts h
  match found with
  | .Err _ => ok []
  | .Ok at_ =>
    let ready ← stream.Tcp.row_ready tcp.fictionet_layer_tcpmemoryMemoryInst ts.host at_
    if ready then tcpReadIntoCalls tcp laws ts at_ out
    else
      let may ← stream.Tcp.row_may_recv tcp.fictionet_layer_tcpmemoryMemoryInst ts.host at_
      if may then ok []
      else
        let listens ← sockets.tcp_data.TcpSockets.listens tcp ts at_
        if listens then ok [] else tcpReadIntoCalls tcp laws ts at_ out

/-- `recv_slice` makes the host calls `tcpRecvSliceCalls` names. -/
theorem public_tcp_recv_slice_calls {h : sockets.TcpHandle} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (ready : ∀ at_ row, layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        ts.host.rows at_ = ok (some row) → RingWf (bufLaw laws) row.recv_buffer)
    (run : sockets.tcp_data.TcpSockets.recv_slice tcp ts h out = ok (answer, ts', written)) :
    ∃ calls, tcpRecvSliceCalls tcp laws ts h out = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens false ts calls ts' := by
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
      obtain ⟨calls, named, ran⟩ := tcp_read_into_calls (laws := laws) (mtu := mtu) (ready at_) run
      exact ⟨calls, by simp only [tcpRecvSliceCalls, row, Std.bind_ok, has, eq_true yes, ↓reduceIte, named], ran⟩
    next no =>
      obtain ⟨_, may, run⟩ := Library.bind_ok_inv run
      split at run
      next waits =>
        obtain ⟨_, rest⟩ := Library.ok_pair_inj run
        obtain ⟨rfl, _⟩ := Prod.mk.inj rest
        exact ⟨[], by simp only [tcpRecvSliceCalls, row, Std.bind_ok, has, eq_false no, ↓reduceIte, may, eq_true waits],
          .refl _⟩
      next done =>
        rcases tcp_recv_none_cases run with ⟨listens, _, rfl, _⟩ | ⟨listens, run⟩
        · exact ⟨[], by simp only [tcpRecvSliceCalls, row, Std.bind_ok, has, eq_false no, ↓reduceIte, may, eq_false
          done,
            listens], .refl _⟩
        · obtain ⟨calls, named, ran⟩ := tcp_read_into_calls (laws := laws) (mtu := mtu) (ready at_) run
          exact ⟨calls, by simp only [tcpRecvSliceCalls, row, Std.bind_ok, has, eq_false no, ↓reduceIte, may, eq_false
            done,
            listens, Bool.false_eq_true, named], ran⟩

/-- `recv_slice` makes one RECEIVE of the octets it gave, or none when it gave none. -/
theorem public_tcp_recv_slice_ran {h : sockets.TcpHandle} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (ready : ∀ at_ row, layer.Rows.row
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        ts.host.rows at_ = ok (some row) → RingWf (bufLaw laws) row.recv_buffer)
    (run : sockets.tcp_data.TcpSockets.recv_slice tcp ts h out = ok (answer, ts', written)) :
    TcpTableRan tcp laws mtu opens false ts ts' := by
  obtain ⟨_, _, named⟩ := public_tcp_recv_slice_calls (laws := laws) (mtu := mtu) ready run
  exact named.ran

#print axioms public_tcp_recv_slice_calls
#print axioms public_tcp_recv_slice_ran

end StackGlue.Poll
