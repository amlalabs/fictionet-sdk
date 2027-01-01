import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveRead
import StackProofs.Top.Glue.PollTcpReadInPlace
import StackProofs.Top.Glue.PollTcpRowReads
import StackProofs.Top.Glue.PollTcpConsumeBuffer
import StackProofs.Top.Glue.PollTcpTableHostKept
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_slice
import StackProofs.Effect.Sockets.TcpReadInto

/-! # What `recv_slice` answers, and what it leaves

It answers as `peek_slice` does: exactly `min out.length unread` octets, the next ones,
on a row in any state, and the end only once none is unread. Unlike `peek_slice` it
takes them: the row keeps the rest, in order. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The octets an answer took. -/
def tcpTaken : core.result.Result Usize sockets.tcp.RecvError → Nat
  | .Ok count => count.val
  | .Err _ => 0

variable (tcp) in
/-- The row at `slot` after an answer: what it held unread, without the octets taken. -/
def TcpRestUnread (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) (next : TcpSocks) (slot : Usize)
    (row : conn.Conn B G) (answer : core.result.Result Usize sockets.tcp.RecvError) : Prop :=
  ∃ after, layer.Rows.row TcpRows next.host.rows slot = ok (some after) ∧
    RingWf (bufLaw laws) after.recv_buffer ∧
    ringBytes (bufLaw laws) after.recv_buffer = (ringBytes (bufLaw laws) row.recv_buffer).drop (tcpTaken answer)

private theorem read_into_live (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table next : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (received : RingWf (bufLaw laws) row.recv_buffer)
    (unread : row.recv_buffer.len ≠ 0#usize)
    {out written : Slice U8} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.read_into tcp table slot out = ok (answer, next, written)) :
    TcpLivePeekSlice (bufLaw laws) row out answer written ∧ TcpRestUnread tcp laws next slot row answer := by
  have law : RowsLawful TcpRows := laws.rows
  obtain ⟨said, read, told⟩ := (StackEffect.tcpSockets_read_into_effect.mp run).answered
  generalize hosted : next.host = host at read
  cases tcp_read_recv_at_outcome law (bufLaw laws) (fun found there _ => by
    obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans at_.rowAt)); exact received) read with
  | took found row1 back first second _ count place owned ready counted some_ bytes consumed =>
    obtain rfl := Option.some.inj (Library.ok_inj ((rowsLawful_row_of_row_mut law place).symm.trans at_.rowAt))
    have octets : first.val ++ second.val = ringBytes (bufLaw laws) found.recv_buffer := by
      obtain ⟨a, b, front, octets⟩ := ring_front_spec (bufLaw laws) found.recv_buffer received
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (front.symm.trans ready)
      exact octets
    obtain ⟨_, writes⟩ := law.2.1 table.host.rows slot found back place row1
    obtain ⟨wf, _, rest⟩ := consume_recv_buffer (bufLaw laws) received consumed
    have kept : layer.Rows.row TcpRows (back (some row1)) slot = ok (some row1) := by simpa using writes slot
    obtain rfl := told
    refine ⟨.copied count written unread counted (by rw [bytes, octets]), row1, by rw [hosted]; exact kept, wf, ?_⟩
    rw [rest, show tcpTaken (.Ok count) = count.val from rfl]
    congr 1; omega
  | kept rows _ same nothing =>
    have after : ∀ {answer'}, tcpTaken answer' = 0 → TcpRestUnread tcp laws next slot row answer' :=
      fun none_ => ⟨row, by rw [hosted]; exact (same.row slot).trans at_.rowAt, received, by rw [none_, List.drop_zero]⟩
    cases nothing with
    | absent gone => exact absurd (gone row at_.rowAt) (by rw [at_.owned]; decide)
    | noRoom found there _ room =>
      obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans at_.rowAt))
      obtain rfl := told
      refine ⟨.copied 0#usize _ unread ?_ ?_, after rfl⟩
      · rw [room]; exact (Nat.zero_min _).symm
      · simp
    | empty found there none_ =>
      obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans at_.rowAt))
      exact absurd none_ unread

/-- A read of a connection with no octet unread changes nothing and answers what `recv_empty` says. -/
theorem TcpLiveAt.recv_slice_empty {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} {row : conn.Conn B G} (at_ : TcpLiveAt tcp table handle slot entry row)
    (none_ : row.recv_buffer.len = 0#usize) (out : Slice U8) :
    ∃ error, sockets.tcp_data.TcpSockets.recv_slice tcp table handle out = ok (.Err error, table, out) ∧
      TcpNothingUnread row error := by
  obtain ⟨error, ended, why⟩ := at_.recv_empty none_
  refine ⟨error, ?_, why⟩
  unfold sockets.tcp_data.TcpSockets.recv_slice
  simp [at_.selected, tcp_row_ready_eq at_.rowAt, none_, at_.recv_name, core.result.Result.Insts.CoreOpsTry.branch, ended]

theorem tcpSockets_recv_slice_live (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table next : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (received : RingWf (bufLaw laws) row.recv_buffer)
    {out written : Slice U8} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.recv_slice tcp table handle out = ok (answer, next, written)) :
    TcpLivePeekSlice (bufLaw laws) row out answer written ∧ TcpRestUnread tcp laws next slot row answer := by
  by_cases none_ : row.recv_buffer.len = 0#usize
  · obtain ⟨error, read, why⟩ := at_.recv_slice_empty none_ out
    cases Library.ok_inj (run.symm.trans read)
    exact ⟨.refused error none_ why, row, at_.rowAt, received, rfl⟩
  · unfold sockets.tcp_data.TcpSockets.recv_slice at run
    simp only [at_.selected, tcp_row_ready_eq at_.rowAt, Std.bind_ok, decide_eq_true
      (show row.recv_buffer.len > 0#usize from Nat.pos_of_ne_zero fun zero => none_ (UScalar.eq_of_val_eq zero)),
      ↓reduceIte] at run
    exact read_into_live laws at_ received none_ run

#print axioms tcpSockets_recv_slice_live

end StackGlue.Poll
