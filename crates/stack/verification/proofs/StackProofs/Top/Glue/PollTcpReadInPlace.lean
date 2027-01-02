import CoreProofs.Lemmas.RowsAgree
import StackProofs.Top.Glue.PollRowsWriteBack
import TcpLayer.Top.Calls.RingWrites
import TcpLayer.Top.Calls.Reads

/-! # What `read_recv_at` does, in every case

It reads a row's unread octets into the caller's buffer and consumes them. It gives
exactly `min out.length unread` of them, the next ones in order, from a row in any
state, CLOSED included. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open Machines.Storage
open TcpLayerStepClock (effNow)
open TcpLayerTopInv (RingWf)

set_option autoImplicit false

namespace StackGlue.Poll

variable {M B G C O : Type} {mem : memory.Memory M B G C O}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable (mem) in
/-- Why `read_recv_at` gave no octet, and what it answered. -/
inductive TcpReadNothing (host : Tcp M B G C O) (at_ : Usize) (out : Slice U8) :
    core.result.Result (Usize × Bool) fictionet_interface_streams.tcp.TcpError → Prop
  /-- No row there, or one its application gave up. -/
  | absent (gone : ∀ row, layer.Rows.row rowOps host.rows at_ = ok (some row) → row.orphaned = true) :
      TcpReadNothing host at_ out (.Err .ConnectionDoesNotExist)
  /-- Octets are unread and the caller has no room. -/
  | noRoom (row : conn.Conn B G) (place : layer.Rows.row rowOps host.rows at_ = ok (some row))
      (unread : 0 < row.recv_buffer.len.val) (none_ : out.length = 0) :
      TcpReadNothing host at_ out (.Ok (0#usize, false))
  /-- No octet is unread: zero while more may come, else the end. -/
  | empty (row : conn.Conn B G) (place : layer.Rows.row rowOps host.rows at_ = ok (some row))
      (none_ : row.recv_buffer.len = 0#usize) :
      TcpReadNothing host at_ out ((TcpTop.readEnd row).elim (.Ok (0#usize, false)) .Err)

theorem TcpReadNothing.zero {host : Tcp M B G C O} {at_ : Usize} {out : Slice U8} {answer} {count owes}
    (nothing : TcpReadNothing mem host at_ out answer) (said : answer = .Ok (count, owes)) :
    count = 0#usize ∧ owes = false := by
  cases nothing with
  | absent _ => cases said
  | noRoom _ _ _ _ => cases said; exact ⟨rfl, rfl⟩
  | empty row _ _ =>
    cases ends : TcpTop.readEnd row <;> rw [ends] at said <;> cases said
    exact ⟨rfl, rfl⟩

variable (mem) in
/-- The outcomes of `read_recv_at`: octets taken, or the rows left as they read. -/
inductive TcpReadInPlace (host : Tcp M B G C O) (now : U64) (at_ : Usize) (out : Slice U8) :
    core.result.Result (Usize × Bool) fictionet_interface_streams.tcp.TcpError → Tcp M B G C O → Slice U8 → Prop
  | took (row row1 : conn.Conn B G) (back : Option (conn.Conn B G) → C) (first second written : Slice U8) (count : Usize)
      (place : layer.Rows.row_mut rowOps host.rows at_ = ok (some row, back)) (owned : row.orphaned = false)
      (ready : stream.ready_of mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (first, second))
      (counted : count.val = min out.length row.recv_buffer.len.val) (some_ : 0 < count.val)
      (bytes : written.val = (first.val ++ second.val).take count.val ++ out.val.drop count.val)
      (consumed : user.Conn.consume mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row count = ok row1) :
      TcpReadInPlace host now at_ out (.Ok (count, row1.owes))
        { host with clock := effNow host now, rows := back (some row1) } written
  | kept (rows : C) (answer) (same : RowsAgree rowOps rows host.rows)
      (nothing : TcpReadNothing mem host at_ out answer) :
      TcpReadInPlace host now at_ out answer { host with rows } out

theorem tcp_read_recv_at_outcome (law : RowsLawful rowOps)
    (buffers : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    {host next : Tcp M B G C O} {now : U64} {at_ : Usize} {out written : Slice U8} {answer}
    (wf : ∀ row, layer.Rows.row rowOps host.rows at_ = ok (some row) → row.orphaned = false →
      RingWf buffers row.recv_buffer)
    (run : stream.Tcp.read_recv_at mem host now at_ out = ok (answer, next, written)) :
    TcpReadInPlace mem host now at_ out answer next written := by
  obtain ⟨found, back, read, place⟩ := law.1 host.rows at_
  have same : RowsAgree rowOps (back found) host.rows := rowsLawful_row_mut_unchanged law place
  have left : ∀ {said} (_ : TcpReadNothing mem host at_ out said),
      stream.Tcp.read_recv_at mem host now at_ out = ok (said, { host with rows := back found }, out) →
      TcpReadInPlace mem host now at_ out answer next written := by
    intro said none_ ran
    obtain ⟨rfl, rest⟩ := Library.ok_pair_inj (ran.symm.trans run)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    exact .kept _ _ same none_
  by_cases gone : ∀ row, found = some row → row.orphaned = true
  · exact left (.absent fun row there => gone row (Library.ok_inj (read.symm.trans there)))
      (TcpTop.read_recv_at_absent place gone out)
  obtain ⟨row, rfl, held⟩ : ∃ row, found = some row ∧ row.orphaned = false := by
    simpa only [not_forall, exists_prop, Bool.not_eq_true] using gone
  rcases Nat.eq_zero_or_pos row.recv_buffer.len.val with zero | unread
  · have none_ : row.recv_buffer.len = 0#usize := UScalar.eq_of_val_eq zero
    exact left (.empty row read none_) (TcpTop.read_recv_at_nothing place held none_ out)
  rcases Nat.eq_zero_or_pos out.length with none_ | room
  · exact left (.noRoom row read unread none_) (TcpTop.read_recv_at_no_room place held unread none_)
  obtain ⟨first, second, count, written', ready, counted, bytes, reads⟩ :=
    TcpTop.read_recv_at_ready buffers place held (wf row read held) unread room
  obtain ⟨row1, consumed, run⟩ := Library.bind_ok_inv (reads.symm.trans run)
  obtain ⟨rfl, rest⟩ := Library.ok_pair_inj run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
  have some_ : 0 < count.val := by omega
  exact .took row row1 back first second _ count place held ready counted some_ bytes
    (TcpTop.user_conn_consume_eq_nonempty some_ (by omega) consumed)

#print axioms tcp_read_recv_at_outcome

end StackGlue.Poll
