import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveRead
import StackProofs.Top.Glue.PollTcpReadInPlace
import StackProofs.Top.Glue.PollTcpRowReads
import StackProofs.Top.Glue.PollTcpConsumeBuffer
import StackProofs.Top.Glue.PollTcpTableHostKept
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_read_into
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_slice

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
    (heard : row.recv_buffer.len = 0#usize → row.incarnation.state ≠ .Listen)
    {out written : Slice U8} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.read_into tcp table slot out = ok (answer, next, written)) :
    TcpLivePeekSlice (bufLaw laws) row out answer written ∧ TcpRestUnread tcp laws next slot row answer := by
  have law : RowsLawful TcpRows := laws.rows
  unfold sockets.tcp_data.TcpSockets.read_into at run
  obtain ⟨⟨said, host, out1⟩, read, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have keeps : ∀ {table' : TcpSocks} {answer' out'}, ok (answer', table', out') = ok (answer, next, written) →
      answer = answer' ∧ next = table' ∧ written = out' := by
    intro _ _ _ same
    obtain ⟨rfl, rest⟩ := Library.ok_pair_inj same
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    exact ⟨rfl, rfl, rfl⟩
  cases tcp_read_recv_at_outcome law (bufLaw laws) (fun found there => by
    obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans at_.rowAt)); exact received) read with
  | took found row1 back first second _ count place owned ready counted some_ bytes consumed =>
    obtain rfl := Option.some.inj (Library.ok_inj ((rowsLawful_row_of_row_mut law place).symm.trans at_.rowAt))
    have unread : found.recv_buffer.len ≠ 0#usize := by
      intro none_; rw [none_] at counted; change count.val = min _ 0 at counted; omega
    have octets : first.val ++ second.val = ringBytes (bufLaw laws) found.recv_buffer := by
      obtain ⟨a, b, front, octets⟩ := ring_front_spec (bufLaw laws) found.recv_buffer received
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (front.symm.trans ready)
      exact octets
    obtain ⟨_, writes⟩ := law.2.1 table.host.rows slot found back place row1
    obtain ⟨wf, _, rest⟩ := consume_recv_buffer (bufLaw laws) received consumed
    have kept : layer.Rows.row TcpRows (back (some row1)) slot = ok (some row1) := by simpa using writes slot
    have after : ∀ host', next.host = host' → host'.rows = back (some row1) →
        TcpRestUnread tcp laws next slot found (.Ok count) := by
      intro host' same rows
      refine ⟨row1, by rw [same, rows]; exact kept, wf, ?_⟩
      rw [rest, show tcpTaken (.Ok count) = count.val from rfl]
      congr 1; omega
    change (if row1.owes = true then _ else _) = _ at run
    split at run
    · obtain ⟨marked, mark, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl, rfl⟩ := keeps run
      exact ⟨.copied count written unread counted (by rw [bytes, octets]), after _ (tcp_mark_input_host mark) rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := keeps run
      exact ⟨.copied count written unread counted (by rw [bytes, octets]), after _ rfl rfl⟩
  | kept rows _ same nothing =>
    have after : ∀ {answer'}, tcpTaken answer' = 0 → next.host = { table.host with rows } →
        TcpRestUnread tcp laws next slot row answer' := by
      intro answer' none_ host
      exact ⟨row, by rw [host]; exact (same.row slot).trans at_.rowAt, received, by rw [none_, List.drop_zero]⟩
    cases nothing with
    | absent gone => exact absurd (gone row at_.rowAt) (by rw [at_.owned]; decide)
    | noRoom found there unread room =>
      obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans at_.rowAt))
      dsimp only at run
      obtain ⟨rfl, rfl, rfl⟩ := keeps run
      refine ⟨.copied 0#usize _ ?_ ?_ ?_, after rfl rfl⟩
      · intro none_; rw [none_] at unread; exact absurd unread (lt_irrefl 0)
      · rw [room]; exact (Nat.zero_min _).symm
      · simp
    | empty found there none_ =>
      obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans at_.rowAt))
      obtain ⟨said, emptyRun, why⟩ := at_.recv_empty none_
      rw [tcp_recv_empty_eq (tcp_listens_false at_.rowAt (heard none_))
        (TcpTop.read_refusal_nothing (who := ⟨slot, found.generation⟩) at_.rowAt rfl at_.owned none_), ite_eq_right (by decide)] at emptyRun
      cases ends : TcpTop.readEnd found with
      | none =>
        rw [ends] at emptyRun run
        obtain rfl := Library.ok_inj emptyRun
        dsimp only [Option.elim] at run
        obtain ⟨rfl, rfl, rfl⟩ := keeps run
        exact ⟨.nothing none_ why, after rfl rfl⟩
      | some error =>
        rw [ends] at emptyRun run
        obtain ⟨mine, reads, emptyRun⟩ := Library.bind_ok_inv emptyRun
        obtain rfl := Library.ok_inj emptyRun
        dsimp only [Option.elim] at run
        rw [reads, Std.bind_ok] at run
        obtain ⟨rfl, rfl, rfl⟩ := keeps run
        exact ⟨.refused mine none_ why, after rfl rfl⟩

/-- `shut`: a row that took the peer's FIN is in no state open to receive, as every row of a
reached host is. -/
theorem tcpSockets_recv_slice_live (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table next : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (received : RingWf (bufLaw laws) row.recv_buffer)
    (shut : row.incarnation.recv.fin = true → ¬ TcpReceiveOpen row)
    {out written : Slice U8} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.recv_slice tcp table handle out = ok (answer, next, written)) :
    TcpLivePeekSlice (bufLaw laws) row out answer written ∧ TcpRestUnread tcp laws next slot row answer := by
  unfold sockets.tcp_data.TcpSockets.recv_slice at run
  simp only [at_.selected, Std.bind_ok] at run
  obtain ⟨ready, unread, run⟩ := Library.bind_ok_inv run
  rw [tcp_row_ready_eq at_.rowAt] at unread
  obtain rfl := Library.ok_inj unread
  split at run
  · rename_i some_
    refine read_into_live laws at_ received (fun none_ => ?_) run
    rw [none_] at some_
    exact absurd (of_decide_eq_true some_) (lt_irrefl _)
  · rename_i notReady
    have none_ : row.recv_buffer.len = 0#usize := UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos fun some_ =>
      notReady (decide_eq_true some_))
    obtain ⟨open_, mayReceive, run⟩ := Library.bind_ok_inv run
    split at run
    · rename_i isOpen
      obtain ⟨rfl, rest⟩ := Library.ok_pair_inj run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
      refine ⟨.nothing none_ ?_, row, at_.rowAt, received, rfl⟩
      unfold stream.Tcp.row_may_recv at mayReceive
      simp only [at_.rowAt, Std.bind_ok] at mayReceive
      have opens : TcpReceiveOpen row := by
        cases state : row.incarnation.state <;> simp only [state, Std.bind_ok] at mayReceive <;>
          first
          | exact .inl state
          | exact .inr (.inl state)
          | exact .inr (.inr state)
          | (exfalso; have := Library.ok_inj mayReceive; rw [isOpen] at this; simp [none_] at this)
      refine .more ?_ (.inl opens)
      rintro (fin | closing | last | waits)
      · exact shut fin opens
      all_goals rcases opens with state | state | state <;> simp_all
    · rcases tcp_recv_none_cases run with ⟨listens, rfl, rfl, rfl⟩ | ⟨other, run⟩
      · have heard : row.incarnation.state = .Listen := by
          by_contra other
          exact absurd (Library.ok_inj ((tcp_listens_false at_.rowAt other).symm.trans listens)) (by decide)
        exact ⟨.refused _ none_ (.listening heard), row, at_.rowAt, received, rfl⟩
      · refine read_into_live laws at_ received (fun _ heard => ?_) run
        exact absurd (Library.ok_inj ((tcp_listens_true at_.rowAt heard).symm.trans other)) (by decide)

#print axioms tcpSockets_recv_slice_live

end StackGlue.Poll
