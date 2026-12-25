import StackProofs.Top.Glue.PollTcpReadInPlace
import StackProofs.Top.Glue.PollTcpTableHostKept
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Stream.Readable
import TcpLayer.Effect.Stream.ReadyOf
import TcpLayer.Effect.User.Receive
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_read_into

/-! # Octets read and consumed in one lookup are one RECEIVE of the host -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open TcpLayerStepClock (effNow stepped_eq step_clock_eq)

set_option autoImplicit false

namespace StackGlue.Poll

variable {M TE B G C O : Type}

/-- A host call at time zero reads the host's clock. -/
theorem tcp_step_clock_zero {mem : memory.Memory M B G C O} (host : Tcp M B G C O) :
    Tcp.step_clock mem host 0#u64 = ok (host.clock, host) := by
  unfold Tcp.step_clock seq.clock_at seq.FAR
  rw [ite_eq_left (by decide), Std.bind_ok]
  have none_ : ¬ (0#u64 > host.clock) := by
    intro less; change host.clock.val < (0#u64).val at less
    have : (0#u64).val = 0 := rfl
    omega
  rw [ite_eq_right none_]

/-- The clock of the table's host once a call of the table moved octets. -/
abbrev tcpCallClock (table : sockets.tcp.TcpSockets M TE B G C O) : U64 := effNow table.host table.now

/-- What `read_recv_at` took, as `readable` and RECEIVE at `now`. The row's own
clock is there already, so the call leaves it as it was. -/
theorem tcp_receive_of_read {mem : memory.Memory M B G C O}
    (law : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) {host : Tcp M B G C O}
    {now : U64} {at_ : Usize}
    {row row1 : conn.Conn B G} {back : Option (conn.Conn B G) → C} {first second : Slice U8} {count : Usize}
    (place : layer.Rows.row_mut mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows at_ = ok (some row, back))
    (owned : row.orphaned = false)
    (ready : stream.ready_of mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (first, second))
    (some_ : 0 < count.val) (held : count.val ≤ row.recv_buffer.len.val)
    (consumed : user.Conn.consume mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row count = ok row1)
    (clock : (effNow host now).val ≤ row.now.val) :
    stream.Tcp.readable mem host ⟨at_, row.generation⟩ = ok (first, second) ∧
      Tcp.host_call mem host now (.ReceiveRead ⟨at_, row.generation⟩ count) =
        ok (.Received count, { host with clock := effNow host now, rows := back (some row1) }) := by
  constructor
  · exact (TcpEffect.readable_effect _ _ _ _).mpr (.live ((TcpEffect.named_effect _ _ _ _).mpr
      (.live (rowsLawful_row_of_row_mut law place) ⟨rfl, owned⟩)) ready)
  · have later : ¬ effNow host now > row.now := fun less =>
      absurd (show row.now.val < (effNow host now).val from less) (by omega)
    have takes : (if count < row.recv_buffer.len then ok count else ok row.recv_buffer.len) = ok count := by
      by_cases less : count < row.recv_buffer.len
      · rw [ite_eq_left less]
      · rw [ite_eq_right less, show row.recv_buffer.len = count from UScalar.eq_of_val_eq (by
          have : ¬ count.val < row.recv_buffer.len.val := less
          omega)]
    have unread : row.recv_buffer.len > 0#usize := show 0 < row.recv_buffer.len.val by omega
    rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, stepped_eq, Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    unfold Tcp.host_receive
    rw [place, Std.bind_ok, Std.uncurry_apply_pair]
    have named : conn.Conn.matches_name mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row row.generation = ok true := by
      rw [conn.Conn.matches_name_eq]; simp [owned]
    have open_ : TcpEffect.receiveRefusal row = none := by
      unfold TcpEffect.receiveRefusal; rw [ite_eq_left unread]
    dsimp only
    rw [named, Std.bind_ok, ite_eq_left rfl, ite_eq_right later, Std.bind_ok]
    have waits := TcpEffect.receive_refusal_eq mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := row.now }
    rw [waits, show TcpEffect.receiveRefusal { row with now := row.now } = none from open_, Std.bind_ok]
    dsimp only
    rw [takes, Std.bind_ok, show user.Conn.consume _ _ _ _ _ count = ok row1 from consumed, Std.bind_ok]

/-- `read_into` gives the host that `read_recv_at` left, and its count. -/
theorem tcp_read_into_outcome {tcp : sockets.TcpMemory M TE B G C O} {ts ts' : sockets.tcp.TcpSockets M TE B G C O}
    {at_ : Usize} {out written : Slice U8} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.read_into tcp ts at_ out = ok (answer, ts', written)) :
    ∃ said host, stream.Tcp.read_recv_at tcp.fictionet_layer_tcpmemoryMemoryInst ts.host ts.now at_ out =
        ok (said, host, written) ∧ ts'.host = host ∧ ∀ count owes, said = .Ok (count, owes) → answer = .Ok count := by
  unfold sockets.tcp_data.TcpSockets.read_into at run
  obtain ⟨⟨said, host, out1⟩, read, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases said with
  | Err _ =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rest⟩ := Library.ok_pair_inj run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    exact ⟨_, _, read, rfl, fun _ _ h => by cases h⟩
  | Ok given =>
    obtain ⟨count, owes⟩ := given
    change (if owes = true then _ else _) = _ at run
    split at run
    · obtain ⟨_, mark, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rest⟩ := Library.ok_pair_inj run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
      exact ⟨_, _, read, tcp_mark_input_host mark, fun _ _ h => by cases h; rfl⟩
    · obtain ⟨rfl, rest⟩ := Library.ok_pair_inj run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
      exact ⟨_, _, read, rfl, fun _ _ h => by cases h; rfl⟩

#print axioms tcp_receive_of_read
#print axioms tcp_read_into_outcome

end StackGlue.Poll
