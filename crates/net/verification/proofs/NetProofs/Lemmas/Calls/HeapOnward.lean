import NetProofs.Acceptance.HeapProfile
import NetProofs.Lemmas.Calls.Between
import NetProofs.Lemmas.Calls.GrowTcp
import StackProofs.Top.Accept.ListenerLaterOwed
import StackProofs.Top.Accept.ListenerStepKeeps
import StackProofs.Top.Accept.TcpAddDenied
import StackProofs.Top.Glue.PollTcpNextWritten

/-! # What the heap refused, over the steps of a call on a listener

It never refused fewer requests after a step than before it, the table is no shorter, and as long where no memory comes
later, and TCP takes no name back (`HeapOnward`). So where one step found no place for a socket (`add_no_place`), the whole call did. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept NetCalls SameVec

set_option autoImplicit false

namespace NetAccept

variable {A G D : Type} {acquire : Bool} {driver : device.Device D} {later : fictionet_net.iface.heap.Heap G A}
  {grows : Grows later} {refusals : G → Nat}

local notation "Here" => heapOf acquire driver grows

structure HeapOnward (one two : (Here).TcpTable) : Prop where
  refused : ∀ {refusals : G → Nat}, CountsRefusals later refusals → refusals one.host.rows.heap ≤ refusals two.host.rows.heap
  rows : one.entries.written.len.val ≤ two.entries.written.len.val
  stays : later.LATER = ok false → two.entries.written.len = one.entries.written.len
  names : one.host.generation.val ≤ two.host.generation.val

theorem HeapOnward.refl (one : (Here).TcpTable) : HeapOnward one one := ⟨fun _ => le_rfl, le_rfl, fun _ => rfl, le_rfl⟩

theorem HeapOnward.trans {one two three : (Here).TcpTable} (first : HeapOnward one two)
    (second : HeapOnward two three) : HeapOnward one three :=
  ⟨fun counts => (first.refused counts).trans (second.refused counts), first.rows.trans second.rows,
    fun keeps => (second.stays keeps).trans (first.stays keeps), first.names.trans second.names⟩

private theorem heap_written (g : G) :
    TcpTop.WritesKeep (ownedTcp later).fictionet_layer_tcpmemoryMemoryInst (·.heap = g) :=
  fun lent held new => (on_heap_write_heap new lent).trans held

private theorem grow_refused (counts : CountsRefusals later refusals) {before after : (Here).TcpTable} {more : Bool}
    (ran : sockets.tcp.TcpSockets.grow (ownedTcp later) before = ok (more, after)) :
    refusals before.host.rows.heap ≤ refusals after.host.rows.heap := by
  obtain ran | ⟨-, rfl, -⟩ := StackEffect.tcpSockets_grow_ran ran
  · obtain ⟨_, _, _, _, _, grew, -, -, told⟩ := grow_tcp_run (refusals := refusals) grows before.host.rows before.entries
    cases Library.ok_inj (grew.symm.trans ran)
    exact (told counts).1
  · exact le_rfl

private theorem fitted_refused (grows : Grows later) (counts : CountsRefusals later refusals) {host next at_ places found}
    (fitted : StackEffect.TcpRowFitted (ownedTcp later) host at_ places found next) :
    refusals host.rows.heap ≤ refusals next.rows.heap := by
  obtain ⟨_, _, asked, -, told, -⟩ := tcp_memory_offers (refusals := refusals) grows places host.rows.heap
  have run : (ownedTcp later).row_memory host.rows places = _ := thenOk asked rfl
  cases fitted with
  | refused ran => cases Library.ok_inj (run.symm.trans ran); exact (Nat.le_add_right _ _).trans (told counts)
  | fits ran refit =>
    cases Library.ok_inj (run.symm.trans ran)
    have kept := TcpTop.refit_rows (heap_written _) rfl (owned_tcp_lawful grows) refit
    exact ((Nat.le_add_right _ _).trans (told counts)).trans_eq (congrArg refusals kept.symm)

private theorem add_refused (counts : CountsRefusals later refusals) {ss after : (Here).Sockets} {buffers answer}
    (sized : StackEffect.TcpTableSized (ownedTcp later) ss.tcp)
    (add : sockets.SocketSet.add_tcp (ownedTcp later) (ownedUdp acquire later) ss buffers = ok (answer, after)) :
    refusals ss.tcp.host.rows.heap ≤ refusals after.tcp.host.rows.heap := by
  have laws := (Here).storage.tcpLayer
  have memory := (Here).storage.tcpMemory
  have entries := (Here).storage.tcpEntries
  obtain ⟨_, _, fitted, looked, same⟩ : ∃ larger found fitted,
      StackEffect.TcpRowFound (ownedTcp later) ss.tcp buffers larger found fitted ∧ after.tcp.host = fitted.host := by
    cases answer with
    | Ok _ =>
      obtain ⟨_, _, looked, is, -⟩ := StackEffect.add_tcp_taken laws memory entries sized add
      exact ⟨_, _, _, looked, is ▸ rfl⟩
    | Err _ =>
      obtain ⟨_, looked⟩ := StackEffect.add_tcp_refused laws memory entries sized add
      exact ⟨_, _, _, looked, rfl⟩
  rw [same]
  cases looked with
  | kept => exact le_rfl
  | free _ _ _ _ fitted => exact fitted_refused grows counts fitted
  | full _ _ _ grew => exact grow_refused counts grew
  | made _ _ _ grew _ fitted => exact (grow_refused counts grew).trans (fitted_refused grows counts fitted)

private theorem heap_steps (grows : Grows later) {at_ : Usize} : TcpStepsKeep (ownedTcp later) at_
    fun (before after : (Here).TcpTable) => after.host.rows.heap = before.host.rows.heap :=
  rows_kept_steps (Here).storage.tcpLayer (part := fictionet_net.iface.heap.OnHeap.heap) heap_written fun gives {rows : (Here).C} {_ _} asked => by
    obtain ⟨_, _, ran, -, -, same⟩ := tcp_memory_offers (refusals := fun _ => 0) grows sockets.layout.TcpPlaces.NONE rows.heap
    have run : (ownedTcp later).row_memory rows .NONE = _ := thenOk ran rfl
    cases Library.ok_inj (run.symm.trans asked)
    exact (same ⟨(owned_tcp_at_open later).symm.trans gives, rfl⟩).2

theorem Between.onward {before : (Here).State} {m : PublicModel Here}
    {ss : (Here).Sockets} (stands : Between before m)
    (step : ListenerStep (ownedTcp later) (ownedUdp acquire later) (·.tag ≠ 0#u64) before.sockets ss) :
    HeapOnward before.sockets.tcp ss.tcp where
  refused counts := by
    obtain ⟨_, _, add⟩ | kept := step.keeps (heap_steps grows) (Here).storage.tcpLayer
    · exact add_refused counts stands.table.seated.sized add
    · exact (congrArg _ kept).ge
  rows := by
    obtain ⟨call, -⟩ | ⟨_, _, _, ran, rfl⟩ := ListenerStep.call (p := Here) step
    · exact (call.tcp_entries_from stands.table (table_as_ref _) (table_as_ref _)).1
    · obtain ⟨_, read, length, -⟩ := tcpSockets_set_next_metaEq (Here).storage.tcpEntries ran _ (table_as_ref _)
      cases Library.ok_inj ((table_as_ref _).symm.trans read)
      exact length.ge
  stays keeps := by
    obtain ⟨call, -⟩ | ⟨_, _, _, ran, rfl⟩ := ListenerStep.call (p := Here) step
    · exact UScalar.eq_of_val_eq ((call.tcp_entries_from stands.table (table_as_ref _) (table_as_ref _)).2
        ((owned_tcp_at_open later).trans keeps))
    · obtain ⟨_, read, length, -⟩ := tcpSockets_set_next_metaEq (Here).storage.tcpEntries ran _ (table_as_ref _)
      cases Library.ok_inj ((table_as_ref _).symm.trans read)
      exact UScalar.eq_of_val_eq length
  names := (step.owed_grows (Here).storage.tcpLayer (Here).storage.tcpMemory (Here).storage.tcpEntries
    stands.table.seated.sized).names

theorem Between.steps_onward {before : (Here).State} {m : PublicModel Here}
    {ss : (Here).Sockets} (stands : Between before m)
    (steps : ListenerSteps (ownedTcp later) (ownedUdp acquire later) (·.tag ≠ 0#u64) before.sockets ss) :
    ∃ m, Between (before.withSockets ss) m ∧ HeapOnward before.sockets.tcp ss.tcp := by
  induction steps with
  | refl => exact ⟨m, stands, .refl _⟩
  | tail _ step ih =>
    obtain ⟨_, stands, onward⟩ := ih
    obtain ⟨⟨_, next⟩, -⟩ := Between.step (before := before.withSockets _) stands step
    exact ⟨_, next, onward.trans (Between.onward (before := before.withSockets _) stands step)⟩

/-- `add_tcp` found no place for a socket with buffers that a socket can have: the heap refused it one, or its handle or the
table's length could not be counted. -/
theorem Between.add_no_place (gives : later.LATER = ok true) (counts : CountsRefusals later refusals) {before : (Here).State}
    {m : PublicModel Here} {after : (Here).Sockets} {buffers} {e} (stands : Between before m) (fits : ¬ TcpMisfit buffers)
    (add : sockets.SocketSet.add_tcp (ownedTcp later) (ownedUdp acquire later) before.sockets buffers = ok (.Err e, after)) :
    refusals before.sockets.tcp.host.rows.heap < refusals after.tcp.host.rows.heap ∨ U32.max < after.tcp.entries.written.len.val ∨
      Usize.max ≤ after.tcp.entries.written.len.val := by
  have longer := (stands.onward (.add add)).rows
  obtain ⟨_, _, counted, read, length, -⟩ := stands.table.seated.sized
  cases Library.ok_inj ((table_as_ref before.sockets.tcp.entries).symm.trans read)
  cases Library.ok_inj ((on_heap_count _).symm.trans counted)
  have length : before.sockets.tcp.entries.written.len.val = before.sockets.tcp.host.rows.table.written.len.val := length
  obtain ⟨_, _, _, _, _, grew, -, -, why⟩ :=
    grow_tcp_run (refusals := refusals) grows before.sockets.tcp.host.rows before.sockets.tcp.entries
  cases add_tcp_denied (p := Here) stands.reached.tcpLive stands.table.toTcpRowsNumbered
      ((owned_tcp_at_open later).trans gives) add with
  | place _ no =>
    cases no with
    | place _ ran =>
      cases Library.ok_inj (grew.symm.trans ran)
      rcases (why counts).2 rfl with many | many | more
      · exact .inr (.inr ((many.trans length.ge).trans longer))
      · exact .inr (.inr (many.trans longer))
      · exact .inl more
  | unnamed _ again many =>
    cases Library.ok_inj ((on_heap_count _).symm.trans ((StackEffect.tcpSockets_rows_eq _).symm.trans again))
    exact .inr (.inl (many.trans_le (length.ge.trans longer)))
  | @memory places _ no =>
    cases no with
    | @buffers _ larger _ table ran =>
      obtain ⟨_, heap, asked, -, told, -⟩ := tcp_memory_offers (refusals := refusals) grows places larger.heap
      have run : (ownedTcp later).row_memory larger places = _ := thenOk asked rfl
      obtain ⟨rfl, is⟩ := Library.ok_pair_inj (run.symm.trans ran)
      have refused := told counts
      rw [show heap = after.tcp.host.rows.heap from congrArg (·.heap) is] at refused
      refine .inl (Nat.lt_of_le_of_lt ?_ refused)
      rcases table with rfl | ⟨_, ran⟩
      · exact le_rfl
      · cases Library.ok_inj (grew.symm.trans ran)
        exact (why counts).1
  | misfit long => exact (fits long).elim

end NetAccept
