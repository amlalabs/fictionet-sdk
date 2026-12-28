import NetProofs.Acceptance.Sample
import NetProofs.Acceptance.RowsRead

/-! # Networks on other memory do not meet the statement

The builders here are `native` whose `build` puts other rows of TCP in the network that
`Builder::build` gave: none, as a builder that leaves out the request for them has; rows whose
receive buffer has another length; and rows whose table of sent packets' boundaries has another
length. Each is refused where the allocator gives the memory of the limits tried (`room`).

A builder that asks the allocator for other sizes and still gives the right memory is no wrong
builder by this statement: the statement says what memory the network stands on, and of the
allocator only when it refuses. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll SameVec

set_option autoImplicit false

namespace NetAccept

/-- `native`, whose `build` changes the rows of TCP in the network that `Builder::build` gave. -/
def withRows (rows : alloc.vec.Vec HeapTcpRow → alloc.vec.Vec HeapTcpRow) : Makers :=
  { native with build := fun {_ acquire R MB} driver b device now => do
      let (answer, dev) ← native.build driver b device now
      match answer with
      | .Ok net => ok (.Ok ({ net with sockets := { net.sockets with tcp := { net.sockets.tcp with
          host := { net.sockets.tcp.host with rows := rows net.sockets.tcp.host.rows } } } } :
            Network (heapOf acquire R MB driver)), dev)
      | .Err e => ok (.Err e, dev) }

/-- `f` of each row. -/
def each (f : HeapTcpRow → HeapTcpRow) (rows : alloc.vec.Vec HeapTcpRow) : alloc.vec.Vec HeapTcpRow :=
  alloc.vec.Vec.from (rows.slice.val.map f) (by rw [List.length_map]; scalar_tac)

theorem each_val (f : HeapTcpRow → HeapTcpRow) (rows : alloc.vec.Vec HeapTcpRow) :
    (each f rows).slice.val = rows.slice.val.map f :=
  alloc.vec.Vec.from_val _ _

/-- The row on a receive buffer of no octet. -/
def cut (row : HeapTcpRow) : HeapTcpRow :=
  { row with recv_buffer := { row.recv_buffer with storage := same 0#u8 0#usize } }

/-- The row with a table of sent packets' boundaries of no place. -/
def unflown (row : HeapTcpRow) : HeapTcpRow :=
  { row with flight := { row.flight with arena := some (same fictionet_layer_tcp.assemble.Run.EMPTY 0#usize) } }

/-- No row. -/
def none_ : alloc.vec.Vec HeapTcpRow := alloc.vec.Vec.from [] (by simp)

theorem none_val : none_.slice.val = [] := alloc.vec.Vec.from_val _ _

/-- The request for the rows of TCP is left out: the network has none. -/
def noRows := withRows fun _ => none_
/-- Every connection has a receive buffer of another length than asked for. -/
def shortBuffer := withRows (each cut)
/-- Every connection has a table of sent packets' boundaries of another length than the send buffer asks for. -/
def shortFlights := withRows (each unflown)

private abbrev H := heapOf false R0 M0 (quiet (bareCaps 1500#usize))

/-- The network such a builder gives has the changed rows of one. -/
private theorem with_ran {rows : alloc.vec.Vec HeapTcpRow → alloc.vec.Vec HeapTcpRow} {net : Network H}
    (run : (withRows rows).build (quiet (bareCaps 1500#usize)) (⟨plain, few⟩ : Builder false R0 M0) false ⟨0#i64⟩ =
      ok (.Ok net, false)) :
    ∃ was : alloc.vec.Vec HeapTcpRow, (net.sockets.tcp.host.rows : alloc.vec.Vec HeapTcpRow) = rows was := by
  obtain ⟨⟨was, _⟩, -, ran⟩ := Library.bind_ok_inv run
  cases was with
  | Err _ => cases (Prod.mk.inj (Library.ok_inj ran)).1
  | Ok was =>
    obtain rfl := core.result.Result.Ok.inj (Prod.mk.inj (Library.ok_inj ran)).1
    exact ⟨_, rfl⟩

/-- With room, what the statement says of the rows such a builder gives. -/
private theorem read {rows : alloc.vec.Vec HeapTcpRow → alloc.vec.Vec HeapTcpRow} (meets : NewNetworkMeets (withRows rows))
    (room : Room sizes) :
    ∃ was, (rows was).slice.val.length = sizes.tcp.connections.val ∧
      ∀ (i : Usize) (row : HeapTcpRow), (rows was).slice.val[i.val]? = some row →
        row.recv_buffer.storage.slice.val.length = sizes.tcp.receive_bytes.val ∧
        row.send_buffer.storage.slice.val.length = sizes.tcp.send_bytes.val ∧
        ∃ flights, row.flight.arena = some flights ∧ flights.slice.val.length = 2 * (sizes.tcp.send_bytes.val / 17 + 2) := by
  obtain ⟨net, run⟩ := network meets false (caps := bareCaps 1500#usize) (config := plain) (limits := few)
    (fun _ => rfl) serves_bare few_good room ⟨0#i64⟩
  obtain ⟨memory, new, start, on⟩ := started meets run
  obtain ⟨was, is⟩ := with_ran run
  have shown := rows_shown start new (congrArg (·.rows) on.tcpRows) (by rw [on.cookieKey]; rfl)
  refine ⟨was, ?_⟩
  rw [← is]
  exact shown

theorem noRows_refuted (room : Room sizes) : ¬ NewNetworkMeets noRows := by
  intro meets
  obtain ⟨_, count, -⟩ := read meets room
  rw [none_val] at count
  simp [few] at count

theorem shortBuffer_refuted (room : Room sizes) : ¬ NewNetworkMeets shortBuffer := by
  intro meets
  obtain ⟨was, count, rows⟩ := read meets room
  rw [each_val] at count rows
  cases all : was.slice.val with
  | nil => rw [all] at count; simp [few] at count
  | cons row rest =>
    obtain ⟨short, -⟩ := rows 0#usize (cut row) (by rw [all]; rfl)
    simp [cut, same_val, few] at short

theorem shortFlights_refuted (room : Room sizes) : ¬ NewNetworkMeets shortFlights := by
  intro meets
  obtain ⟨was, count, rows⟩ := read meets room
  rw [each_val] at count rows
  cases all : was.slice.val with
  | nil => rw [all] at count; simp [few] at count
  | cons row rest =>
    obtain ⟨-, -, flights, given, long⟩ := rows 0#usize (unflown row) (by rw [all]; rfl)
    obtain rfl := Option.some.inj given
    simp [same_val, few] at long

#print axioms noRows_refuted
#print axioms shortBuffer_refuted
#print axioms shortFlights_refuted

end NetAccept
