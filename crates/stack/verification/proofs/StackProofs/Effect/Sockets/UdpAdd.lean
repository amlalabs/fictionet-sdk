import FictionetStack.Groups.sockets_udp_UdpSockets_add
import Library
import StackProofs.Effect.Sockets.UdpSwept

/-! # `UdpSockets.add`, the one place proofs read it

`add` first frees the rows of closed sockets that have nothing left to send. Then it looks for a row that a new socket can
have, and names it. Where a row takes its queues at an open, any free row will
do: the table grows by one when it has none, and the row gets queues of the size asked for. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace StackEffect

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Table" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Layer" => fictionet_layer_udp.Udp UM U P Rows Addr

/-- The row at `at_` was given queues of the size `sizes`, if `did`: the layer after it. -/
inductive UdpRowFitted (udp : sockets.UdpMemory UM UE U P Rows Addr) (host : Layer) (at_ : Usize) (sizes : QueueSizes) :
    Bool → Layer → Prop
  /-- The storage refused them. -/
  | refused {rows} (memory : udp.row_memory host.rows sizes = ok (none, rows)) :
      UdpRowFitted udp host at_ sizes false { host with rows }
  /-- They came, and UDP took them or not. -/
  | fits {new rows did next} (memory : udp.row_memory host.rows sizes = ok (some new, rows))
      (refit : fictionet_layer_udp.Udp.refit udp.fictionet_layer_udpmemoryMemoryInst { host with rows } at_ new =
        ok (did, next)) : UdpRowFitted udp host at_ sizes did next

/-- The table with the row for a new socket on queues of the size `sizes`, where `add` finds or makes one, before that row
has a name. -/
inductive UdpRowFound (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : Table) (sizes : QueueSizes) :
    Option Usize → Table → Prop
  /-- Rows keep what they have. -/
  | kept {found} (keeps : udp.AT_OPEN = ok false) (looked : sockets.udp.UdpSockets.free_row udp before sizes = ok found) :
      UdpRowFound udp before sizes found before
  /-- A row was free. -/
  | free {at_ did host} (gives : udp.AT_OPEN = ok true)
      (looked : sockets.udp.UdpSockets.free_row udp before .NONE = ok (some at_))
      (fitted : UdpRowFitted udp before.udp at_ sizes did host) :
      UdpRowFound udp before sizes (if did then some at_ else none) { before with udp := host }
  /-- None was, and the table did not grow. -/
  | full {after} (gives : udp.AT_OPEN = ok true) (looked : sockets.udp.UdpSockets.free_row udp before .NONE = ok none)
      (grew : sockets.udp.UdpSockets.grow udp before = ok (false, after)) : UdpRowFound udp before sizes none after
  /-- None was, and the table has one more. -/
  | made {rows larger did host} (gives : udp.AT_OPEN = ok true)
      (counted : sockets.udp.UdpSockets.rows udp before = ok rows)
      (looked : sockets.udp.UdpSockets.free_row udp before .NONE = ok none)
      (grew : sockets.udp.UdpSockets.grow udp before = ok (true, larger))
      (fitted : UdpRowFitted udp larger.udp rows sizes did host) :
      UdpRowFound udp before sizes (if did then some rows else none) { larger with udp := host }

private theorem fitted_ran {table : Table} {at_ : Usize} {sizes : QueueSizes} {found} {after : Table}
    (ran : (do
      let (memory, rows) ← udp.row_memory table.udp.rows sizes
      match memory with
      | none => ok (none, { table with udp := { table.udp with rows } })
      | some memory => do
        let (did, next) ← fictionet_layer_udp.Udp.refit udp.fictionet_layer_udpmemoryMemoryInst
          { table.udp with rows } at_ memory
        if did then ok (some at_, { table with udp := next }) else ok (none, { table with udp := next })) =
          ok (found, after)) :
    ∃ did host, UdpRowFitted udp table.udp at_ sizes did host ∧ found = (if did then some at_ else none) ∧
      after = { table with udp := host } := by
  obtain ⟨⟨memory, rows⟩, asked, ran⟩ := Library.bind_ok_inv ran
  cases memory with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨false, _, .refused asked, rfl, rfl⟩
  | some new =>
    obtain ⟨⟨did, next⟩, refit, ran⟩ := Library.bind_ok_inv ran
    refine ⟨did, next, .fits asked refit, ?_⟩
    cases did <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran <;> exact ⟨rfl, rfl⟩

theorem udpSockets_fitted_row_ran {before after : Table} {sizes : QueueSizes} {found} (gives : udp.AT_OPEN = ok true)
    (ran : sockets.udp.UdpSockets.fitted_row udp before sizes = ok (found, after)) :
    UdpRowFound udp before sizes found after := by
  unfold sockets.udp.UdpSockets.fitted_row at ran
  obtain ⟨rows, counted, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨free, looked, ran⟩ := Library.bind_ok_inv ran
  cases free with
  | none =>
    obtain ⟨⟨more, larger⟩, grew, ran⟩ := Library.bind_ok_inv ran
    cases more with
    | false =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact .full gives looked grew
    | true =>
      obtain ⟨_, _, fitted, rfl, rfl⟩ := fitted_ran ran
      exact .made gives counted looked grew fitted
  | some at_ =>
    obtain ⟨_, _, fitted, rfl, rfl⟩ := fitted_ran ran
    exact .free gives looked fitted

/-- What `add` did from `before`. -/
inductive UdpAddRan (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : Table) (buffers : sockets.layout.UdpBuffers) :
    core.result.Result sockets.UdpHandle sockets.Full → Table → Prop
  /-- No socket can have queues of such a size. -/
  | misfit {sizes} (asked : sockets.layout.queue_sizes buffers = ok sizes) (unfit : QueueSizes.fit sizes = ok false) :
      UdpAddRan udp before buffers (.Err ()) before
  /-- There is no row for a new socket. -/
  | full {sizes swept after} (asked : sockets.layout.queue_sizes buffers = ok sizes) (fit : QueueSizes.fit sizes = ok true)
      (sweep : UdpSwept udp before swept) (found : UdpRowFound udp swept sizes none after) : UdpAddRan udp before buffers (.Err ()) after
  /-- There is one, and it is named. -/
  | named {sizes swept at_ mid answer after} (asked : sockets.layout.queue_sizes buffers = ok sizes)
      (fit : QueueSizes.fit sizes = ok true) (sweep : UdpSwept udp before swept)
      (found : UdpRowFound udp swept sizes (some at_) mid)
      (ran : sockets.udp.UdpSockets.name udp mid at_ = ok (answer, after)) : UdpAddRan udp before buffers answer after

theorem udpSockets_add_ran {before after : Table} {buffers} {answer}
    (ran : sockets.udp.UdpSockets.add udp before buffers = ok (answer, after)) : UdpAddRan udp before buffers answer after := by
  unfold sockets.udp.UdpSockets.add at ran
  obtain ⟨sizes, asked, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_ | _, fit, ran⟩ := Library.bind_ok_inv ran
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .misfit asked fit
  obtain ⟨swept, sweep, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨atOpen, whether, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨mid, found⟩, looked, ran⟩ := Library.bind_ok_inv ran
  have found_ : UdpRowFound udp swept sizes found mid := by
    cases atOpen with
    | false =>
      obtain ⟨_, looked, is⟩ := Library.bind_ok_inv looked
      cases Library.ok_inj is
      exact .kept whether looked
    | true =>
      obtain ⟨⟨_, _⟩, fitted, is⟩ := Library.bind_ok_inv looked
      cases Library.ok_inj is
      exact udpSockets_fitted_row_ran whether fitted
  cases found with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .full asked fit sweep found_
  | some _ => exact .named asked fit sweep found_ ran

end StackEffect
