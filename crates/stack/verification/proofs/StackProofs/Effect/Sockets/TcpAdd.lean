import FictionetStack.Groups.sockets_tcp_TcpSockets_add
import Library
import StackProofs.Effect.Sockets.TcpFreeRow
import TcpLayer.Top.Calls.MemoryMut

/-! # `TcpSockets.add`, the one place proofs read it

`add` looks for a row that a new socket can have, and names it. Where a row takes its memory at an open, any free row will
do: the table grows by one when it has none, and the row gets memory of the size asked for. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "Table" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The row at `at_` was given memory with `places`: the row `add` goes on with, if any, and the host after it. -/
inductive TcpRowFitted (tcp : sockets.TcpMemory TM TE B G C O) (host : fictionet_layer_tcp.Tcp TM B G C O) (at_ : Usize)
    (places : sockets.layout.TcpPlaces) : Option Usize → fictionet_layer_tcp.Tcp TM B G C O → Prop
  /-- The storage refused the memory. -/
  | refused {rows} (memory : tcp.row_memory host.rows places = ok (none, rows)) :
      TcpRowFitted tcp host at_ places none { host with rows }
  /-- It came, and TCP took it or not. -/
  | fits {new rows did next} (memory : tcp.row_memory host.rows places = ok (some new, rows))
      (refit : fictionet_layer_tcp.Tcp.refit tcp.fictionet_layer_tcpmemoryMemoryInst { host with rows } at_ new =
        ok (did, next)) : TcpRowFitted tcp host at_ places (if did then some at_ else none) next

/-- Only the row that got the memory is gone on with. -/
theorem TcpRowFitted.row {host next : fictionet_layer_tcp.Tcp TM B G C O} {at_ row : Usize} {places found}
    (fitted : TcpRowFitted tcp host at_ places found next) (is : found = some row) : at_ = row := by
  cases fitted with
  | refused => cases is
  | fits => split at is <;> cases is; rfl

/-- `add` finds the row for a new socket, or makes one, in the table `larger`; the last table is the one after that row
got its memory, before it has a name. -/
inductive TcpRowFound (tcp : sockets.TcpMemory TM TE B G C O) (before : Table)
    (buffers : sockets.layout.TcpBuffers) : (larger : Table) → Option Usize → Table → Prop
  /-- Rows keep the memory they came with. -/
  | kept {found} (keeps : tcp.AT_OPEN = ok false)
      (looked : sockets.tcp.TcpSockets.free_row tcp before (leastFor buffers) = ok found) : TcpRowFound tcp before buffers before found before
  /-- A row was free. -/
  | free {rows at_ places found host} (gives : tcp.AT_OPEN = ok true)
      (counted : sockets.tcp.TcpSockets.rows tcp before = ok rows)
      (looked : sockets.tcp.TcpSockets.first_free tcp before = ok (some at_))
      (asked : sockets.layout.TcpPlaces.at_open buffers = ok places)
      (fitted : TcpRowFitted tcp before.host at_ places found host) : TcpRowFound tcp before buffers before found { before with host }
  /-- None was, and the table did not grow. -/
  | full {rows after} (gives : tcp.AT_OPEN = ok true)
      (counted : sockets.tcp.TcpSockets.rows tcp before = ok rows)
      (looked : sockets.tcp.TcpSockets.first_free tcp before = ok none)
      (grew : sockets.tcp.TcpSockets.grow tcp before = ok (false, after)) : TcpRowFound tcp before buffers after none after
  /-- None was, and the table has one more. -/
  | made {rows larger places found host} (gives : tcp.AT_OPEN = ok true)
      (counted : sockets.tcp.TcpSockets.rows tcp before = ok rows)
      (looked : sockets.tcp.TcpSockets.first_free tcp before = ok none)
      (grew : sockets.tcp.TcpSockets.grow tcp before = ok (true, larger))
      (asked : sockets.layout.TcpPlaces.at_open buffers = ok places)
      (fitted : TcpRowFitted tcp larger.host rows places found host) : TcpRowFound tcp before buffers larger found { larger with host }

private theorem fitted_ran {table : Table} {at_ : Usize} {places : sockets.layout.TcpPlaces} {found} {after : Table}
    (ran : (do
      let (t, back) ← fictionet_layer_tcp.Tcp.memory_mut Mem table.host
      let (memory, t1) ← tcp.row_memory t places
      match memory with
      | none => ok (none, { table with host := back t1 })
      | some memory => do
        let (did, next) ← fictionet_layer_tcp.Tcp.refit Mem (back t1) at_ memory
        if did then ok (some at_, { table with host := next }) else ok (none, { table with host := next })) =
          ok (found, after)) :
    ∃ host, TcpRowFitted tcp table.host at_ places found host ∧ after = { table with host } := by
  simp only [TcpTop.memory_mut_eq, Std.bind_ok, uncurry_apply_pair] at ran
  obtain ⟨⟨memory, rows⟩, asked, ran⟩ := Library.bind_ok_inv ran
  cases memory with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨_, .refused asked, rfl⟩
  | some new =>
    obtain ⟨⟨did, next⟩, refit, ran⟩ := Library.bind_ok_inv ran
    refine ⟨next, ?_⟩
    cases did <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran <;> exact ⟨.fits asked refit, rfl⟩

private theorem fitted_row_ran {before after : Table} {buffers found} (gives : tcp.AT_OPEN = ok true)
    (ran : sockets.tcp.TcpSockets.fitted_row tcp before buffers = ok (found, after)) :
    ∃ larger, TcpRowFound tcp before buffers larger found after := by
  unfold sockets.tcp.TcpSockets.fitted_row at ran
  obtain ⟨rows, counted, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨free, looked, ran⟩ := Library.bind_ok_inv ran
  cases free with
  | none =>
    obtain ⟨⟨more, larger⟩, grew, ran⟩ := Library.bind_ok_inv ran
    cases more with
    | false =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact ⟨_, .full gives counted looked grew⟩
    | true =>
      obtain ⟨places, asked, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨host, fitted, rfl⟩ := fitted_ran ran
      exact ⟨_, .made gives counted looked grew asked fitted⟩
  | some at_ =>
    obtain ⟨places, asked, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨host, fitted, rfl⟩ := fitted_ran ran
    exact ⟨_, .free gives counted looked asked fitted⟩

/-- What `add` did: it names the row it found, and without one it refuses. -/
theorem tcpSockets_add_ran {before after : Table} {buffers answer}
    (ran : sockets.tcp.TcpSockets.add tcp before buffers = ok (answer, after)) :
    ∃ larger found mid, TcpRowFound tcp before buffers larger found mid ∧ match found with
      | none => answer = .Err () ∧ after = mid
      | some at_ => sockets.tcp.TcpSockets.name tcp mid at_ = ok (answer, after) := by
  unfold sockets.tcp.TcpSockets.add at ran
  obtain ⟨atOpen, whether, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨mid, found⟩, looked, ran⟩ := Library.bind_ok_inv ran
  have ⟨larger, looked⟩ : ∃ larger, TcpRowFound tcp before buffers larger found mid := by
    cases atOpen with
    | false =>
      obtain ⟨_, sizes, looked⟩ := Library.bind_ok_inv looked
      cases Library.ok_inj ((tcpBuffers_sizes buffers).symm.trans sizes)
      obtain ⟨_, looked, is⟩ := Library.bind_ok_inv looked
      cases Library.ok_inj is
      exact ⟨_, .kept whether looked⟩
    | true =>
      obtain ⟨⟨_, _⟩, fitted, is⟩ := Library.bind_ok_inv looked
      cases Library.ok_inj is
      exact fitted_row_ran whether fitted
  refine ⟨larger, found, mid, looked, ?_⟩
  cases found with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨rfl, rfl⟩
  | some _ => exact ran

end StackEffect
