import FictionetStack.Groups.sockets_tcp_TcpSockets_settle
import Library
import TcpLayer.Top.Calls.MemoryMut

/-! `TcpSockets.settle`, the one place proofs read it. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {host next : fictionet_layer_tcp.Tcp TM B G C O} {at_ : Usize} {did : Bool}

local notation "mem(" tcp ")" => sockets.TcpMemory.fictionet_layer_tcpmemoryMemoryInst tcp

/-- The table settles the row at `at_`. Where a row takes its memory at an open, it gets memory that has no place. -/
inductive TcpSettled (tcp : sockets.TcpMemory TM TE B G C O) (host : fictionet_layer_tcp.Tcp TM B G C O) (at_ : Usize)
    (did : Bool) (next : fictionet_layer_tcp.Tcp TM B G C O) : Prop
  | keeps (keeps : tcp.AT_OPEN = ok false) (settle : fictionet_layer_tcp.Tcp.settle mem(tcp) host at_ = ok (did, next))
  | refused {rows} (gives : tcp.AT_OPEN = ok true) (memory : tcp.row_memory host.rows .NONE = ok (none, rows))
      (settle : fictionet_layer_tcp.Tcp.settle mem(tcp) { host with rows } at_ = ok (did, next))
  | gives {empty rows} (gives : tcp.AT_OPEN = ok true) (memory : tcp.row_memory host.rows .NONE = ok (some empty, rows))
      (refit : fictionet_layer_tcp.Tcp.refit mem(tcp) { host with rows } at_ empty = ok (did, next))

theorem tcpSockets_settle_iff {s b : sockets.tcp.TcpSockets TM TE B G C O} :
    sockets.tcp.TcpSockets.settle tcp s at_ = ok (did, b) ↔
      ∃ next, TcpSettled tcp s.host at_ did next ∧ b = { s with host := next } := by
  unfold sockets.tcp.TcpSockets.settle
  constructor
  · intro run
    obtain ⟨atOpen, whether, run⟩ := Library.bind_ok_inv run
    cases atOpen with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨_, .keeps whether settle, rfl⟩
    | true =>
      simp only [↓reduceIte, TcpTop.memory_mut_eq, Std.bind_ok, uncurry_apply_pair] at run
      obtain ⟨⟨_ | _, _⟩, memory, run⟩ := Library.bind_ok_inv run <;>
        obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run <;>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      · exact ⟨_, .refused whether memory settle, rfl⟩
      · exact ⟨_, .gives whether memory settle, rfl⟩
  · rintro ⟨next, ⟨whether, settle⟩ | ⟨whether, memory, settle⟩ | ⟨whether, memory, settle⟩, rfl⟩ <;>
      simp only [whether, settle, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    all_goals simp only [TcpTop.memory_mut_eq, memory, settle, Std.bind_ok, uncurry_apply_pair]

end StackEffect
