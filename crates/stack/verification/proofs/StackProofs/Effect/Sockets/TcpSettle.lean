import FictionetStack.Groups.sockets_tcp_TcpSockets_settle
import StackProofs.Effect.Sockets.TcpAdd

/-! `TcpSockets.give_memory_back` and `TcpSockets.settle`, the one place proofs read them. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {host next : fictionet_layer_tcp.Tcp TM B G C O} {at_ : Usize} {did : Bool}
  {s b : sockets.tcp.TcpSockets TM TE B G C O}

local notation "Host" => fictionet_layer_tcp.Tcp TM B G C O
local notation "mem(" tcp ")" => sockets.TcpMemory.fictionet_layer_tcpmemoryMemoryInst tcp

/-- Where a row takes its memory at an open, the table offers the row at `at_` memory that has no place, if the row has
memory. The layer takes it when the row needs its own no more. -/
inductive TcpGaveBack (tcp : sockets.TcpMemory TM TE B G C O) (host : Host) (at_ : Usize) : Host → Prop
  | keeps (whether : tcp.AT_OPEN = ok false) : TcpGaveBack tcp host at_ host
  | bare (gives : tcp.AT_OPEN = ok true) (none_ : fictionet_layer_tcp.Tcp.has_memory mem(tcp) host at_ = ok false) :
      TcpGaveBack tcp host at_ host
  | offers {found next} (gives : tcp.AT_OPEN = ok true)
      (has : fictionet_layer_tcp.Tcp.has_memory mem(tcp) host at_ = ok true)
      (fitted : TcpRowFitted tcp host at_ .NONE found next) : TcpGaveBack tcp host at_ next

/-- The table settles the row at `at_`, after the row gave back the memory it needs no more. -/
inductive TcpSettled (tcp : sockets.TcpMemory TM TE B G C O) (host : Host) (at_ : Usize) (did : Bool) (next : Host) : Prop
  | intro {mid} (back : TcpGaveBack tcp host at_ mid)
      (settle : fictionet_layer_tcp.Tcp.settle mem(tcp) mid at_ = ok (did, next))

theorem tcpSockets_give_memory_back_iff :
    sockets.tcp.TcpSockets.give_memory_back tcp s at_ = ok b ↔
      ∃ next, TcpGaveBack tcp s.host at_ next ∧ b = { s with host := next } := by
  unfold sockets.tcp.TcpSockets.give_memory_back
  constructor
  · intro run
    obtain ⟨atOpen, whether, run⟩ := Library.bind_ok_inv run
    cases atOpen with
    | false => exact ⟨_, .keeps whether, (Library.ok_inj run).symm⟩
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨has, asked, run⟩ := Library.bind_ok_inv run
      cases has with
      | false => exact ⟨_, .bare whether asked, (Library.ok_inj run).symm⟩
      | true =>
        simp only [↓reduceIte, TcpTop.memory_mut_eq, Std.bind_ok, uncurry_apply_pair] at run
        obtain ⟨⟨_ | _, _⟩, memory, run⟩ := Library.bind_ok_inv run
        · exact ⟨_, .offers whether asked (.refused memory), (Library.ok_inj run).symm⟩
        · obtain ⟨⟨_, _⟩, refit, run⟩ := Library.bind_ok_inv run
          exact ⟨_, .offers whether asked (.fits memory refit), (Library.ok_inj run).symm⟩
  · rintro ⟨next, back, rfl⟩
    cases back with
    | keeps whether => simp only [whether, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    | bare whether asked => simp only [whether, asked, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    | offers whether asked fitted =>
      cases fitted with
      | refused memory =>
        simp only [whether, asked, TcpTop.memory_mut_eq, memory, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
      | fits memory refit =>
        simp only [whether, asked, TcpTop.memory_mut_eq, memory, refit, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]

theorem tcpSockets_settle_iff :
    sockets.tcp.TcpSockets.settle tcp s at_ = ok (did, b) ↔
      ∃ next, TcpSettled tcp s.host at_ did next ∧ b = { s with host := next } := by
  unfold sockets.tcp.TcpSockets.settle
  constructor
  · intro run
    obtain ⟨_, gives, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, back, rfl⟩ := tcpSockets_give_memory_back_iff.mp gives
    obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨_, ⟨back, settle⟩, rfl⟩
  · rintro ⟨next, ⟨back, settle⟩, rfl⟩
    simp only [tcpSockets_give_memory_back_iff.mpr ⟨_, back, rfl⟩, settle, Std.bind_ok, uncurry_apply_pair]

end StackEffect
