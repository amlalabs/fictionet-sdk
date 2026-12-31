import CoreProofs.Lemmas.Loop.For
import FictionetStack.Groups.sockets_tcp_TcpSockets_memory_matches_loop
import FictionetStack.Groups.sockets_udp_UdpSockets_memory_matches_loop
import Library
import StackProofs.Effect.Sockets.TcpRows

/-! # `memory_matches` of the two tables, the one place proofs read it

The rows of a table match what its storage says when each has memory, or none has where a row takes it at the open. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O UM UE U P Rows Addr : Type}

/-- A loop over the rows that goes on while they are `Good` answers `true` when they all are. -/
private theorem loop_all {loop : Usize → Result Bool} {n : Usize} {Good : Usize → Prop}
    (done : ∀ i : Usize, ¬ i.val < n.val → loop i = ok true)
    (step : ∀ i next : Usize, i.val < n.val → i + 1#usize = ok next → (loop i = ok true ↔ Good i ∧ loop next = ok true)) :
    loop 0#usize = ok true ↔ ∀ i : Usize, i.val < n.val → Good i := by
  suffices from_ : ∀ left (start : Usize), n.val - start.val = left →
      (loop start = ok true ↔ ∀ i : Usize, start.val ≤ i.val → i.val < n.val → Good i) by
    simpa using from_ _ 0#usize rfl
  intro left
  induction left with
  | zero => exact fun start none_ => iff_of_true (done start (by omega)) fun i _ _ => absurd none_ (by omega)
  | succ left ih =>
    intro start some_
    obtain ⟨next, inc, after⟩ := Loop.loopIndex_next start n (by omega)
    rw [step start next (by omega) inc, ih next (by omega)]
    refine ⟨fun ⟨first, rest⟩ i least below => ?_, fun all => ⟨all start le_rfl (by omega), fun i _ => all i (by omega)⟩⟩
    by_cases same : i.val = start.val
    · rwa [UScalar.eq_of_val_eq same]
    · exact rest i (by omega) below

theorem tcp_memory_matches_iff {tcp : sockets.TcpMemory TM TE B G C O} {table : sockets.tcp.TcpSockets TM TE B G C O} :
    sockets.tcp.TcpSockets.memory_matches tcp table = ok true ↔
      ∃ rows, tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
          table.host.rows = ok rows ∧ ∀ i : Usize, i.val < rows.val → ∃ atOpen, tcp.AT_OPEN = ok atOpen ∧
        fictionet_layer_tcp.Tcp.has_memory tcp.fictionet_layer_tcpmemoryMemoryInst table.host i = ok !atOpen := by
  rw [sockets.tcp.TcpSockets.memory_matches, tcpSockets_rows_eq, Library.bind_eq_ok]
  refine exists_congr fun rows => and_congr_right fun _ => ?_
  refine loop_all (fun i past => ?_) (fun i next below inc => ?_)
  · rw [sockets.tcp.TcpSockets.memory_matches_loop, ite_eq_right (show ¬ i < rows from past)]
  · conv_lhs => rw [sockets.tcp.TcpSockets.memory_matches_loop, ite_eq_left (show i < rows from below), inc]
    cases fictionet_layer_tcp.Tcp.has_memory tcp.fictionet_layer_tcpmemoryMemoryInst table.host i with
    | ret has => cases tcp.AT_OPEN with
      | ret atOpen => cases has <;> cases atOpen <;> simp
      | _ => simp
    | _ => simp

theorem udp_memory_matches_iff {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {table : sockets.udp.UdpSockets UM UE U P Rows Addr} :
    sockets.udp.UdpSockets.memory_matches udp table = ok true ↔
      ∃ rows, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count table.udp.rows =
          ok rows ∧ ∀ i : Usize, i.val < rows.val → ∃ atOpen sizes, udp.AT_OPEN = ok atOpen ∧
        fictionet_layer_udp.Udp.queue_sizes udp.fictionet_layer_udpmemoryMemoryInst table.udp i = ok (some sizes) ∧
        fictionet_layer_udp.memory.QueueSizes.none sizes = ok atOpen := by
  rw [sockets.udp.UdpSockets.memory_matches, sockets.udp.UdpSockets.rows, Library.bind_eq_ok]
  refine exists_congr fun rows => and_congr_right fun _ => ?_
  refine loop_all (fun i past => ?_) (fun i next below inc => ?_)
  · rw [sockets.udp.UdpSockets.memory_matches_loop, ite_eq_right (show ¬ i < rows from past)]
  · conv_lhs => rw [sockets.udp.UdpSockets.memory_matches_loop, ite_eq_left (show i < rows from below), inc]
    cases fictionet_layer_udp.Udp.queue_sizes udp.fictionet_layer_udpmemoryMemoryInst table.udp i with
    | ret held => cases held with
      | none => simp
      | some sizes => cases is : fictionet_layer_udp.memory.QueueSizes.none sizes with
        | ret none_ => cases udp.AT_OPEN with
          | ret atOpen => cases none_ <;> cases atOpen <;> simp [is]
          | _ => simp [is]
        | _ => simp [is]
    | _ => simp

end StackEffect
