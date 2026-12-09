import TcpLayer.Effect.Tcp.FileLoop
import CoreProofs.Lemmas.Loop.For

/-! The filing operation changes only its table. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M B E R O : Type} (mem : memory.Memory M B E R O)
    (s : Tcp M B E R O) (at_ bucket : Usize)

private theorem file_loop_flows (free way : Usize) (out : Tcp M B E R O)
    (run : fictionet_layer_tcp.Tcp.file_loop mem s at_ bucket free way = ok out) :
    out = { s with flows := out.flows } := by
  generalize hk : FLOW_WAYS.val - way.val = k
  induction k generalizing way free with
  | zero =>
    have past : ¬ way < FLOW_WAYS := by change ¬ way.val < FLOW_WAYS.val; omega
    rw [Tcp.file_loop_eq, ite_eq_right past] at run
    by_cases space : free < FLOW_WAYS
    · rw [ite_eq_left space] at run
      obtain ⟨a, back, _, run⟩ := Library.bind_pair_ok_inv run
      obtain ⟨i, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨a1, _, run⟩ := Library.bind_ok_inv run
      obtain rfl := Result.ok_injective run
      rfl
    · rw [ite_eq_right space] at run
      obtain rfl := Result.ok_injective run
      cases s; rfl
  | succ k ih =>
    have below : way < FLOW_WAYS := by change way.val < FLOW_WAYS.val; omega
    rw [Tcp.file_loop_eq, ite_eq_left below] at run
    obtain ⟨a, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨i, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨named, _, run⟩ := Library.bind_ok_inv run
    by_cases same : named = at_
    · rw [ite_eq_left same] at run
      obtain rfl := Result.ok_injective run
      cases s; rfl
    · rw [ite_eq_right same] at run
      obtain ⟨free1, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, advance, run⟩ := Library.bind_ok_inv run
      obtain ⟨next', inc, val⟩ := Loop.loopIndex_next way FLOW_WAYS below
      rw [advance] at inc
      obtain rfl := Result.ok_injective inc
      exact ih free1 next run (by omega)

theorem file_flows_of_run {out : Tcp M B E R O}
    (run : fictionet_layer_tcp.Tcp.file mem s at_ bucket = ok out) :
    out = { s with flows := out.flows } := by
  unfold fictionet_layer_tcp.Tcp.file at run
  obtain ⟨sentinel, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain rfl := Result.ok_injective run
    cases s; rfl
  · exact file_loop_flows mem s at_ bucket FLOW_WAYS 0#usize out run

end TcpEffect
