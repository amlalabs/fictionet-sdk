import FictionetStack.Groups.sockets_tcp_TcpOptions
import StackProofs.Effect.Sockets.TcpNameAt

/-! # `TcpSockets.set_options`, the one place the calls that follow a set of options read it -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {s b : sockets.tcp.TcpSockets TM TE B G C O} {handle : sockets.TcpHandle}

/-- It changes nothing, or writes the settings of the socket's entry and gives its connection those that changed. -/
theorem tcpSockets_set_options_ran {options : sockets.tcp.TcpOptions} {answer}
    (run : sockets.tcp.TcpSockets.set_options tcp s handle options = ok (answer, b)) :
    b = s ∨ ∃ slot old new es back mid, sockets.tcp.TcpSockets.row_of tcp s handle = ok (.Ok slot) ∧
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut s.entries = ok (es, back) ∧
      mid = { s with entries := back (es.set_opt slot (es[slot]?.map fun e => { e with settings := new })) } ∧
      (b = mid ∨ ∃ who, who.row = slot ∧ sockets.tcp.TcpSockets.give_changed tcp mid who old new = ok b) := by
  unfold sockets.tcp.TcpSockets.set_options at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => exact .inl (Library.ok_pair_inj run).2.symm
  | Ok slot =>
    obtain ⟨⟨hops, invalid⟩, _, run⟩ := Library.bind_ok_inv run
    cases invalid with
    | true => exact .inl (Library.ok_pair_inj run).2.symm
    | false =>
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨old, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨delay, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨timeout, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨alive, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨es, back⟩, lent, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
      refine .inr ⟨slot, old, ⟨delay, options.timestamps, options.nagle_enabled, hops, options.tos,
        options.congestion_control, timeout, alive⟩, es, back, _, row, lent, rfl, ?_⟩
      cases here : es[slot]? <;>
      · rw [here] at run
        simp only [Std.bind_ok] at run
        obtain ⟨named, name_, run⟩ := Library.bind_ok_inv run
        cases named with
        | none => exact .inl (Library.ok_pair_inj run).2.symm
        | some who =>
          obtain ⟨_, gave, run⟩ := Library.bind_ok_inv run
          cases (Library.ok_pair_inj run).2
          exact .inr ⟨who, tcpSockets_name_at_row name_, gave⟩

end StackEffect
