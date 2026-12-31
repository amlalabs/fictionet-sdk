import FictionetStack.Groups.sockets_tcp_TcpSockets_give
import FictionetStack.Groups.sockets_tcp_TcpSockets_give_changed
import FictionetStack.Groups.sockets_tcp_TcpSockets_give_each
import StackProofs.Effect.CountedUserTimeout
import StackProofs.Effect.Sockets.TcpMarkInput

/-! # `TcpSockets.give` and `give_changed`: the settings a socket hands to its connection -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpSetting)

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {s b : sockets.tcp.TcpSockets TM TE B G C O} {who : TcpName}

/-- One setting is one SET of the layer. -/
theorem tcpSockets_give_ran {setting : TcpSetting} (run : sockets.tcp.TcpSockets.give tcp s who setting = ok b) :
    ∃ answer host, fictionet_layer_tcp.Tcp.host_call tcp.fictionet_layer_tcpmemoryMemoryInst s.host s.now
        (.Set who setting) = ok (answer, host) ∧
      b = { s with host, due_at := 0#u64, input := true, touched := true } := by
  unfold sockets.tcp.TcpSockets.give at run
  rw [tcpSockets_mark_input_eq, Std.bind_ok] at run
  obtain ⟨⟨answer, host⟩, called, run⟩ := Library.bind_ok_inv run
  exact ⟨answer, host, called, (Library.ok_inj run).symm⟩

/-- `give_changed` is `give` for each setting that changed: what each of these keeps, it keeps. -/
theorem tcpSockets_give_changed_keep {R : sockets.tcp.TcpSockets TM TE B G C O → sockets.tcp.TcpSockets TM TE B G C O → Prop}
    (refl : ∀ s, R s s) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (give : ∀ {a b setting}, sockets.tcp.TcpSockets.give tcp a who setting = ok b → R a b) {old new : sockets.tcp.Settings}
    (run : sockets.tcp.TcpSockets.give_changed tcp s who old new = ok b) : R s b := by
  have maybe {a b : sockets.tcp.TcpSockets TM TE B G C O} {asked : Bool} {setting : TcpSetting}
      (run : (if asked then sockets.tcp.TcpSockets.give tcp a who setting else ok a) = ok b) : R a b := by
    cases asked with
    | true => exact give run
    | false => exact Library.ok_inj run ▸ refl a
  unfold sockets.tcp.TcpSockets.give_changed at run
  obtain ⟨same, _, run⟩ := Library.bind_ok_inv run
  cases same with
  | true => exact Library.ok_inj run ▸ refl s
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    unfold sockets.tcp.TcpSockets.give_each at run
    obtain ⟨_, counted⟩ := counted_user_timeout_returns new.user_timeout_us
    simp only [counted, Std.bind_ok] at run
    obtain ⟨_, one, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, two, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, three, run⟩ := Library.bind_ok_inv run
    obtain ⟨hop, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, four, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, five, run⟩ := Library.bind_ok_inv run
    obtain ⟨algorithm, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, six, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, seven, run⟩ := Library.bind_ok_inv run
    refine trans (maybe one) (trans (maybe two) (trans (maybe three) (trans ?_ (trans (maybe five)
      (trans ?_ (trans (maybe seven) ?_))))))
    · cases hop with
      | true => exact Library.ok_inj four ▸ refl _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at four
        obtain ⟨_, _, four⟩ := Library.bind_ok_inv four
        exact give four
    · cases algorithm with
      | true => exact Library.ok_inj six ▸ refl _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at six
        obtain ⟨_, _, six⟩ := Library.bind_ok_inv six
        exact give six
    · split at run
      · obtain ⟨_, eight, run⟩ := Library.bind_ok_inv run
        exact trans (give eight) (give run)
      · exact Library.ok_inj run ▸ refl _

end StackEffect
