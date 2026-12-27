import StackProofs.Top.Glue.PollBuilderPrePollTcpCommute

/-! # A SEND does not read the device MTU -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type}

theorem tcp_host_call_send_ignores_device_mtu
    {mem : memory.Memory TM B G C O} {s t : Tcp TM B G C O} {now : U64}
    {connection : fictionet_interface_streams.tcp.TcpName} {count : Usize} {urgent : Bool}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer}
    (ran : Tcp.host_call mem s now (.SendWritten connection count urgent) = ok (answer, t)) (m : U32) :
    t.device_mtu = s.device_mtu ∧
    Tcp.host_call mem { s with device_mtu := m } now (.SendWritten connection count urgent) =
      ok (answer, { t with device_mtu := m }) := by
  rw [TcpEffect.Tcp.host_call_eq] at ran ⊢
  obtain ⟨⟨now1, s1⟩, clock, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨same, clock'⟩ := step_clock_ignores_device_mtu (m := m) clock
  rw [clock', Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only at ran ⊢
  unfold Tcp.host_send at ran ⊢
  obtain ⟨⟨found, back⟩, row, ran⟩ := Library.bind_ok_inv ran
  rw [row, Std.bind_ok]
  simp only [Std.uncurry_apply_pair] at ran ⊢
  cases found with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨same, rfl⟩
  | some conn =>
    dsimp only at ran ⊢
    obtain ⟨named, matched, ran⟩ := Library.bind_ok_inv ran
    rw [matched, Std.bind_ok]
    cases named with
    | false =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact ⟨same, rfl⟩
    | true =>
      simp only [↓reduceIte] at ran ⊢
      obtain ⟨at_, later, ran⟩ := Library.bind_ok_inv ran
      rw [later, Std.bind_ok]
      obtain ⟨⟨result, sent⟩, send, ran⟩ := Library.bind_ok_inv ran
      rw [send, Std.bind_ok]
      simp only [Std.uncurry_apply_pair] at ran ⊢
      cases result with
      | Ok _ =>
        simp only [TcpEffect.text_untimed_eq, Std.bind_ok] at ran ⊢
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
        exact ⟨same, rfl⟩
      | Err e =>
        dsimp only at ran ⊢
        obtain ⟨error, read, ran⟩ := Library.bind_ok_inv ran
        rw [read, Std.bind_ok]
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
        exact ⟨same, rfl⟩

#print axioms tcp_host_call_send_ignores_device_mtu

end StackGlue.Poll
