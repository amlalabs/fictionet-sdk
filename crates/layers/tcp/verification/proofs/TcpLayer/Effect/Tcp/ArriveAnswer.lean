import TcpLayer.Effect.Tcp.ArriveReady
import TcpLayer.Effect.Tcp.StepClock

/-! # The answer from the translated TCP ingress call

TCP consumes arrivals. Its queued connection reports are handed up by
the report pull, so the arrival itself answers `Done`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Every returning TCP arrival answers `Done`, including ICMP errors
and data that is dropped after stepping the clock. -/
theorem arrive_ready_answer_done {M B E R O : Type}
    (mem : memory.Memory M B E R O) {s next : Tcp M B E R O} {now : U64}
    {below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))}
    {answer : _}
    (run : Tcp.arrive_ready mem s now below = ok (answer, next)) : answer = .Done := by
  have done {state : Tcp M B E R O} (endRun : ok (.Done, state) = ok (answer, next)) :
      answer = .Done :=
    (Prod.mk.inj (Result.ok_injective endRun)).1.symm
  cases below with
  | ProbeDue _ _ =>
    rw [Tcp.arrive_ready_eq, Tcp.arrive_slow_eq] at run
    obtain ⟨⟨_, _⟩, _, finish⟩ := Library.bind_ok_inv run
    exact done finish
  | Upward below =>
    cases below with
    | Error _ _ =>
      rw [Tcp.arrive_ready_eq, Tcp.arrive_slow_eq] at run
      obtain ⟨⟨_, _⟩, _, finish⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
      exact done finish
    | Transport protocol packet =>
      rw [Tcp.arrive_ready_transport_eq] at run
      cases delivery : packet.delivery with
      | Broadcast | Multicast =>
        rw [delivery] at run
        obtain ⟨⟨_, _⟩, _, finish⟩ := Library.bind_ok_inv run
        exact done finish
      | Unicast =>
        rw [delivery] at run
        obtain ⟨group, _, finish⟩ := Library.bind_ok_inv run
        cases group
        · obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
          obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
          obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
          obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
          obtain ⟨⟨_, _⟩, _, finish⟩ := Library.bind_ok_inv finish
          exact done finish
        · obtain ⟨⟨_, _⟩, _, finish⟩ := Library.bind_ok_inv finish
          exact done finish

/-- TCP drops a group delivery after stepping the clock. The exact
writeback therefore preserves the path lesson slot. -/
theorem arrive_ready_group_eq {M B E R O : Type}
    (mem : memory.Memory M B E R O) (s : Tcp M B E R O) (now : U64) (protocol : U8)
    (packet : fictionet_interface_datagrams.Datagram (Slice U8))
    (group : packet.delivery ≠ .Unicast ∨ destination_group packet.endpoints = ok true) :
    Tcp.arrive_ready mem s now (.Upward (.Transport protocol packet)) =
      ok (.Done, { s with clock := TcpLayerStepClock.effNow s now }) := by
  rw [Tcp.arrive_ready_transport_eq]
  have stepped := TcpLayerStepClock.step_clock_eq mem s now
  rw [TcpLayerStepClock.stepped_eq] at stepped
  cases delivery : packet.delivery with
  | Broadcast | Multicast =>
    simp only [stepped, Std.bind_ok, Std.uncurry_apply_pair]
  | Unicast =>
    have groupDestination := group.resolve_left (fun wrong => wrong delivery)
    simp only [groupDestination, stepped, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]

end TcpEffect
