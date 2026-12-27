import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Effect.Tcp.StepClock

/-! # The answer from the translated TCP ingress call

TCP consumes arrivals. Its queued connection reports are handed up by
the report pull, so the arrival itself answers `Done`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Every returning TCP arrival answers `Done`, including ICMP errors
and data that is dropped after stepping the clock. -/
theorem takes_arrive_answer_done {M B E R O : Type}
    (mem : memory.Memory M B E R O) {s next : Tcp M B E R O} {now : U64}
    {below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))}
    {answer : _}
    (run : (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).arrive s now below = ok (answer, next)) : answer = .Done := by
  dsimp only [Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple] at run
  have done {state : Tcp M B E R O} (endRun : ok (.Done, state) = ok (answer, next)) :
      answer = .Done :=
    (Prod.mk.inj (Result.ok_injective endRun)).1.symm
  cases below with
  | ProbeDue _ _ =>
    rw [Tcp.takes_arrive_eq, Tcp.arrive_slow_eq] at run
    obtain ⟨⟨_, _⟩, _, finish⟩ := Library.bind_ok_inv run
    exact done finish
  | Upward below =>
    cases below with
    | Error _ _ =>
      rw [Tcp.takes_arrive_eq, Tcp.arrive_slow_eq] at run
      obtain ⟨⟨_, _⟩, _, finish⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
      exact done finish
    | Transport protocol packet =>
      change
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem).arrive s now (.Upward (.Transport protocol packet)) = ok (answer, next) at run
      rw [Tcp.takes_arrive_transport_eq] at run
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
theorem takes_arrive_group_eq {M B E R O : Type}
    (mem : memory.Memory M B E R O) (s : Tcp M B E R O) (now : U64) (protocol : U8)
    (packet : fictionet_interface_datagrams.Datagram (Slice U8))
    (group : packet.delivery ≠ .Unicast ∨ destination_group packet.endpoints = ok true) :
    (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).arrive s now (.Upward (.Transport protocol packet)) =
      ok (.Done, { s with clock := TcpLayerStepClock.effNow s now }) := by
  rw [Tcp.takes_arrive_transport_eq]
  have stepped := TcpLayerStepClock.step_clock_eq mem s now
  rw [TcpLayerStepClock.stepped_eq] at stepped
  cases delivery : packet.delivery with
  | Broadcast | Multicast =>
    simp only [stepped, Std.bind_ok, Std.uncurry_apply_pair]
  | Unicast =>
    have groupDestination := group.resolve_left (fun wrong => wrong delivery)
    simp only [groupDestination, stepped, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]

end TcpEffect
