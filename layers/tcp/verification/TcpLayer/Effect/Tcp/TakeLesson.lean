import TcpLayer.Effect.Tcp.TakeGeneralLesson
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Effect.Tcp.TakeUnfiled
import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Effect.Tcp.TakePredictedStateAck
import TcpLayer.Effect.Tcp.File
import TcpLayer.Lemmas.Walk

/-! # TCP segments preserve the pending path lesson

Both the header-predicted and general receive paths leave `too_big` as
they found it. The segment path can enqueue reports and resets, but only
the separate ICMP arrival sets this slot. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.PathLesson

-- Follow a successful bind or conditional until the returned TCP state
-- is explicit. At each helper that changes TCP, keep its field equality.
set_option hygiene false in
local macro "lesson_return" : tactic => `(tactic| (
  have result := Library.ok_pair_inj run
  obtain ⟨-, rfl⟩ := result
  rfl))

set_option hygiene false in
local macro "walk_lesson " step:tacticSeq : tactic => `(tactic| (
  repeat' (first
    | $step
    | with_reducible (have bound := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := bound); split_pairs
    | with_reducible (have arms := TcpLayerWalk.ite_cases run; rcases arms with ⟨-, run⟩ | ⟨-, run⟩)
    | (simp only [Std.uncurry_apply_pair] at run)
    | (have arms := TcpLayerWalk.ite_cases run; rcases arms with ⟨-, run⟩ | ⟨-, run⟩)
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := bound); split_pairs
    | (split at run)
    | (dsimp only at run))))

variable {M B E R O : Type} (mem : memory.Memory M B E R O)

private theorem file_keeps_lesson {s t : Tcp M B E R O} {at_ bucket : Usize}
    (run : Tcp.file mem s at_ bucket = ok t) : t.too_big = s.too_big := by
  rw [file_flows_of_run mem s at_ bucket run]

private theorem predicted_state_ack_keeps_lesson {s t : Tcp M B E R O}
    {at_ : Usize} {bytes : Slice U8} {now : U64} {out : Option Arrived}
    (run : Tcp.take_predicted_state_ack mem s at_ bytes now = ok (out, t)) :
    t.too_big = s.too_big := by
  cases (Tcp.take_predicted_state_ack_effect mem s at_ bytes now _).mp run <;>
    first | rfl | (unfold predictedHost; split <;> rfl)

private theorem predicted_keeps_lesson {s t : Tcp M B E R O}
    {at_ : Usize} {bytes : Slice U8} {seq ack w3 w4 : U32}
    {offset header : Usize} {flags : U8} {window : U16} {now : U64}
    {out : Option Arrived}
    (run : Tcp.take_predicted mem s at_ bytes seq ack w3 w4 offset header flags window now =
      ok (out, t)) : t.too_big = s.too_big := by
  rw [Tcp.take_predicted_eq] at run
  walk_lesson (first
    | (have kept := predicted_state_ack_keeps_lesson mem run; exact kept.trans rfl)
    | lesson_return)

variable {s t : Tcp M B E R O} {network : fictionet_proto_tcp.segment.Network}
  {bytes : Slice U8} {syns : Syns} {now : U64} {out : Arrived}

private theorem take_unfiled_keeps_lesson
    (run : Tcp.take_unfiled mem s network bytes syns now = ok (out, t)) :
    t.too_big = s.too_big := by
  rw [Tcp.take_unfiled_eq] at run
  walk_lesson with_reducible (first
    | lesson_return
    | exact take_general_looked_keeps_lesson mem run
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, call, run⟩ := bound; split_pairs
       first
       | rw [← predicted_keeps_lesson mem call]
       | rw [← file_keeps_lesson mem call]))

private theorem take_keeps_lesson
    (run : Tcp.take mem s network bytes syns now = ok (out, t)) :
    t.too_big = s.too_big := by
  rw [Tcp.take_eq] at run
  walk_lesson with_reducible (first
    | lesson_return
    | exact take_general_looked_keeps_lesson mem run
    | exact take_unfiled_keeps_lesson mem run
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, call, run⟩ := bound; split_pairs
       first
       | rw [← step_clock_keeps_lesson mem call]
       | rw [← predicted_keeps_lesson mem call]))

private theorem take_with_ce_keeps_lesson {ce : Bool}
    (run : Tcp.take_with_ce mem s network bytes syns ce now = ok (out, t)) :
    t.too_big = s.too_big := by
  rw [TcpLayerTakeWithCe.take_with_ce_eq] at run
  split at run
  · exact take_general_with_mtu_keeps_lesson mem run
  · exact take_keeps_lesson mem run

private theorem take_cookie_ack_keeps_lesson {ce : Bool} {mtu : U32}
    (run : Tcp.take_cookie_ack mem s network bytes syns ce now mtu = ok (out, t)) :
    t.too_big = s.too_big := by
  rw [Tcp.take_cookie_ack_eq] at run
  split at run
  · exact take_with_ce_keeps_lesson mem run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact take_with_ce_keeps_lesson mem run
    · split at run
      · exact take_general_with_mtu_keeps_lesson mem run
      · obtain ⟨⟨_, _⟩, taken, finish⟩ := Library.bind_ok_inv run
        have kept := take_keeps_lesson mem taken
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj finish
        exact kept

/-- A TCP segment preserves the pending path lesson at any device MTU. -/
theorem take_with_mtu_keeps_lesson {ce : Bool} {mtu : U32}
    (run : Tcp.take_with_mtu mem s network bytes syns ce now mtu = ok (out, t)) :
    t.too_big = s.too_big := by
  rw [Tcp.take_with_mtu_eq] at run
  split at run
  · exact take_with_ce_keeps_lesson mem run
  · try dsimp only at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · split at run
        · exact take_with_ce_keeps_lesson mem run
        · exact take_cookie_ack_keeps_lesson mem run
      · exact take_general_with_mtu_keeps_lesson mem run
    · exact take_general_with_mtu_keeps_lesson mem run

/-- The typed TCP arrival preserves the pending lesson for a segment. -/
theorem arrives_transport_keeps_lesson {protocol : U8}
    {packet : fictionet_interface_datagrams.Datagram (Slice U8)} {answer : _}
    (run : (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).arrive s now (.Upward (.Transport protocol packet)) = ok (answer, t)) :
    t.too_big = s.too_big := by
  rw [Tcp.takes_arrive_transport_eq] at run
  cases delivery : packet.delivery with
  | Broadcast | Multicast =>
    rw [delivery] at run
    obtain ⟨⟨_, _⟩, clock, finish⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj finish
    exact step_clock_keeps_lesson mem clock
  | Unicast =>
    rw [delivery] at run
    obtain ⟨group, _, run⟩ := Library.bind_ok_inv run
    cases group
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, taken, finish⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj finish
      exact take_with_mtu_keeps_lesson mem taken
    · obtain ⟨⟨_, _⟩, clock, finish⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj finish
      exact step_clock_keeps_lesson mem clock

end TcpEffect.PathLesson
