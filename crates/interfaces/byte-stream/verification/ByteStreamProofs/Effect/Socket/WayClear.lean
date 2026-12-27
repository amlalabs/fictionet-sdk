module

public import ByteStreamProofs.Effect.Socket.ResultBind
import all FictionetInterfaceByteStream.Groups.socket_Way_clear_loop_body

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket
  fictionet_interface_byte_stream.buffers

set_option autoImplicit false

namespace SocketEffect

variable {B : Type} {N : Usize}

/-- Each constructor records one queue pop while clearing a direction. -/
inductive WayClears (inst : core.convert.AsRef B (Slice U8)) :
    Way B N → Nat → Way B N → Prop
  | empty {way buffers} :
      Buffers.pop inst way.buffers = ok (none, buffers) →
      WayClears inst way 1 { way with buffers }
  | item {way buffers span calls final} :
      Buffers.pop inst way.buffers = ok (some span, buffers) →
      WayClears inst { way with buffers } calls final →
      WayClears inst way (calls + 1) final

theorem WayClears.loop
    {inst : core.convert.AsRef B (Slice U8)} {way final : Way B N} {calls : Nat}
    (run : WayClears inst way calls final) :
    Way.clear_loop inst way =
      ok (final.buffers, final.sealed, final.ended, final.failed) := by
  induction run with
  | empty pop =>
    unfold Way.clear_loop
    rw [Std.loop]
    simp [Way.clear_loop.body, pop, core.option.Option.is_some]
  | item pop _ ih =>
    unfold Way.clear_loop
    rw [Std.loop]
    simp [Way.clear_loop.body, pop, core.option.Option.is_some]
    exact ih

theorem WayClears.call
    {inst : core.convert.AsRef B (Slice U8)} {way final : Way B N} {calls : Nat}
    (run : WayClears inst way calls final) :
    Way.clear inst way = ok final := by
  simp only [Way.clear, run.loop, bind_ok]
  cases final
  rfl

end SocketEffect
