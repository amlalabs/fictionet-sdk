module

public import ByteStreamProofs.Effect.Socket.ResultBind
import all FictionetInterfaceByteStream.Groups.socket_Way_new

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket
  fictionet_interface_byte_stream.buffers

set_option autoImplicit false

namespace SocketEffect

variable {B : Type} {N : Usize}

/-- Fields established by `Way.new` when construction succeeds. -/
structure NewWayResult (w : Way B N) (buf : Buffers B N) : Prop where
  buffers_eq : w.buffers = buf
  sealed_false : w.sealed = false
  ended_false : w.ended = false
  failed_false : w.failed = false

theorem way_new_of_buffers
    (inst : core.convert.AsRef B (Slice U8)) (capacity segment backing : Usize)
    {b : Buffers B N} (hb : Buffers.new N inst capacity segment backing = ok (some b)) :
    ∃ w, Way.new N inst capacity segment backing = ok (some w) ∧ NewWayResult w b := by
  simp only [Way.new, hb, bind_ok]
  refine ⟨_, rfl, ?_⟩
  exact { buffers_eq := rfl, sealed_false := rfl, ended_false := rfl, failed_false := rfl }

end SocketEffect
