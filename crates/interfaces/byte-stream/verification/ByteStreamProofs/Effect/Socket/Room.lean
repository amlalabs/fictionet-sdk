module

public import ByteStreamProofs.Effect.Socket.ResultBind
import all FictionetInterfaceByteStream.Groups.socket_State_room

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket
  fictionet_interface_byte_stream.buffers

set_option autoImplicit false

namespace SocketEffect

variable {B : Type} {N : Usize}

theorem state_room_eq (inst : core.convert.AsRef B (Slice U8)) (s : State B N)
    {r : Bool} (hr : Buffers.room inst s.send.buffers = ok r) :
    State.room inst s =
      ok (((!s.notices.closed && !s.send.failed) && !s.send.sealed) && r) := by
  simp only [State.room, hr, bind_ok, decide_not_bool]

end SocketEffect
