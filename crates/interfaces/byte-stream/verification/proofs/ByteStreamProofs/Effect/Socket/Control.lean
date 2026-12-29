module

public import ByteStreamProofs.Effect.Socket.ResultBind
import all FictionetInterfaceByteStream.Groups.socket_State_control

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket

set_option autoImplicit false

namespace SocketEffect

variable {B : Type} {N : Usize}

/-- Maps a `Control` command to its corresponding ordered `Command`. -/
def controlToCommand : Control → Command B
  | .FinishWrite => .FinishWrite
  | .Close => .Close
  | .Abort => .Abort

theorem state_control_eq (inst : core.convert.AsRef B (Slice U8))
    (s : State B N) (c : Control) {r : core.result.Result Unit (refused.Refused B)} {s' : State B N}
    (ht : State.take inst s (controlToCommand c) = ok (r, s')) :
    State.control inst s c = ok s' := by
  cases c <;> simp only [State.control, controlToCommand, bind_ok] at ht ⊢ <;>
    rw [ht, bind_ok_prod]

end SocketEffect
