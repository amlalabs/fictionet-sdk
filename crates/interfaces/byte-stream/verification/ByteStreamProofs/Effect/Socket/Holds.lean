module

public import ByteStreamProofs.Effect.Socket.ResultBind
import all FictionetInterfaceByteStream.Groups.socket_State_holds

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket

set_option autoImplicit false

namespace SocketEffect

variable {B : Type} {N : Usize}

theorem state_holds_eq (inst : core.convert.AsRef B (Slice U8))
    (s : State B N) {g : Give} (hg : State.choose inst s = ok g) :
    State.holds inst s = ok (match g with | .Nothing => false | _ => true) := by
  simp only [State.holds, hg, bind_ok]
  cases g <;> rfl

end SocketEffect
