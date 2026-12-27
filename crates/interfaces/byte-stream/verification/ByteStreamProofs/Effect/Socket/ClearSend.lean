module

public import ByteStreamProofs.Effect.Socket.ResultBind
import all FictionetInterfaceByteStream.Groups.socket_State_clear_send

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket

set_option autoImplicit false

namespace SocketEffect

variable {B : Type} {N : Usize}

theorem state_clear_send_effect (inst : core.convert.AsRef B (Slice U8))
    (s s' : State B N) :
    State.clear_send inst s = ok s' ↔
      ∃ w, Way.clear inst s.send = ok w ∧ s' = { s with send := w, send_offset := 0#usize } := by
  constructor
  · intro h
    unfold State.clear_send at h
    obtain ⟨w, hw, h⟩ := bind_eq_ok_elim h
    exact ⟨w, hw, (ok.injEq.mp h).symm⟩
  · intro ⟨w, hw, hs⟩
    subst hs
    simp only [State.clear_send, hw, bind_ok]

end SocketEffect
