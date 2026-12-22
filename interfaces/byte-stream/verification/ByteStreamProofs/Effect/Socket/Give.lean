module

public import ByteStreamProofs.Effect.Socket.Choose
public import ByteStreamProofs.Effect.Socket.Apply
import all FictionetInterfaceByteStream.Groups.socket_State_give

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket

set_option autoImplicit false

namespace SocketEffect

variable {B : Type} {N : Usize}

theorem state_give_effect (inst : core.convert.AsRef B (Slice U8))
    (s : State B N) (ev : Option (Event B)) (s' : State B N) :
    State.give inst s = ok (ev, s') ↔
      ∃ g, ChooseRun inst s g ∧ ApplyRun inst s g ev s' := by
  constructor
  · intro h
    unfold State.give at h
    obtain ⟨g, hch, h⟩ := bind_eq_ok_elim h
    exact ⟨g, (state_choose_effect inst s g).mp hch, (state_apply_effect inst s g ev s').mp h⟩
  · intro ⟨g, hch, hap⟩
    simp only [State.give, (state_choose_effect inst s g).mpr hch,
      (state_apply_effect inst s g ev s').mpr hap, bind_ok]

end SocketEffect
