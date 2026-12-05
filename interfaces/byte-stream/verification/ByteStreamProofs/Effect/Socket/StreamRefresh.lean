module

public import ByteStreamProofs.Effect.Socket.ResultBind

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket

set_option autoImplicit false

namespace SocketEffect

variable {B : Type} {N : Usize}

theorem stream_refresh_effect (inst : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (st st' : SocketStream B N) :
    SocketStream.refresh inst cl st = ok st' ↔
      ∃ ev, State.shown inst cl st.state = ok ev ∧ st' = { st with shown := ev } := by
  constructor
  · intro h
    unfold SocketStream.refresh at h
    obtain ⟨ev, hsh, h⟩ := bind_eq_ok_elim h
    cases ev with
    | none => exact ⟨none, hsh, (ok.injEq.mp h).symm⟩
    | some e => exact ⟨some e, hsh, (ok.injEq.mp h).symm⟩
  · intro ⟨ev, hsh, hst⟩
    subst hst
    simp only [SocketStream.refresh, hsh, bind_ok]
    cases ev <;> rfl

end SocketEffect
