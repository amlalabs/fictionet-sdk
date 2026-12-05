module

public import ByteStreamProofs.Effect.Socket.StreamRefresh

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket

set_option autoImplicit false

namespace SocketEffect

variable {B S M : Type} {N : Usize}

/-- Complete sequential effect relation for `SocketStream.drive`. -/
inductive StreamDriveRun (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (cl : core.clone.Clone B)
    (facade : TcpSocketFacade S) (mk : MakeBuffer M B)
    (st : SocketStream B N) (tcp : S) (make : M) :
    Bool → SocketStream B N → S → M → Prop
  | step {aborted sent recvd reset s1 s2 s3 s4 tcp1 tcp2 tcp' make' st'} :
      State.drive_abort inst facade st.state tcp = ok (aborted, s1, tcp1) →
      State.drive_send inst facade s1 tcp1 = ok (sent, s2, tcp2) →
      State.drive_recv inst asMut cl facade mk s2 tcp2 make = ok (recvd, s3, tcp', make') →
      State.drive_reset inst facade s3 tcp' = ok (reset, s4) →
      SocketStream.refresh inst cl { st with state := s4 } = ok st' →
      StreamDriveRun inst asMut cl facade mk st tcp make
        (((aborted || sent) || recvd) || reset) st' tcp' make'

theorem stream_drive_effect (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (cl : core.clone.Clone B)
    (facade : TcpSocketFacade S) (mk : MakeBuffer M B)
    (st : SocketStream B N) (tcp : S) (make : M)
    (moved : Bool) (st' : SocketStream B N) (tcp' : S) (make' : M) :
    SocketStream.drive inst asMut cl facade mk st tcp make = ok (moved, st', tcp', make') ↔
      StreamDriveRun inst asMut cl facade mk st tcp make moved st' tcp' make' := by
  constructor
  · intro h
    unfold SocketStream.drive at h
    obtain ⟨⟨aborted, s1, tcp1⟩, h1, h⟩ := bind_prod3_eq_ok_elim h
    obtain ⟨⟨sent, s2, tcp2⟩, h2, h⟩ := bind_prod3_eq_ok_elim h
    obtain ⟨⟨recvd, s3, tcp3, make1⟩, h3, h⟩ := bind_prod4_eq_ok_elim h
    obtain ⟨⟨reset, s4⟩, h4, h⟩ := bind_prod_eq_ok_elim h
    obtain ⟨st1, h5, h⟩ := bind_eq_ok_elim h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hm, hst, ht, hmk⟩ := h
    subst hm; subst hst; subst ht; subst hmk
    exact .step h1 h2 h3 h4 h5
  · intro r
    cases r with
    | step h1 h2 h3 h4 h5 =>
      unfold SocketStream.drive
      rw [h1, bind_ok_prod3, h2, bind_ok_prod3, h3, bind_ok_prod4,
        h4, bind_ok_prod, h5, bind_ok]

end SocketEffect
