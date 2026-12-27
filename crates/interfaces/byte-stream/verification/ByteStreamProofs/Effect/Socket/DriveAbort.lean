module

public import ByteStreamProofs.Effect.Socket.ResultBind
import all FictionetInterfaceByteStream.Groups.socket_State_drive_abort

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket

set_option autoImplicit false

namespace SocketEffect

variable {B S : Type} {N : Usize}

/-- Branching effect relation for `State.drive_abort`. -/
inductive DriveAbortRun (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) (s : State B N) (tcp : S) :
    Bool → State B N → S → Prop
  | pending {tcp1} :
      s.abort_pending = true →
      facade.abort tcp = ok tcp1 →
      DriveAbortRun inst facade s tcp true { s with abort_pending := false } tcp1
  | idle :
      s.abort_pending = false →
      DriveAbortRun inst facade s tcp false s tcp

theorem state_drive_abort_effect (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) (s : State B N) (tcp : S)
    (moved : Bool) (s' : State B N) (tcp' : S) :
    State.drive_abort inst facade s tcp = ok (moved, s', tcp') ↔
      DriveAbortRun inst facade s tcp moved s' tcp' := by
  constructor
  · intro h
    unfold State.drive_abort at h
    by_cases hp : s.abort_pending = true
    · rw [ite_t hp] at h
      obtain ⟨tcp1, hab, h⟩ := bind_eq_ok_elim h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hm, hs, ht⟩ := h; subst hm; subst hs; subst ht
      exact .pending hp hab
    · have hnp : s.abort_pending = false := Bool.eq_false_iff.mpr hp
      rw [ite_f (by simp [hnp])] at h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hm, hs, ht⟩ := h; subst hm; subst hs; subst ht
      exact .idle hnp
  · intro h
    cases h with
    | pending hp hab =>
      unfold State.drive_abort; rw [ite_t hp]; simp only [hab, bind_ok]
    | idle hnp =>
      unfold State.drive_abort; rw [ite_f (by simp [hnp])]

end SocketEffect
