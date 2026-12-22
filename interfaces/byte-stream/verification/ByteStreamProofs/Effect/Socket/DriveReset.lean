module

public import ByteStreamProofs.Effect.Socket.ResultBind
import all FictionetInterfaceByteStream.Groups.socket_State_drive_reset

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket

set_option autoImplicit false

namespace SocketEffect

variable {B S : Type} {N : Usize}

/-- Branching effect relation for `State.drive_reset`. -/
inductive DriveResetRun (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) (s : State B N) (tcp : S) :
    Bool → State B N → Prop
  | closed :
      s.notices.closed = true →
      DriveResetRun inst facade s tcp false s
  | reset {s1 cause} :
      s.notices.closed = false →
      facade.is_closed tcp = ok true →
      facade.recv_ready tcp = ok 0#usize →
      (s.send.ended && (s.recv.sealed || s.notices.closing)) = false →
      cause.code = 1#u64 →
      State.fail inst s cause = ok s1 →
      DriveResetRun inst facade s tcp (!(s.send.failed && s.recv.failed)) s1
  | okOpen {closedSock ready} :
      s.notices.closed = false →
      facade.is_closed tcp = ok closedSock →
      facade.recv_ready tcp = ok ready →
      (((!(s.send.ended && (s.recv.sealed || s.notices.closing))) && closedSock) &&
        decide (ready = 0#usize)) = false →
      DriveResetRun inst facade s tcp false s

theorem state_drive_reset_effect (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) (s : State B N) (tcp : S)
    (moved : Bool) (s' : State B N) :
    State.drive_reset inst facade s tcp = ok (moved, s') ↔
      DriveResetRun inst facade s tcp moved s' := by
  constructor
  · intro h
    unfold State.drive_reset at h
    by_cases hc : s.notices.closed = true
    · rw [ite_t hc] at h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hm, hs⟩ := h; subst hm; subst hs
      exact .closed hc
    · have ho : s.notices.closed = false := Bool.eq_false_iff.mpr hc
      rw [ite_f (by simp [ho])] at h
      obtain ⟨closedSock, hic, h⟩ := bind_eq_ok_elim h
      obtain ⟨ready, hrdy, h⟩ := bind_eq_ok_elim h
      simp only [decide_not_bool] at h
      by_cases htrig : (((!(s.send.ended && (s.recv.sealed || s.notices.closing))) && closedSock) &&
          decide (ready = 0#usize)) = true
      · rw [ite_t htrig] at h
        obtain ⟨s1, hf, h⟩ := bind_eq_ok_elim h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hm, hs⟩ := h; subst hm; subst hs
        have ⟨hncs, hz⟩ := (Bool.and_eq_true _ _).mp htrig
        have ⟨hnd, hcs⟩ := (Bool.and_eq_true _ _).mp hncs
        have hrz : ready = 0#usize := of_decide_eq_true hz
        subst hcs; subst hrz
        exact .reset ho hic hrdy (Bool.not_eq_true' _ |>.mp hnd) rfl hf
      · have hntrig : (((!(s.send.ended && (s.recv.sealed || s.notices.closing))) && closedSock) &&
            decide (ready = 0#usize)) = false :=
          Bool.eq_false_iff.mpr htrig
        rw [ite_f (by rw [hntrig]; decide)] at h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hm, hs⟩ := h; subst hm; subst hs
        exact .okOpen ho hic hrdy hntrig
  · intro h
    cases h with
    | closed hc => unfold State.drive_reset; rw [ite_t hc]
    | reset ho hic hrdy hnd hcode hf =>
      rename_i cause
      cases cause
      dsimp only at hcode
      subst hcode
      unfold State.drive_reset
      rw [ite_f (by simp [ho]), hic, bind_ok, hrdy, bind_ok]
      simp only [decide_not_bool]
      rw [ite_t (by simp [hnd]), hf, bind_ok]
    | okOpen ho hic hrdy hntrig =>
      unfold State.drive_reset
      rw [ite_f (by simp [ho]), hic, bind_ok, hrdy, bind_ok]
      simp only [decide_not_bool]
      rw [ite_f (by rw [hntrig]; decide)]

end SocketEffect
