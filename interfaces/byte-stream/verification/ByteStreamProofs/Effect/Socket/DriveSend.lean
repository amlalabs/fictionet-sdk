module

public import ByteStreamProofs.Effect.Socket.DriveSendLoop
import all FictionetInterfaceByteStream.Groups.socket_State_drive_send_loop_body

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket
  fictionet_interface_byte_stream.buffers

set_option autoImplicit false

namespace SocketEffect

variable {B S : Type} {N : Usize}

/-- Branching effect relation for `State.drive_send`. -/
inductive DriveSendRun (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) (s : State B N) (tcp : S) :
    Bool → State B N → S → Prop
  | skipped :
      ((s.notices.closed || s.send.failed) || s.send.ended) = true →
      DriveSendRun inst facade s tcp false s tcp
  | closedSend {s1 tcp1 moved tcp2} :
      ((s.notices.closed || s.send.failed) || s.send.ended) = false →
      DriveSendLoopRun inst facade s tcp false N s1 tcp1 moved →
      Buffers.is_empty inst s1.send.buffers = ok true →
      s1.send.failed = false →
      s1.send.sealed = true →
      s1.send.ended = false →
      facade.close tcp1 = ok tcp2 →
      DriveSendRun inst facade s tcp true
        { s1 with send := { s1.send with ended := true } } tcp2
  | openSend {s1 tcp1 moved empty} :
      ((s.notices.closed || s.send.failed) || s.send.ended) = false →
      DriveSendLoopRun inst facade s tcp false N s1 tcp1 moved →
      Buffers.is_empty inst s1.send.buffers = ok empty →
      ((((!s1.send.failed) && s1.send.sealed) && (!s1.send.ended)) && empty) = false →
      DriveSendRun inst facade s tcp moved s1 tcp1

theorem state_drive_send_effect (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) (s : State B N) (tcp : S)
    (moved : Bool) (s' : State B N) (tcp' : S) :
    State.drive_send inst facade s tcp = ok (moved, s', tcp') ↔
      DriveSendRun inst facade s tcp moved s' tcp' := by
  constructor
  · intro h
    unfold State.drive_send at h
    by_cases hsk : ((s.notices.closed || s.send.failed) || s.send.ended) = true
    · rw [ite_t hsk] at h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hm, hs, ht⟩ := h; subst hm; subst hs; subst ht
      exact .skipped hsk
    · have hrun : ((s.notices.closed || s.send.failed) || s.send.ended) = false :=
        Bool.eq_false_iff.mpr hsk
      rw [ite_f (by simp [hrun])] at h
      obtain ⟨⟨s1, tcp1, m1⟩, hloop, h⟩ := bind_prod3_eq_ok_elim h
      have hloopRun := (state_drive_send_loop_effect inst facade s tcp false N s1 tcp1 m1).mp hloop
      obtain ⟨empty, hemp, h⟩ := bind_eq_ok_elim h
      simp only [decide_not_bool] at h
      by_cases hfin : ((((!s1.send.failed) && s1.send.sealed) && (!s1.send.ended)) && empty) = true
      · rw [ite_t hfin] at h
        obtain ⟨tcp2, hcl, h⟩ := bind_eq_ok_elim h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hm, hs, ht⟩ := h; subst hm; subst hs; subst ht
        have ⟨h1, hempty⟩ := (Bool.and_eq_true _ _).mp hfin
        have ⟨h2, hne⟩ := (Bool.and_eq_true _ _).mp h1
        have ⟨hnf, hseal⟩ := (Bool.and_eq_true _ _).mp h2
        subst hempty
        exact .closedSend hrun hloopRun hemp (Bool.not_eq_true' _ |>.mp hnf)
          hseal (Bool.not_eq_true' _ |>.mp hne) hcl
      · have hnfin : ((((!s1.send.failed) && s1.send.sealed) && (!s1.send.ended)) && empty) = false :=
          Bool.eq_false_iff.mpr hfin
        rw [ite_f (by simp [hnfin])] at h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hm, hs, ht⟩ := h; subst hm; subst hs; subst ht
        exact .openSend hrun hloopRun hemp hnfin
  · intro h
    cases h with
    | skipped hsk => unfold State.drive_send; rw [ite_t hsk]
    | closedSend hrun hloopRun hemp hnf hseal hne hcl =>
      have hloop := (state_drive_send_loop_effect inst facade s tcp false N _ _ _).mpr hloopRun
      unfold State.drive_send
      rw [ite_f (by simp [hrun]), hloop, bind_ok_prod3, hemp, bind_ok]
      simp only [decide_not_bool]
      rw [ite_t (by simp [hnf, hseal, hne]), hcl, bind_ok]
    | openSend hrun hloopRun hemp hnfin =>
      have hloop := (state_drive_send_loop_effect inst facade s tcp false N _ _ _).mpr hloopRun
      unfold State.drive_send
      rw [ite_f (by simp [hrun]), hloop, bind_ok_prod3, hemp, bind_ok]
      simp only [decide_not_bool]
      rw [ite_f (by simp [hnfin])]

end SocketEffect
