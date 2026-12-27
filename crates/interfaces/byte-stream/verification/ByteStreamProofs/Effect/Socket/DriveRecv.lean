module

public import ByteStreamProofs.Effect.Socket.DriveRecvLoop
import all FictionetInterfaceByteStream.Groups.socket_State_drive_recv_loop_body

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket

set_option autoImplicit false

namespace SocketEffect

variable {B S M : Type} {N : Usize}

/-- Complete branching effect relation for `State.drive_recv`. -/
inductive DriveRecvRun (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (cl : core.clone.Clone B)
    (facade : TcpSocketFacade S) (mk : MakeBuffer M B)
    (s : State B N) (tcp : S) (make : M) :
    Bool → State B N → S → M → Prop
  | skipped :
      (((s.notices.closed || s.recv.failed) || s.recv.sealed) ||
        (s.notices.closing && s.send.ended)) = true →
      DriveRecvRun inst asMut cl facade mk s tcp make false s tcp make
  | probedMoved {s1 tcp1 make1 m1 s2 tcp2} :
      (((s.notices.closed || s.recv.failed) || s.recv.sealed) ||
        (s.notices.closing && s.send.ended)) = false →
      DriveRecvLoopRun inst asMut cl facade mk s tcp make false N s1 tcp1 make1 m1 →
      facade.recv_ready tcp1 = ok 0#usize →
      s1.notices.closed = false →
      s1.recv.failed = false →
      s1.recv.sealed = false →
      State.probe_recv_end inst facade s1 tcp1 = ok (true, s2, tcp2) →
      DriveRecvRun inst asMut cl facade mk s tcp make true s2 tcp2 make1
  | probedIdle {s1 tcp1 make1 m1 s2 tcp2} :
      (((s.notices.closed || s.recv.failed) || s.recv.sealed) ||
        (s.notices.closing && s.send.ended)) = false →
      DriveRecvLoopRun inst asMut cl facade mk s tcp make false N s1 tcp1 make1 m1 →
      facade.recv_ready tcp1 = ok 0#usize →
      s1.notices.closed = false →
      s1.recv.failed = false →
      s1.recv.sealed = false →
      State.probe_recv_end inst facade s1 tcp1 = ok (false, s2, tcp2) →
      DriveRecvRun inst asMut cl facade mk s tcp make m1 s2 tcp2 make1
  | done {s1 tcp1 make1 m1 ready} :
      (((s.notices.closed || s.recv.failed) || s.recv.sealed) ||
        (s.notices.closing && s.send.ended)) = false →
      DriveRecvLoopRun inst asMut cl facade mk s tcp make false N s1 tcp1 make1 m1 →
      facade.recv_ready tcp1 = ok ready →
      ((((!s1.notices.closed) && (!s1.recv.failed)) && (!s1.recv.sealed)) &&
        decide (ready = 0#usize)) = false →
      DriveRecvRun inst asMut cl facade mk s tcp make m1 s1 tcp1 make1

theorem state_drive_recv_effect (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (cl : core.clone.Clone B)
    (facade : TcpSocketFacade S) (mk : MakeBuffer M B)
    (s : State B N) (tcp : S) (make : M)
    (moved : Bool) (s' : State B N) (tcp' : S) (make' : M) :
    State.drive_recv inst asMut cl facade mk s tcp make = ok (moved, s', tcp', make') ↔
      DriveRecvRun inst asMut cl facade mk s tcp make moved s' tcp' make' := by
  constructor
  · intro h
    unfold State.drive_recv at h
    by_cases hsk : (((s.notices.closed || s.recv.failed) || s.recv.sealed) ||
        (s.notices.closing && s.send.ended)) = true
    · rw [ite_t hsk] at h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hm, hs, ht, hmk⟩ := h; subst hm; subst hs; subst ht; subst hmk
      exact .skipped hsk
    · have hrun : (((s.notices.closed || s.recv.failed) || s.recv.sealed) ||
          (s.notices.closing && s.send.ended)) = false := Bool.eq_false_iff.mpr hsk
      rw [ite_f (by simp [hrun])] at h
      obtain ⟨⟨s1, tcp1, make1, m1⟩, hloop, h⟩ := bind_prod4_eq_ok_elim h
      have hloopRun :=
        (state_drive_recv_loop_effect inst asMut cl facade mk s tcp make false N s1 tcp1 make1 m1).mp
          hloop
      obtain ⟨ready, hrdy, h⟩ := bind_eq_ok_elim h
      simp only [decide_not_bool] at h
      by_cases htr : ((((!s1.notices.closed) && (!s1.recv.failed)) && (!s1.recv.sealed)) &&
          decide (ready = 0#usize)) = true
      · rw [ite_t htr] at h
        have ⟨h1, hz⟩ := (Bool.and_eq_true _ _).mp htr
        have ⟨h2, hns⟩ := (Bool.and_eq_true _ _).mp h1
        have ⟨hnc, hnf⟩ := (Bool.and_eq_true _ _).mp h2
        have hrz : ready = 0#usize := of_decide_eq_true hz
        subst hrz
        obtain ⟨⟨bm, s2, tcp2⟩, hpr, h⟩ := bind_prod3_eq_ok_elim h
        cases bm with
        | true =>
          rw [ite_t rfl] at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨hm, hs, ht, hmk⟩ := h; subst hm; subst hs; subst ht; subst hmk
          exact .probedMoved hrun hloopRun hrdy (Bool.not_eq_true' _ |>.mp hnc)
            (Bool.not_eq_true' _ |>.mp hnf) (Bool.not_eq_true' _ |>.mp hns) hpr
        | false =>
          rw [ite_f Bool.false_ne_true] at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨hm, hs, ht, hmk⟩ := h; subst hm; subst hs; subst ht; subst hmk
          exact .probedIdle hrun hloopRun hrdy (Bool.not_eq_true' _ |>.mp hnc)
            (Bool.not_eq_true' _ |>.mp hnf) (Bool.not_eq_true' _ |>.mp hns) hpr
      · have hntr : ((((!s1.notices.closed) && (!s1.recv.failed)) && (!s1.recv.sealed)) &&
            decide (ready = 0#usize)) = false := Bool.eq_false_iff.mpr htr
        rw [ite_f (by simp [hntr])] at h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hm, hs, ht, hmk⟩ := h; subst hm; subst hs; subst ht; subst hmk
        exact .done hrun hloopRun hrdy hntr
  · intro h
    cases h with
    | skipped hsk => unfold State.drive_recv; rw [ite_t hsk]
    | probedMoved hrun hloopRun hrdy hnc hnf hns hpr =>
      have hloop :=
        (state_drive_recv_loop_effect inst asMut cl facade mk s tcp make false N _ _ _ _).mpr hloopRun
      unfold State.drive_recv
      rw [ite_f (by simp [hrun]), hloop, bind_ok_prod4, hrdy, bind_ok]
      simp only [decide_not_bool]
      rw [ite_t (by simp [hnc, hnf, hns]), hpr, bind_ok_prod3, ite_t rfl]
    | probedIdle hrun hloopRun hrdy hnc hnf hns hpr =>
      have hloop :=
        (state_drive_recv_loop_effect inst asMut cl facade mk s tcp make false N _ _ _ _).mpr hloopRun
      unfold State.drive_recv
      rw [ite_f (by simp [hrun]), hloop, bind_ok_prod4, hrdy, bind_ok]
      simp only [decide_not_bool]
      rw [ite_t (by simp [hnc, hnf, hns]), hpr, bind_ok_prod3, ite_f Bool.false_ne_true]
    | done hrun hloopRun hrdy hntr =>
      have hloop :=
        (state_drive_recv_loop_effect inst asMut cl facade mk s tcp make false N _ _ _ _).mpr hloopRun
      unfold State.drive_recv
      rw [ite_f (by simp [hrun]), hloop, bind_ok_prod4, hrdy, bind_ok]
      simp only [decide_not_bool]
      rw [ite_f (by simp [hntr])]

end SocketEffect
