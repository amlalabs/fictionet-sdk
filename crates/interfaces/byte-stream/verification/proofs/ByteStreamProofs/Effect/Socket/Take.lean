module

public import ByteStreamProofs.Effect.Socket.ClearSend
import all FictionetInterfaceByteStream.Groups.socket_State_take

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket
  fictionet_interface_byte_stream.buffers

set_option autoImplicit false

namespace SocketEffect

variable {B : Type} {N : Usize}

/-- Branching effect relation for `State.take`. -/
inductive TakeRun (inst : core.convert.AsRef B (Slice U8)) (s : State B N) :
    Command B → core.result.Result Unit (refused.Refused B) → State B N → Prop
  | writeBlocked {span} :
      ((s.notices.closed || s.send.failed) || s.send.sealed) = true →
      TakeRun inst s (.Write span) (.Err ⟨.Write span, .Ended⟩) s
  | writeAccepted {span b} :
      ((s.notices.closed || s.send.failed) || s.send.sealed) = false →
      Buffers.push inst s.send.buffers span = ok (.Ok (), b) →
      TakeRun inst s (.Write span) (.Ok ())
        { s with send := { s.send with buffers := b } }
  | writeRefused {span span1 b why} :
      ((s.notices.closed || s.send.failed) || s.send.sealed) = false →
      Buffers.push inst s.send.buffers span = ok (.Err span1, b) →
      Buffers.refusal inst b span1 = ok why →
      TakeRun inst s (.Write span) (.Err ⟨.Write span1, why⟩)
        { s with send := { s.send with buffers := b } }
  | finishClosed :
      s.notices.closed = true →
      TakeRun inst s .FinishWrite (.Ok ()) s
  | finishOpen :
      s.notices.closed = false →
      TakeRun inst s .FinishWrite (.Ok ())
        { s with send := { s.send with sealed := true } }
  | closeClosed :
      s.notices.closed = true →
      TakeRun inst s .Close (.Ok ()) s
  | closeOpen :
      s.notices.closed = false →
      TakeRun inst s .Close (.Ok ())
        { s with
          send := { s.send with sealed := true },
          notices := { s.notices with closing := true } }
  | abortClosed :
      s.notices.closed = true →
      TakeRun inst s .Abort (.Ok ()) s
  | abortOpen {ws wr} :
      s.notices.closed = false →
      Way.clear inst { s.send with failed := true } = ok ws →
      Way.clear inst { s.recv with failed := true } = ok wr →
      TakeRun inst s .Abort (.Ok ())
        { s with
          send := ws,
          recv := wr,
          send_offset := 0#usize,
          notices := { s.notices with closing := true },
          abort_pending := true }

theorem state_take_effect (inst : core.convert.AsRef B (Slice U8))
    (s : State B N) (c : Command B)
    (r : core.result.Result Unit (refused.Refused B)) (s' : State B N) :
    State.take inst s c = ok (r, s') ↔ TakeRun inst s c r s' := by
  constructor
  · intro h
    unfold State.take at h
    cases c with
    | Write span =>
      dsimp only at h
      by_cases hblk : ((s.notices.closed || s.send.failed) || s.send.sealed) = true
      · rw [ite_t hblk] at h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hr, hs⟩ := h; subst hr; subst hs
        exact .writeBlocked hblk
      · have hallow : ((s.notices.closed || s.send.failed) || s.send.sealed) = false :=
          Bool.eq_false_iff.mpr hblk
        rw [ite_f (by simp [hallow])] at h
        obtain ⟨⟨pr, b⟩, hpush, h⟩ := bind_prod_eq_ok_elim h
        cases pr with
        | Ok u =>
          cases u
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨hr, hs⟩ := h; subst hr; subst hs
          exact .writeAccepted hallow hpush
        | Err span1 =>
          obtain ⟨why, hwhy, h⟩ := bind_eq_ok_elim h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨hr, hs⟩ := h; subst hr; subst hs
          exact .writeRefused hallow hpush hwhy
    | FinishWrite =>
      dsimp only at h
      by_cases hc : s.notices.closed = true
      · rw [ite_t hc] at h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hr, hs⟩ := h; subst hr; subst hs
        exact .finishClosed hc
      · have ho : s.notices.closed = false := Bool.eq_false_iff.mpr hc
        rw [ite_f (by simp [ho])] at h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hr, hs⟩ := h; subst hr; subst hs
        exact .finishOpen ho
    | Close =>
      dsimp only at h
      by_cases hc : s.notices.closed = true
      · rw [ite_t hc] at h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hr, hs⟩ := h; subst hr; subst hs
        exact .closeClosed hc
      · have ho : s.notices.closed = false := Bool.eq_false_iff.mpr hc
        rw [ite_f (by simp [ho])] at h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hr, hs⟩ := h; subst hr; subst hs
        exact .closeOpen ho
    | Abort =>
      dsimp only at h
      by_cases hc : s.notices.closed = true
      · rw [ite_t hc] at h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hr, hs⟩ := h; subst hr; subst hs
        exact .abortClosed hc
      · have ho : s.notices.closed = false := Bool.eq_false_iff.mpr hc
        rw [ite_f (by simp [ho])] at h
        obtain ⟨s1, hcs, h⟩ := bind_eq_ok_elim h
        obtain ⟨ws, hws, hs1⟩ := (state_clear_send_effect inst _ s1).mp hcs
        subst hs1
        obtain ⟨wr, hwr, h⟩ := bind_eq_ok_elim h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hr, hs⟩ := h; subst hr; subst hs
        exact .abortOpen ho hws hwr
  · intro h
    cases h with
    | writeBlocked hblk =>
      unfold State.take; dsimp only; rw [ite_t hblk]
    | writeAccepted hallow hpush =>
      unfold State.take; dsimp only; rw [ite_f (by simp [hallow]), hpush, bind_ok_prod]
    | writeRefused hallow hpush hwhy =>
      unfold State.take; dsimp only
      rw [ite_f (by simp [hallow]), hpush, bind_ok_prod]; dsimp only; rw [hwhy, bind_ok]
    | finishClosed hc =>
      unfold State.take; dsimp only; rw [ite_t hc]
    | finishOpen ho =>
      unfold State.take; dsimp only; rw [ite_f (by simp [ho])]
    | closeClosed hc =>
      unfold State.take; dsimp only; rw [ite_t hc]
    | closeOpen ho =>
      unfold State.take; dsimp only; rw [ite_f (by simp [ho])]
    | abortClosed hc =>
      unfold State.take; dsimp only; rw [ite_t hc]
    | @abortOpen ws wr ho hws hwr =>
      have hcs := (state_clear_send_effect inst
        { s with send := { s.send with failed := true }, recv := { s.recv with failed := true } }
        { s with
          send := ws,
          recv := { s.recv with failed := true },
          send_offset := 0#usize }).mpr ⟨ws, hws, rfl⟩
      unfold State.take; dsimp only; rw [ite_f (by simp [ho]), hcs, bind_ok, hwr, bind_ok]

end SocketEffect
