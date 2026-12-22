module

public import ByteStreamProofs.Effect.Socket.ClearSend
import all FictionetInterfaceByteStream.Groups.socket_State_fail

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket

set_option autoImplicit false

namespace SocketEffect

variable {B : Type} {N : Usize}

/-- Branching effect relation for `State.fail`. -/
inductive FailRun (inst : core.convert.AsRef B (Slice U8)) (s : State B N) (cause : Failure) :
    State B N → Prop
  | closed :
      s.notices.closed = true →
      FailRun inst s cause s
  | alreadyFailed {ws wr} :
      s.notices.closed = false →
      s.send.failed = true →
      s.recv.failed = true →
      Way.clear inst { s.send with failed := true } = ok ws →
      Way.clear inst { s.recv with failed := true } = ok wr →
      FailRun inst s cause { s with send := ws, recv := wr, send_offset := 0#usize }
  | recorded {ws wr} :
      s.notices.closed = false →
      (s.send.failed && s.recv.failed) = false →
      Way.clear inst { s.send with failed := true } = ok ws →
      Way.clear inst { s.recv with failed := true } = ok wr →
      FailRun inst s cause
        { s with
          send := ws,
          recv := wr,
          send_offset := 0#usize,
          notices := { s.notices with failure := some cause } }

theorem state_fail_effect (inst : core.convert.AsRef B (Slice U8))
    (s : State B N) (cause : Failure) (s' : State B N) :
    State.fail inst s cause = ok s' ↔ FailRun inst s cause s' := by
  constructor
  · intro h
    unfold State.fail at h
    by_cases hclosed : s.notices.closed = true
    · simp only [hclosed, ↓reduceIte, ok.injEq] at h
      subst h
      exact .closed hclosed
    · have hopen : s.notices.closed = false := Bool.eq_false_iff.mpr hclosed
      rw [ite_f (by simp [hopen])] at h
      obtain ⟨s1, hcs, h⟩ := bind_eq_ok_elim h
      obtain ⟨ws, hws, hs1⟩ := (state_clear_send_effect inst _ s1).mp hcs
      subst hs1
      obtain ⟨wr, hwr, h⟩ := bind_eq_ok_elim h
      by_cases hboth : (s.send.failed && s.recv.failed) = true
      · rw [ite_t hboth] at h
        have hs' := ok.injEq.mp h
        subst hs'
        have ⟨hsf, hrf⟩ := (Bool.and_eq_true _ _).mp hboth
        exact .alreadyFailed hopen hsf hrf hws hwr
      · have hnot : (s.send.failed && s.recv.failed) = false := Bool.eq_false_iff.mpr hboth
        rw [ite_f (by simp [hnot])] at h
        have hs' := ok.injEq.mp h
        subst hs'
        exact .recorded hopen hnot hws hwr
  · intro h
    cases h with
    | closed hclosed =>
      simp only [State.fail, ite_t hclosed]
    | @alreadyFailed ws wr hopen hsf hrf hws hwr =>
      have hcs := (state_clear_send_effect inst
        { s with send := { s.send with failed := true }, recv := { s.recv with failed := true } }
        { s with
          send := ws,
          recv := { s.recv with failed := true },
          send_offset := 0#usize }).mpr ⟨ws, hws, rfl⟩
      unfold State.fail
      rw [ite_f (by simp [hopen]), hcs, bind_ok, hwr, bind_ok]
      rw [ite_t (by simp [hsf, hrf])]
    | @recorded ws wr hopen hnot hws hwr =>
      have hcs := (state_clear_send_effect inst
        { s with send := { s.send with failed := true }, recv := { s.recv with failed := true } }
        { s with
          send := ws,
          recv := { s.recv with failed := true },
          send_offset := 0#usize }).mpr ⟨ws, hws, rfl⟩
      unfold State.fail
      rw [ite_f (by simp [hopen]), hcs, bind_ok, hwr, bind_ok]
      rw [ite_f (by simp [hnot])]

end SocketEffect
