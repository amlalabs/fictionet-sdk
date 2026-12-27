module

public import ByteStreamProofs.Effect.Socket.ResultBind
import all FictionetInterfaceByteStream.Groups.socket_State_choose

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket
  fictionet_interface_byte_stream.buffers

set_option autoImplicit false

namespace SocketEffect

variable {B : Type} {N : Usize}

/-- Branching effect relation for `State.choose`. -/
inductive ChooseRun (inst : core.convert.AsRef B (Slice U8)) (s : State B N) : Give → Prop
  | closed :
      s.notices.closed = true →
      ChooseRun inst s .Nothing
  | failure {f} :
      s.notices.closed = false →
      s.notices.failure = some f →
      ChooseRun inst s (.Failure f)
  | finish :
      s.notices.closed = false →
      s.notices.failure = none →
      ((s.send.ended && !s.send.failed) && !s.notices.write_reported) = true →
      ChooseRun inst s .Finish
  | close :
      s.notices.closed = false →
      s.notices.failure = none →
      ((s.send.ended && !s.send.failed) && !s.notices.write_reported) = false →
      (s.notices.closing && (s.send.ended || s.send.failed)) = true →
      ChooseRun inst s .Close
  | recvFailed :
      s.notices.closed = false →
      s.notices.failure = none →
      ((s.send.ended && !s.send.failed) && !s.notices.write_reported) = false →
      (s.notices.closing && (s.send.ended || s.send.failed)) = false →
      s.recv.failed = true →
      ChooseRun inst s .Nothing
  | data :
      s.notices.closed = false →
      s.notices.failure = none →
      ((s.send.ended && !s.send.failed) && !s.notices.write_reported) = false →
      (s.notices.closing && (s.send.ended || s.send.failed)) = false →
      s.recv.failed = false →
      Buffers.is_empty inst s.recv.buffers = ok false →
      ChooseRun inst s .Data
  | recvEnd :
      s.notices.closed = false →
      s.notices.failure = none →
      ((s.send.ended && !s.send.failed) && !s.notices.write_reported) = false →
      (s.notices.closing && (s.send.ended || s.send.failed)) = false →
      s.recv.failed = false →
      Buffers.is_empty inst s.recv.buffers = ok true →
      (s.recv.sealed && !s.recv.ended) = true →
      ChooseRun inst s .End
  | idle :
      s.notices.closed = false →
      s.notices.failure = none →
      ((s.send.ended && !s.send.failed) && !s.notices.write_reported) = false →
      (s.notices.closing && (s.send.ended || s.send.failed)) = false →
      s.recv.failed = false →
      Buffers.is_empty inst s.recv.buffers = ok true →
      (s.recv.sealed && !s.recv.ended) = false →
      ChooseRun inst s .Nothing

theorem state_choose_effect (inst : core.convert.AsRef B (Slice U8))
    (s : State B N) (g : Give) :
    State.choose inst s = ok g ↔ ChooseRun inst s g := by
  constructor
  · intro h
    unfold State.choose at h
    simp only [decide_not_bool] at h
    by_cases hclosed : s.notices.closed = true
    · simp only [hclosed, ↓reduceIte, ok.injEq] at h
      subst h; exact .closed hclosed
    · have hopen : s.notices.closed = false := Bool.eq_false_iff.mpr hclosed
      simp only [hopen, Bool.false_eq_true, ↓reduceIte] at h
      cases hf : s.notices.failure with
      | some f =>
        simp only [hf, ok.injEq] at h
        subst h; exact .failure hopen hf
      | none =>
        simp only [hf] at h
        by_cases hfin : ((s.send.ended && !s.send.failed) && !s.notices.write_reported) = true
        · simp only [hfin, ↓reduceIte, ok.injEq] at h
          subst h; exact .finish hopen hf hfin
        · have hnfin : ((s.send.ended && !s.send.failed) && !s.notices.write_reported) = false :=
            Bool.eq_false_iff.mpr hfin
          simp only [hnfin, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hcl : (s.notices.closing && (s.send.ended || s.send.failed)) = true
          · simp only [hcl, ↓reduceIte, ok.injEq] at h
            subst h; exact .close hopen hf hnfin hcl
          · have hncl : (s.notices.closing && (s.send.ended || s.send.failed)) = false :=
              Bool.eq_false_iff.mpr hcl
            simp only [hncl, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hrf : s.recv.failed = true
            · simp only [hrf, ↓reduceIte, ok.injEq] at h
              subst h; exact .recvFailed hopen hf hnfin hncl hrf
            · have hnrf : s.recv.failed = false := Bool.eq_false_iff.mpr hrf
              simp only [hnrf, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨empty, he, h⟩ := bind_eq_ok_elim h
              cases empty with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                subst h; exact .data hopen hf hnfin hncl hnrf he
              | true =>
                simp only [↓reduceIte] at h
                by_cases hend : (s.recv.sealed && !s.recv.ended) = true
                · simp only [hend, ↓reduceIte, ok.injEq] at h
                  subst h; exact .recvEnd hopen hf hnfin hncl hnrf he hend
                · have hnend : (s.recv.sealed && !s.recv.ended) = false :=
                    Bool.eq_false_iff.mpr hend
                  simp only [hnend, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                  subst h; exact .idle hopen hf hnfin hncl hnrf he hnend
  · intro h
    cases h with
    | closed hc => simp only [State.choose, hc, ↓reduceIte]
    | failure ho hf => simp only [State.choose, ho, Bool.false_eq_true, ↓reduceIte, hf]
    | finish ho hf hfin =>
      simp only [State.choose, decide_not_bool, ho, Bool.false_eq_true, ↓reduceIte, hf, hfin]
    | close ho hf hnfin hcl =>
      simp only [State.choose, decide_not_bool, ho, Bool.false_eq_true, ↓reduceIte, hf,
        hnfin, hcl]
    | recvFailed ho hf hnfin hncl hrf =>
      simp only [State.choose, decide_not_bool, ho, Bool.false_eq_true, ↓reduceIte, hf,
        hnfin, hncl, hrf]
    | data ho hf hnfin hncl hnrf he =>
      simp only [State.choose, decide_not_bool, ho, Bool.false_eq_true, ↓reduceIte, hf,
        hnfin, hncl, hnrf, he, bind_ok]
    | recvEnd ho hf hnfin hncl hnrf he hend =>
      simp only [State.choose, decide_not_bool, ho, Bool.false_eq_true, ↓reduceIte, hf,
        hnfin, hncl, hnrf, he, bind_ok, hend]
    | idle ho hf hnfin hncl hnrf he hnend =>
      simp only [State.choose, decide_not_bool, ho, Bool.false_eq_true, ↓reduceIte, hf,
        hnfin, hncl, hnrf, he, bind_ok, hnend]

end SocketEffect
