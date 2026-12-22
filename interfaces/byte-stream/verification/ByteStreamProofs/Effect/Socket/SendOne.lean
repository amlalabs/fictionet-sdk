module

public import ByteStreamProofs.Effect.Socket.ResultBind
import all FictionetInterfaceByteStream.Groups.socket_StepOutcome

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket
  fictionet_interface_byte_stream.buffers byte_stream.octets

set_option autoImplicit false

namespace SocketEffect

variable {B S : Type} {N : Usize}

/-- Branching effect relation for `State.send_one`. -/
inductive SendOneRun (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) (s : State B N) (tcp : S) :
    StepOutcome → State B N → S → Prop
  | empty :
      Buffers.front inst s.send.buffers = ok none →
      SendOneRun inst facade s tcp .StopIdle { s with send_offset := 0#usize } tcp
  | oob {span bytes o b} :
      Buffers.front inst s.send.buffers = ok (some span) →
      Octets.bytes inst span = ok bytes →
      core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        bytes { start := s.send_offset } = ok none →
      Buffers.pop inst s.send.buffers = ok (o, b) →
      SendOneRun inst facade s tcp .More
        { s with send := { s.send with buffers := b }, send_offset := 0#usize } tcp
  | emptyTail {span bytes tail o b} :
      Buffers.front inst s.send.buffers = ok (some span) →
      Octets.bytes inst span = ok bytes →
      core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        bytes { start := s.send_offset } = ok (some tail) →
      core.slice.Slice.is_empty tail = ok true →
      Buffers.pop inst s.send.buffers = ok (o, b) →
      SendOneRun inst facade s tcp .More
        { s with send := { s.send with buffers := b }, send_offset := 0#usize } tcp
  | sentZero {span bytes tail tcp1} :
      Buffers.front inst s.send.buffers = ok (some span) →
      Octets.bytes inst span = ok bytes →
      core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        bytes { start := s.send_offset } = ok (some tail) →
      core.slice.Slice.is_empty tail = ok false →
      facade.send_data tcp tail = ok (.Sent 0#usize, tcp1) →
      SendOneRun inst facade s tcp .StopIdle s tcp1
  | sentFull {span bytes tail n tcp1 o b} :
      Buffers.front inst s.send.buffers = ok (some span) →
      Octets.bytes inst span = ok bytes →
      core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        bytes { start := s.send_offset } = ok (some tail) →
      core.slice.Slice.is_empty tail = ok false →
      facade.send_data tcp tail = ok (.Sent n, tcp1) →
      n ≠ 0#usize →
      n ≥ Slice.len tail →
      Buffers.pop inst s.send.buffers = ok (o, b) →
      SendOneRun inst facade s tcp .More
        { s with send := { s.send with buffers := b }, send_offset := 0#usize } tcp1
  | sentPartial {span bytes tail n tcp1 off'} :
      Buffers.front inst s.send.buffers = ok (some span) →
      Octets.bytes inst span = ok bytes →
      core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        bytes { start := s.send_offset } = ok (some tail) →
      core.slice.Slice.is_empty tail = ok false →
      facade.send_data tcp tail = ok (.Sent n, tcp1) →
      n ≠ 0#usize →
      ¬ (n ≥ Slice.len tail) →
      s.send_offset + n = ok off' →
      SendOneRun inst facade s tcp .StopChanged { s with send_offset := off' } tcp1
  | full {span bytes tail tcp1} :
      Buffers.front inst s.send.buffers = ok (some span) →
      Octets.bytes inst span = ok bytes →
      core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        bytes { start := s.send_offset } = ok (some tail) →
      core.slice.Slice.is_empty tail = ok false →
      facade.send_data tcp tail = ok (.Full, tcp1) →
      SendOneRun inst facade s tcp .StopIdle s tcp1
  | closed {span bytes tail tcp1 s1 cause} :
      Buffers.front inst s.send.buffers = ok (some span) →
      Octets.bytes inst span = ok bytes →
      core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        bytes { start := s.send_offset } = ok (some tail) →
      core.slice.Slice.is_empty tail = ok false →
      facade.send_data tcp tail = ok (.Closed, tcp1) →
      cause.code = 1#u64 →
      State.fail inst s cause = ok s1 →
      SendOneRun inst facade s tcp .StopChanged s1 tcp1

theorem state_send_one_effect (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) (s : State B N) (tcp : S)
    (out : StepOutcome) (s' : State B N) (tcp' : S) :
    State.send_one inst facade s tcp = ok (out, s', tcp') ↔
      SendOneRun inst facade s tcp out s' tcp' := by
  constructor
  · intro h
    unfold State.send_one at h
    obtain ⟨fr, hfr, h⟩ := bind_eq_ok_elim h
    cases fr with
    | none =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ho, hs, ht⟩ := h; subst ho; subst hs; subst ht
      exact .empty hfr
    | some span =>
      obtain ⟨bytes, hby, h⟩ := bind_eq_ok_elim h
      obtain ⟨otail, hget, h⟩ := bind_eq_ok_elim h
      cases otail with
      | none =>
        obtain ⟨⟨o, b⟩, hpop, h⟩ := bind_prod_eq_ok_elim h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨ho, hs, ht⟩ := h; subst ho; subst hs; subst ht
        exact .oob hfr hby hget hpop
      | some tail =>
        obtain ⟨isEmp, hemp, h⟩ := bind_eq_ok_elim h
        cases isEmp with
        | true =>
          rw [ite_t rfl] at h
          obtain ⟨⟨o, b⟩, hpop, h⟩ := bind_prod_eq_ok_elim h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨ho, hs, ht⟩ := h; subst ho; subst hs; subst ht
          exact .emptyTail hfr hby hget hemp hpop
        | false =>
          rw [ite_f Bool.false_ne_true] at h
          obtain ⟨⟨so, tcp1⟩, hsd, h⟩ := bind_prod_eq_ok_elim h
          dsimp only at h
          cases so with
          | Sent n =>
            dsimp only at h
            by_cases hz : n = 0#usize
            · subst hz
              rw [ite_t rfl] at h
              simp only [ok.injEq, Prod.mk.injEq] at h
              obtain ⟨ho, hs, ht⟩ := h; subst ho; subst hs; subst ht
              exact .sentZero hfr hby hget hemp hsd
            · rw [ite_f hz] at h
              by_cases hge : n ≥ Slice.len tail
              · rw [ite_t hge] at h
                obtain ⟨⟨o, b⟩, hpop, h⟩ := bind_prod_eq_ok_elim h
                simp only [ok.injEq, Prod.mk.injEq] at h
                obtain ⟨ho, hs, ht⟩ := h; subst ho; subst hs; subst ht
                exact .sentFull hfr hby hget hemp hsd hz hge hpop
              · rw [ite_f hge] at h
                obtain ⟨off', hadd, h⟩ := bind_eq_ok_elim h
                simp only [ok.injEq, Prod.mk.injEq] at h
                obtain ⟨ho, hs, ht⟩ := h; subst ho; subst hs; subst ht
                exact .sentPartial hfr hby hget hemp hsd hz hge hadd
          | Full =>
            simp only [ok.injEq, Prod.mk.injEq] at h
            obtain ⟨ho, hs, ht⟩ := h; subst ho; subst hs; subst ht
            exact .full hfr hby hget hemp hsd
          | Closed =>
            obtain ⟨s1, hf, h⟩ := bind_eq_ok_elim h
            simp only [ok.injEq, Prod.mk.injEq] at h
            obtain ⟨ho, hs, ht⟩ := h; subst ho; subst hs; subst ht
            exact .closed hfr hby hget hemp hsd rfl hf
  · intro h
    cases h with
    | empty hfr => simp only [State.send_one, hfr, bind_ok]
    | oob hfr hby hget hpop =>
      unfold State.send_one; rw [hfr, bind_ok]; dsimp only
      rw [hby, bind_ok, hget, bind_ok]; dsimp only; rw [hpop, bind_ok_prod]
    | emptyTail hfr hby hget hemp hpop =>
      unfold State.send_one; rw [hfr, bind_ok]; dsimp only
      rw [hby, bind_ok, hget, bind_ok]; dsimp only
      rw [hemp, bind_ok, ite_t rfl, hpop, bind_ok_prod]
    | sentZero hfr hby hget hemp hsd =>
      unfold State.send_one; rw [hfr, bind_ok]; dsimp only
      rw [hby, bind_ok, hget, bind_ok]; dsimp only
      rw [hemp, bind_ok, ite_f Bool.false_ne_true, hsd, bind_ok_prod]; dsimp only
      rw [ite_t rfl]
    | sentFull hfr hby hget hemp hsd hz hge hpop =>
      unfold State.send_one; rw [hfr, bind_ok]; dsimp only
      rw [hby, bind_ok, hget, bind_ok]; dsimp only
      rw [hemp, bind_ok, ite_f Bool.false_ne_true, hsd, bind_ok_prod]; dsimp only
      rw [ite_f hz, ite_t hge, hpop, bind_ok_prod]
    | sentPartial hfr hby hget hemp hsd hz hge hadd =>
      unfold State.send_one; rw [hfr, bind_ok]; dsimp only
      rw [hby, bind_ok, hget, bind_ok]; dsimp only
      rw [hemp, bind_ok, ite_f Bool.false_ne_true, hsd, bind_ok_prod]; dsimp only
      rw [ite_f hz, ite_f hge, hadd, bind_ok]
    | full hfr hby hget hemp hsd =>
      unfold State.send_one; rw [hfr, bind_ok]; dsimp only
      rw [hby, bind_ok, hget, bind_ok]; dsimp only
      rw [hemp, bind_ok, ite_f Bool.false_ne_true, hsd, bind_ok_prod]
    | closed hfr hby hget hemp hsd hcode hf =>
      rename_i cause
      cases cause
      dsimp only at hcode
      subst hcode
      unfold State.send_one; rw [hfr, bind_ok]; dsimp only
      rw [hby, bind_ok, hget, bind_ok]; dsimp only
      rw [hemp, bind_ok, ite_f Bool.false_ne_true, hsd, bind_ok_prod]; dsimp only
      rw [hf, bind_ok]

end SocketEffect
