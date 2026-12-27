module

public import ByteStreamProofs.Effect.Socket.ResultBind
import all FictionetInterfaceByteStream.Groups.socket_State_apply

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket
  fictionet_interface_byte_stream.buffers

set_option autoImplicit false

namespace SocketEffect

variable {B : Type} {N : Usize}

/-- Branching effect relation for `State.apply`. -/
inductive ApplyRun (inst : core.convert.AsRef B (Slice U8)) (s : State B N) :
    Give → Option (Event B) → State B N → Prop
  | nothing :
      ApplyRun inst s .Nothing none s
  | failure {f} :
      ApplyRun inst s (.Failure f) (some (.Failed f))
        { s with notices := { s.notices with failure := none } }
  | finish :
      ApplyRun inst s .Finish (some .WriteFinished)
        { s with notices := { s.notices with write_reported := true } }
  | close {wr} :
      Way.clear inst { s.recv with failed := true } = ok wr →
      ApplyRun inst s .Close (some .Closed)
        { s with recv := wr, notices := { s.notices with closed := true } }
  | dataNone {b} :
      Buffers.pop inst s.recv.buffers = ok (none, b) →
      ApplyRun inst s .Data none { s with recv := { s.recv with buffers := b } }
  | dataSome {span b} :
      Buffers.pop inst s.recv.buffers = ok (some span, b) →
      ApplyRun inst s .Data (some (.Data span))
        { s with recv := { s.recv with buffers := b } }
  | recvEnd :
      ApplyRun inst s .End (some (.Ended .Normal))
        { s with recv := { s.recv with ended := true } }

theorem state_apply_effect (inst : core.convert.AsRef B (Slice U8))
    (s : State B N) (g : Give) (ev : Option (Event B)) (s' : State B N) :
    State.apply inst s g = ok (ev, s') ↔ ApplyRun inst s g ev s' := by
  constructor
  · intro h
    unfold State.apply at h
    cases g with
    | Nothing =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨he, hs⟩ := h; subst he; subst hs; exact .nothing
    | Failure f =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨he, hs⟩ := h; subst he; subst hs; exact .failure
    | Finish =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨he, hs⟩ := h; subst he; subst hs; exact .finish
    | Close =>
      obtain ⟨wr, hwr, h⟩ := bind_eq_ok_elim h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨he, hs⟩ := h; subst he; subst hs; exact .close hwr
    | Data =>
      obtain ⟨⟨o, b⟩, hpop, h⟩ := bind_prod_eq_ok_elim h
      cases o with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨he, hs⟩ := h; subst he; subst hs; exact .dataNone hpop
      | some span =>
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨he, hs⟩ := h; subst he; subst hs; exact .dataSome hpop
    | End =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨he, hs⟩ := h; subst he; subst hs; exact .recvEnd
  · intro h
    cases h with
    | nothing => rfl
    | failure => rfl
    | finish => rfl
    | close hwr => simp only [State.apply, hwr, bind_ok]
    | dataNone hpop => unfold State.apply; dsimp only; rw [hpop, bind_ok_prod]
    | dataSome hpop => unfold State.apply; dsimp only; rw [hpop, bind_ok_prod]
    | recvEnd => rfl

end SocketEffect
