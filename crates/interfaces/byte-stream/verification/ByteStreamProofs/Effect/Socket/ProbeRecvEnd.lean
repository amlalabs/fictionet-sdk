module

public import ByteStreamProofs.Effect.Socket.ResultBind
import all FictionetInterfaceByteStream.Groups.socket_State_probe_recv_end

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket

set_option autoImplicit false

namespace SocketEffect

variable {B S : Type} {N : Usize}

/-- Empty slice passed to `facade.recv_data` when probing for peer FIN or reset. -/
abbrev emptyRecvSlice : Slice U8 := (Array.to_slice_mut (Std.Array.empty Std.U8)).1

/-- Complete branching effect relation for `State.probe_recv_end`. -/
inductive ProbeRecvEndRun (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) (s : State B N) (tcp : S) :
    Bool → State B N → S → Prop
  | data {n tcp1 dst1} :
      facade.recv_data tcp emptyRecvSlice = ok (.Data n, tcp1, dst1) →
      ProbeRecvEndRun inst facade s tcp false s tcp1
  | empty {tcp1 dst1} :
      facade.recv_data tcp emptyRecvSlice = ok (.Empty, tcp1, dst1) →
      ProbeRecvEndRun inst facade s tcp false s tcp1
  | finished {tcp1 dst1} :
      facade.recv_data tcp emptyRecvSlice = ok (.Finished, tcp1, dst1) →
      ProbeRecvEndRun inst facade s tcp true
        { s with recv := { s.recv with sealed := true } } tcp1
  | reset {tcp1 dst1 s1 cause} :
      facade.recv_data tcp emptyRecvSlice = ok (.Reset, tcp1, dst1) →
      cause.code = 1#u64 →
      State.fail inst s cause = ok s1 →
      ProbeRecvEndRun inst facade s tcp true s1 tcp1

theorem state_probe_recv_end_effect (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) (s : State B N) (tcp : S)
    (moved : Bool) (s' : State B N) (tcp' : S) :
    State.probe_recv_end inst facade s tcp = ok (moved, s', tcp') ↔
      ProbeRecvEndRun inst facade s tcp moved s' tcp' := by
  constructor
  · intro h
    unfold State.probe_recv_end at h
    simp only [lift, bind_ok] at h
    obtain ⟨⟨ro, tcp1, dst1⟩, hrecv, h⟩ := bind_prod3_eq_ok_elim h
    dsimp only at h
    cases ro with
    | Data n =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hm, hs, ht⟩ := h; subst hm; subst hs; subst ht
      exact .data hrecv
    | Empty =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hm, hs, ht⟩ := h; subst hm; subst hs; subst ht
      exact .empty hrecv
    | Finished =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hm, hs, ht⟩ := h; subst hm; subst hs; subst ht
      exact .finished hrecv
    | Reset =>
      obtain ⟨s1, hf, h⟩ := bind_eq_ok_elim h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hm, hs, ht⟩ := h; subst hm; subst hs; subst ht
      exact .reset hrecv rfl hf
  · intro h
    have heta : (Std.Array.empty U8).to_slice_mut =
        (emptyRecvSlice, (Std.Array.empty U8).to_slice_mut.2) := rfl
    cases h with
    | data hrecv =>
      unfold State.probe_recv_end
      rw [lift, heta, bind_ok_prod, hrecv, bind_ok_prod3]
    | empty hrecv =>
      unfold State.probe_recv_end
      rw [lift, heta, bind_ok_prod, hrecv, bind_ok_prod3]
    | finished hrecv =>
      unfold State.probe_recv_end
      rw [lift, heta, bind_ok_prod, hrecv, bind_ok_prod3]
    | reset hrecv hcode hf =>
      rename_i cause
      cases cause
      dsimp only at hcode
      subst hcode
      unfold State.probe_recv_end
      rw [lift, heta, bind_ok_prod, hrecv, bind_ok_prod3]
      dsimp only
      rw [hf, bind_ok]

end SocketEffect
