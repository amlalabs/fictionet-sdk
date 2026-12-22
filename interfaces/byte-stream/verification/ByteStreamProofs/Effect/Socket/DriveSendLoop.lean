module

public import ByteStreamProofs.Effect.Socket.ResultBind
import all FictionetInterfaceByteStream.Groups.socket_State_drive_send_loop_body

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket

set_option autoImplicit false

namespace SocketEffect

variable {B S : Type} {N : Usize}

/-- Inductive effect relation for `State.drive_send_loop`. -/
inductive DriveSendLoopRun (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) :
    State B N → S → Bool → Usize → State B N → S → Bool → Prop
  | zero {s tcp moved} :
      DriveSendLoopRun inst facade s tcp moved 0#usize s tcp moved
  | more {s tcp moved rem s1 tcp1 rem1 sf tcpf movedf} :
      rem > 0#usize →
      State.send_one inst facade s tcp = ok (.More, s1, tcp1) →
      rem - 1#usize = ok rem1 →
      DriveSendLoopRun inst facade s1 tcp1 true rem1 sf tcpf movedf →
      DriveSendLoopRun inst facade s tcp moved rem sf tcpf movedf
  | stopChanged {s tcp moved rem s1 tcp1} :
      rem > 0#usize →
      State.send_one inst facade s tcp = ok (.StopChanged, s1, tcp1) →
      DriveSendLoopRun inst facade s tcp moved rem s1 tcp1 true
  | stopIdle {s tcp moved rem s1 tcp1} :
      rem > 0#usize →
      State.send_one inst facade s tcp = ok (.StopIdle, s1, tcp1) →
      DriveSendLoopRun inst facade s tcp moved rem s1 tcp1 moved

theorem state_drive_send_loop_effect (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) (s : State B N) (tcp : S) (moved : Bool) (rem : Usize)
    (s' : State B N) (tcp' : S) (moved' : Bool) :
    State.drive_send_loop inst facade s tcp moved rem = ok (s', tcp', moved') ↔
      DriveSendLoopRun inst facade s tcp moved rem s' tcp' moved' := by
  constructor
  · intro hloop
    suffices ∀ k (s : State B N) (tcp : S) (moved : Bool) (rem : Usize),
        rem.val = k →
        State.drive_send_loop inst facade s tcp moved rem = ok (s', tcp', moved') →
        DriveSendLoopRun inst facade s tcp moved rem s' tcp' moved' by
      exact this rem.val s tcp moved rem rfl hloop
    intro k
    induction k with
    | zero =>
      intro s tcp moved rem hrem hloop
      have hz : rem = 0#usize := UScalar.eq_of_val_eq hrem
      subst hz
      unfold State.drive_send_loop at hloop
      rw [Std.loop] at hloop
      have hng : ¬ (0#usize > 0#usize) := by decide
      simp only [State.drive_send_loop.body, ite_f hng, bind_ok, ok.injEq, Prod.mk.injEq] at hloop
      obtain ⟨hs, ht, hm⟩ := hloop; subst hs; subst ht; subst hm
      exact .zero
    | succ k ih =>
      intro s tcp moved rem hrem hloop
      unfold State.drive_send_loop at hloop
      rw [Std.loop] at hloop
      have h0 : (0#usize).val = 0 := rfl
      have hgt : rem > 0#usize := (UScalar.lt_equiv 0#usize rem).mpr (by omega)
      dsimp only at hloop
      obtain ⟨cf, hbody, hloop⟩ := bind_eq_ok_elim hloop
      unfold State.drive_send_loop.body at hbody
      rw [ite_t hgt] at hbody
      obtain ⟨⟨out, s1, tcp1⟩, hone, hbody⟩ := bind_prod3_eq_ok_elim hbody
      dsimp only at hbody
      cases out with
      | More =>
        obtain ⟨rem1, hsub, hbody⟩ := bind_eq_ok_elim hbody
        have hcf : ControlFlow.cont (s1, tcp1, true, rem1) = cf := ok.injEq.mp hbody
        subst hcf
        have hsubv : rem1.val = k := usize_sub_one_val hrem hsub
        exact .more hgt hone hsub (ih s1 tcp1 true rem1 hsubv hloop)
      | StopChanged =>
        have hcf : ControlFlow.done (s1, tcp1, true) = cf := ok.injEq.mp hbody
        subst hcf
        simp only [ok.injEq, Prod.mk.injEq] at hloop
        obtain ⟨hs, ht, hm⟩ := hloop; subst hs; subst ht; subst hm
        exact .stopChanged hgt hone
      | StopIdle =>
        have hcf : ControlFlow.done (s1, tcp1, moved) = cf := ok.injEq.mp hbody
        subst hcf
        simp only [ok.injEq, Prod.mk.injEq] at hloop
        obtain ⟨hs, ht, hm⟩ := hloop; subst hs; subst ht; subst hm
        exact .stopIdle hgt hone
  · intro hrun
    induction hrun with
    | zero =>
      unfold State.drive_send_loop
      rw [Std.loop]
      have hng : ¬ (0#usize > 0#usize) := by decide
      simp only [State.drive_send_loop.body, ite_f hng, bind_ok]
    | more hgt hone hsub _ ih =>
      unfold State.drive_send_loop
      rw [Std.loop]
      dsimp only
      rw [State.drive_send_loop.body, ite_t hgt, hone, bind_ok_prod3]
      dsimp only
      rw [hsub, bind_ok, bind_ok]
      exact ih
    | stopChanged hgt hone =>
      unfold State.drive_send_loop
      rw [Std.loop]
      dsimp only
      rw [State.drive_send_loop.body, ite_t hgt, hone, bind_ok_prod3]
      dsimp only
      rw [bind_ok]
    | stopIdle hgt hone =>
      unfold State.drive_send_loop
      rw [Std.loop]
      dsimp only
      rw [State.drive_send_loop.body, ite_t hgt, hone, bind_ok_prod3]
      dsimp only
      rw [bind_ok]

end SocketEffect
