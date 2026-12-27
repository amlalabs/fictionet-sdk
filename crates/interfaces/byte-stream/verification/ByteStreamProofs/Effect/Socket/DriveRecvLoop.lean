module

public import ByteStreamProofs.Effect.Socket.ResultBind
import all FictionetInterfaceByteStream.Groups.socket_State_drive_recv_loop_body

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket
  fictionet_interface_byte_stream.buffers

set_option autoImplicit false

namespace SocketEffect

variable {B S M : Type} {N : Usize}

/-- Complete inductive effect relation for `State.drive_recv_loop`. -/
inductive DriveRecvLoopRun (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (cl : core.clone.Clone B)
    (facade : TcpSocketFacade S) (mk : MakeBuffer M B) :
    State B N → S → M → Bool → Usize → State B N → S → M → Bool → Prop
  | zero {s tcp make moved} :
      DriveRecvLoopRun inst asMut cl facade mk s tcp make moved 0#usize s tcp make moved
  | probeMoved {s tcp make moved rem s1 tcp1} :
      rem > 0#usize →
      facade.recv_ready tcp = ok 0#usize →
      State.probe_recv_end inst facade s tcp = ok (true, s1, tcp1) →
      DriveRecvLoopRun inst asMut cl facade mk s tcp make moved rem s1 tcp1 make true
  | probeIdle {s tcp make moved rem s1 tcp1} :
      rem > 0#usize →
      facade.recv_ready tcp = ok 0#usize →
      State.probe_recv_end inst facade s tcp = ok (false, s1, tcp1) →
      DriveRecvLoopRun inst asMut cl facade mk s tcp make moved rem s1 tcp1 make moved
  | noRoom {s tcp make moved rem ready} :
      rem > 0#usize →
      facade.recv_ready tcp = ok ready →
      ready ≠ 0#usize →
      Buffers.room inst s.recv.buffers = ok false →
      DriveRecvLoopRun inst asMut cl facade mk s tcp make moved rem s tcp make moved
  | recvMore {s tcp make moved rem ready s1 tcp1 make1 rem1 sf tcpf makef movedf} :
      rem > 0#usize →
      facade.recv_ready tcp = ok ready →
      ready ≠ 0#usize →
      Buffers.room inst s.recv.buffers = ok true →
      State.recv_one inst asMut cl facade mk s tcp make ready = ok (.More, s1, tcp1, make1) →
      rem - 1#usize = ok rem1 →
      DriveRecvLoopRun inst asMut cl facade mk s1 tcp1 make1 true rem1 sf tcpf makef movedf →
      DriveRecvLoopRun inst asMut cl facade mk s tcp make moved rem sf tcpf makef movedf
  | recvStopChanged {s tcp make moved rem ready s1 tcp1 make1} :
      rem > 0#usize →
      facade.recv_ready tcp = ok ready →
      ready ≠ 0#usize →
      Buffers.room inst s.recv.buffers = ok true →
      State.recv_one inst asMut cl facade mk s tcp make ready =
        ok (.StopChanged, s1, tcp1, make1) →
      DriveRecvLoopRun inst asMut cl facade mk s tcp make moved rem s1 tcp1 make1 true
  | recvStopIdle {s tcp make moved rem ready s1 tcp1 make1} :
      rem > 0#usize →
      facade.recv_ready tcp = ok ready →
      ready ≠ 0#usize →
      Buffers.room inst s.recv.buffers = ok true →
      State.recv_one inst asMut cl facade mk s tcp make ready = ok (.StopIdle, s1, tcp1, make1) →
      DriveRecvLoopRun inst asMut cl facade mk s tcp make moved rem s1 tcp1 make1 moved

theorem state_drive_recv_loop_effect (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (cl : core.clone.Clone B)
    (facade : TcpSocketFacade S) (mk : MakeBuffer M B)
    (s : State B N) (tcp : S) (make : M) (moved : Bool) (rem : Usize)
    (s' : State B N) (tcp' : S) (make' : M) (moved' : Bool) :
    State.drive_recv_loop inst asMut cl facade mk s tcp make moved rem =
      ok (s', tcp', make', moved') ↔
      DriveRecvLoopRun inst asMut cl facade mk s tcp make moved rem s' tcp' make' moved' := by
  constructor
  · intro hloop
    suffices ∀ k (s : State B N) (tcp : S) (make : M) (moved : Bool) (rem : Usize),
        rem.val = k →
        State.drive_recv_loop inst asMut cl facade mk s tcp make moved rem =
          ok (s', tcp', make', moved') →
        DriveRecvLoopRun inst asMut cl facade mk s tcp make moved rem s' tcp' make' moved' by
      exact this rem.val s tcp make moved rem rfl hloop
    intro k
    induction k with
    | zero =>
      intro s tcp make moved rem hrem hloop
      have hz : rem = 0#usize := UScalar.eq_of_val_eq hrem
      subst hz
      unfold State.drive_recv_loop at hloop
      rw [Std.loop] at hloop
      have hng : ¬ (0#usize > 0#usize) := by decide
      simp only [State.drive_recv_loop.body, ite_f hng, bind_ok, ok.injEq, Prod.mk.injEq] at hloop
      obtain ⟨hs, ht, hmk, hm⟩ := hloop; subst hs; subst ht; subst hmk; subst hm
      exact .zero
    | succ k ih =>
      intro s tcp make moved rem hrem hloop
      unfold State.drive_recv_loop at hloop
      rw [Std.loop] at hloop
      have h0 : (0#usize).val = 0 := rfl
      have hgt : rem > 0#usize := (UScalar.lt_equiv 0#usize rem).mpr (by omega)
      dsimp only at hloop
      obtain ⟨cf, hbody, hloop⟩ := bind_eq_ok_elim hloop
      unfold State.drive_recv_loop.body at hbody
      rw [ite_t hgt] at hbody
      obtain ⟨ready, hrdy, hbody⟩ := bind_eq_ok_elim hbody
      by_cases hz : ready = 0#usize
      · subst hz
        rw [ite_t rfl] at hbody
        obtain ⟨⟨bm, s1, tcp1⟩, hpr, hbody⟩ := bind_prod3_eq_ok_elim hbody
        dsimp only at hbody
        cases bm with
        | true =>
          rw [ite_t rfl] at hbody
          have hcf := ok.injEq.mp hbody; subst hcf
          simp only [ok.injEq, Prod.mk.injEq] at hloop
          obtain ⟨hs, ht, hmk, hm⟩ := hloop; subst hs; subst ht; subst hmk; subst hm
          exact .probeMoved hgt hrdy hpr
        | false =>
          rw [ite_f Bool.false_ne_true] at hbody
          have hcf := ok.injEq.mp hbody; subst hcf
          simp only [ok.injEq, Prod.mk.injEq] at hloop
          obtain ⟨hs, ht, hmk, hm⟩ := hloop; subst hs; subst ht; subst hmk; subst hm
          exact .probeIdle hgt hrdy hpr
      · rw [ite_f hz] at hbody
        obtain ⟨hasRoom, hrm, hbody⟩ := bind_eq_ok_elim hbody
        cases hasRoom with
        | false =>
          rw [ite_f Bool.false_ne_true] at hbody
          have hcf := ok.injEq.mp hbody; subst hcf
          simp only [ok.injEq, Prod.mk.injEq] at hloop
          obtain ⟨hs, ht, hmk, hm⟩ := hloop; subst hs; subst ht; subst hmk; subst hm
          exact .noRoom hgt hrdy hz hrm
        | true =>
          rw [ite_t rfl] at hbody
          obtain ⟨⟨out, s1, tcp1, make1⟩, hone, hbody⟩ := bind_prod4_eq_ok_elim hbody
          dsimp only at hbody
          cases out with
          | More =>
            obtain ⟨rem1, hsub, hbody⟩ := bind_eq_ok_elim hbody
            have hcf := ok.injEq.mp hbody; subst hcf
            have hsubv : rem1.val = k := usize_sub_one_val hrem hsub
            exact .recvMore hgt hrdy hz hrm hone hsub (ih s1 tcp1 make1 true rem1 hsubv hloop)
          | StopChanged =>
            have hcf := ok.injEq.mp hbody; subst hcf
            simp only [ok.injEq, Prod.mk.injEq] at hloop
            obtain ⟨hs, ht, hmk, hm⟩ := hloop; subst hs; subst ht; subst hmk; subst hm
            exact .recvStopChanged hgt hrdy hz hrm hone
          | StopIdle =>
            have hcf := ok.injEq.mp hbody; subst hcf
            simp only [ok.injEq, Prod.mk.injEq] at hloop
            obtain ⟨hs, ht, hmk, hm⟩ := hloop; subst hs; subst ht; subst hmk; subst hm
            exact .recvStopIdle hgt hrdy hz hrm hone
  · intro hrun
    induction hrun with
    | zero =>
      unfold State.drive_recv_loop
      rw [Std.loop]
      have hng : ¬ (0#usize > 0#usize) := by decide
      simp only [State.drive_recv_loop.body, ite_f hng, bind_ok]
    | probeMoved hgt hrdy hpr =>
      unfold State.drive_recv_loop
      rw [Std.loop]
      dsimp only
      rw [State.drive_recv_loop.body, ite_t hgt, hrdy, bind_ok, ite_t rfl, hpr, bind_ok_prod3,
        ite_t rfl, bind_ok]
    | probeIdle hgt hrdy hpr =>
      unfold State.drive_recv_loop
      rw [Std.loop]
      dsimp only
      rw [State.drive_recv_loop.body, ite_t hgt, hrdy, bind_ok, ite_t rfl, hpr, bind_ok_prod3,
        ite_f Bool.false_ne_true, bind_ok]
    | noRoom hgt hrdy hz hrm =>
      unfold State.drive_recv_loop
      rw [Std.loop]
      dsimp only
      rw [State.drive_recv_loop.body, ite_t hgt, hrdy, bind_ok, ite_f hz, hrm, bind_ok,
        ite_f Bool.false_ne_true, bind_ok]
    | recvMore hgt hrdy hz hrm hone hsub _ ih =>
      unfold State.drive_recv_loop
      rw [Std.loop]
      dsimp only
      rw [State.drive_recv_loop.body, ite_t hgt, hrdy, bind_ok, ite_f hz, hrm, bind_ok,
        ite_t rfl, hone, bind_ok_prod4]
      dsimp only
      rw [hsub, bind_ok, bind_ok]
      exact ih
    | recvStopChanged hgt hrdy hz hrm hone =>
      unfold State.drive_recv_loop
      rw [Std.loop]
      dsimp only
      rw [State.drive_recv_loop.body, ite_t hgt, hrdy, bind_ok, ite_f hz, hrm, bind_ok,
        ite_t rfl, hone, bind_ok_prod4]
      dsimp only
      rw [bind_ok]
    | recvStopIdle hgt hrdy hz hrm hone =>
      unfold State.drive_recv_loop
      rw [Std.loop]
      dsimp only
      rw [State.drive_recv_loop.body, ite_t hgt, hrdy, bind_ok, ite_f hz, hrm, bind_ok,
        ite_t rfl, hone, bind_ok_prod4]
      dsimp only
      rw [bind_ok]

end SocketEffect
