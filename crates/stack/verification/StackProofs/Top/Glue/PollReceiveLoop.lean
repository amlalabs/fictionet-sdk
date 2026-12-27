import StackProofs.Top.Glue.PollReceiveLoopRefine
import CoreProofs.Lemmas.Loop.Admissible

/-! # The runs of `receive_frames`

Every frame received from the device goes through the entrance of its medium
(`deliverForBranch`), followed by `Device.release`. When `Device.receive` answers
`none`, the loop stops immediately without calling `Device.release`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-! ## Device RX trace, joined arrival run, and `receive_frames_loop` simulation -/

/-- Exact device-level RX observation trace at `timestamp`: every `some frame`
is followed by one `Device.release`, and `none` stops with no `release`. -/
inductive RxDeviceTrace {D : Type} (dev : device.Device D) (timestamp : time.Instant) :
    D → List (Slice U8) → D → Prop where
  | none {d d₁ : D}
      (recvNone : dev.receive d timestamp = ok (none, d₁)) :
      RxDeviceTrace dev timestamp d [] d₁
  | frame {d d₁ d₂ d₃ : D} {frame : Slice U8} {rest : List (Slice U8)}
      (recvSome : dev.receive d timestamp = ok (some frame, d₁))
      (rel : dev.release d₁ = ok d₂)
      (tail : RxDeviceTrace dev timestamp d₂ rest d₃) :
      RxDeviceTrace dev timestamp d (frame :: rest) d₃

/-- Finite sequence of `ifaceArrive` calls at `now` for the exact frames received. -/
inductive JoinArriveRun
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (now : U64) :
    Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses →
    List (Slice U8) →
    Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Prop where
  | nil {j : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses} :
      JoinArriveRun tcpMem udpMem now j [] j
  | cons {j j₁ j₂ : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
      {frame : Slice U8} {rest : List (Slice U8)} {answer : _}
      (step : StackGlue.ifaceArrive tcpMem udpMem R MB j now { bytes := frame } = ok (answer, j₁))
      (tail : JoinArriveRun tcpMem udpMem now j₁ rest j₂) :
      JoinArriveRun tcpMem udpMem now j (frame :: rest) j₂

/-- Inductive run of `iface.ingress.InterfaceOf.receive_frames_loop`. -/
inductive ReceiveLoopRun {D : Type} (IS_IP ACQUIRING : Bool)
    (dev : device.Device D)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (timestamp : time.Instant) :
    iface.InterfaceOf R MB → D →
    sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses →
    Bool →
    (Bool × iface.InterfaceOf R MB × D ×
      sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses) → Prop where
  | stop {s : iface.InterfaceOf R MB} {d d₁ : D}
      {ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {received : Bool}
      (recvNone : dev.receive d timestamp = ok (none, d₁)) :
      ReceiveLoopRun IS_IP ACQUIRING dev tcp udp timestamp s d ss received (received, s, d₁, ss)
  | step {s : iface.InterfaceOf R MB} {st₁ : Stack R MB} {d d₁ d₂ : D}
      {ss ss₁ : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {received : Bool} {frame : Slice U8}
      {res : Bool × iface.InterfaceOf R MB × D ×
        sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      (recvSome : dev.receive d timestamp = ok (some frame, d₁))
      (delivered : deliverForBranch IS_IP ACQUIRING tcp udp s.stack ss frame = ok (st₁, ss₁))
      (rel : dev.release d₁ = ok d₂)
      (tail : ReceiveLoopRun IS_IP ACQUIRING dev tcp udp timestamp
        { s with stack := st₁ } d₂ ss₁ true res) :
      ReceiveLoopRun IS_IP ACQUIRING dev tcp udp timestamp s d ss received res

/-- Bidirectional `partial_fixpoint` characterization of `receive_frames_loop`. -/
theorem receive_frames_loop_iff {D : Type} (IS_IP ACQUIRING : Bool)
    (dev : device.Device D)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (timestamp : time.Instant)
    (s : iface.InterfaceOf R MB) (d : D)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (received : Bool)
    (res : Bool × iface.InterfaceOf R MB × D ×
      sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses) :
    iface.ingress.InterfaceOf.receive_frames_loop IS_IP ACQUIRING dev tcp udp timestamp
      s d ss received = ok res ↔
    ReceiveLoopRun IS_IP ACQUIRING dev tcp udp timestamp s d ss received res := by
  constructor
  · intro h
    revert s d ss received res h
    apply iface.ingress.InterfaceOf.receive_frames_loop.fixpoint_induct
      (motive := fun f => ∀ s d ss received res, f s d ss received = ok res →
        ReceiveLoopRun IS_IP ACQUIRING dev tcp udp timestamp s d ss received res)
    · exact Loop.answers_admissible4 (fun s d ss received res =>
        ReceiveLoopRun IS_IP ACQUIRING dev tcp udp timestamp s d ss received res)
    · intro f ih s d ss received res h
      dsimp only at h
      obtain ⟨⟨o, d₁⟩, hrecv, h⟩ := Library.bind_ok_inv h
      cases o with
      | none =>
        cases Library.ok_inj h
        exact .stop hrecv
      | some frame =>
        obtain ⟨⟨i, c, b, st₁, ss₁⟩, hdel, h⟩ := Library.bind_ok_inv h
        have hbranch : i = s.now ∧ c = s.cx ∧ b = s.changed ∧
            deliverForBranch IS_IP ACQUIRING tcp udp s.stack ss frame = ok (st₁, ss₁) := by
          unfold deliverForBranch
          cases ACQUIRING with
          | true =>
            simp only [↓reduceIte] at hdel ⊢
            obtain ⟨⟨st', ss'⟩, hd, hret⟩ := Library.bind_ok_inv hdel
            cases Library.ok_inj hret
            exact ⟨rfl, rfl, rfl, hd⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hdel ⊢
            cases IS_IP with
            | true =>
              simp only [↓reduceIte] at hdel ⊢
              obtain ⟨⟨st', ss'⟩, hd, hret⟩ := Library.bind_ok_inv hdel
              cases Library.ok_inj hret
              exact ⟨rfl, rfl, rfl, hd⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hdel ⊢
              obtain ⟨⟨st', ss'⟩, hd, hret⟩ := Library.bind_ok_inv hdel
              cases Library.ok_inj hret
              exact ⟨rfl, rfl, rfl, hd⟩
        obtain ⟨rfl, rfl, rfl, hdeliv⟩ := hbranch
        obtain ⟨d₂, hrel, h⟩ := Library.bind_ok_inv h
        exact .step hrecv hdeliv hrel (ih { s with stack := st₁ } d₂ ss₁ true res h)
  · intro run
    induction run with
    | stop recvNone =>
      rw [iface.ingress.InterfaceOf.receive_frames_loop.eq_def]
      simp only [recvNone, Std.bind_ok, uncurry_apply_pair]
    | @step s st₁ d d₁ d₂ ss ss₁ received frame res recvSome delivered rel _ ih =>
      rw [iface.ingress.InterfaceOf.receive_frames_loop.eq_def]
      simp only [recvSome, Std.bind_ok, uncurry_apply_pair]
      unfold deliverForBranch at delivered
      cases ACQUIRING with
      | true =>
        simp only [↓reduceIte] at delivered ⊢
        simp only [delivered, rel, Std.bind_ok, uncurry_apply_pair]
        exact ih
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at delivered ⊢
        cases IS_IP with
        | true =>
          simp only [↓reduceIte] at delivered ⊢
          simp only [delivered, rel, Std.bind_ok, uncurry_apply_pair]
          exact ih
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at delivered ⊢
          simp only [delivered, rel, Std.bind_ok, uncurry_apply_pair]
          exact ih

/-- Any terminating `ReceiveLoopRun` extracts the exact `RxDeviceTrace` (every
`some` released, `none` not released) and the exact returned `received` flag. -/
theorem receive_loop_run_rx_trace {D : Type} {IS_IP ACQUIRING : Bool}
    {dev : device.Device D}
    {tcp : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {timestamp : time.Instant}
    {s s' : iface.InterfaceOf R MB} {d d' : D}
    {ss ss' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {received received' : Bool}
    (run : ReceiveLoopRun IS_IP ACQUIRING dev tcp udp timestamp s d ss received (received', s', d', ss')) :
    ∃ frames, RxDeviceTrace dev timestamp d frames d' ∧ received' = (received || !frames.isEmpty) := by
  have aux : ∀ {s : iface.InterfaceOf R MB} {d ss received res},
      ReceiveLoopRun IS_IP ACQUIRING dev tcp udp timestamp s d ss received res →
      ∃ frames, RxDeviceTrace dev timestamp d frames res.2.2.1 ∧ res.1 = (received || !frames.isEmpty) := by
    intro s d ss received res hrun
    induction hrun with
    | stop recvNone => exact ⟨[], .none recvNone, by simp⟩
    | step recvSome _ rel _ ih =>
      obtain ⟨rest, trace, hrec⟩ := ih
      refine ⟨_ :: rest, .frame recvSome rel trace, ?_⟩
      simpa using hrec
  exact aux run

#print axioms receive_frames_loop_iff
#print axioms receive_loop_run_rx_trace
end StackGlue.Poll
