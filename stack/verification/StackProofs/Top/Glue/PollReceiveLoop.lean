import StackProofs.Top.Glue.PollReceiveLoopRefine
import CoreProofs.Lemmas.Loop.Admissible

/-! # Typed `receive_frames` loop simulation against the joined layers

Every frame received from the device goes through `Stack.deliver_frame` (or the
bare-IP / Ethernet fast entrances, which agree with `deliver_frame` on their
medium), matching one `Chain (Chain Link Ip) (Pair Tcp Udp)` arrival step under
`Poll.Related`, followed by `Device.release`. When `Device.receive` answers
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

/-- Main Step-2 loop simulation: for any finite `RxDeviceTrace`, `receive_frames_loop`
terminates with the exact `received || !frames.isEmpty` flag, matches a
`JoinArriveRun` over the exact received frame bytes at `s.stack.last_now`,
preserves `Poll.Related`, `networkPending`, `transportPending`, `s.now`, `s.cx`,
`s.changed`, `last_now`, `turn`, `medium`, and any per-frame invariant `Inv`. -/
theorem receive_frames_loop_sim {D : Type} (IS_IP ACQUIRING : Bool)
    (dev : device.Device D)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (timestamp : time.Instant)
    (Inv : iface.InterfaceOf R MB →
      sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses →
      Control → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Prop)
    (stepReady : ∀ s ss control joined frame,
      Related s ss control joined → Inv s ss control joined →
      FrameStepHyp tcp udp s ss control frame ∧
        ∃ answer joined',
          StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
            udp.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now { bytes := frame } =
            ok (answer, joined'))
    (stepInv : ∀ s ss control joined frame st' ss' answer joined',
      Related s ss control joined → Inv s ss control joined →
      Stack.deliver_frame (socketUpper tcp udp) s.stack ss frame = ok (st', ss') →
      StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now { bytes := frame } =
        ok (answer, joined') →
      Related { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined' →
      Inv { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined')
    {s : iface.InterfaceOf R MB} {d d' : D}
    {ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control}
    {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {frames : List (Slice U8)} {received : Bool}
    (trace : RxDeviceTrace dev timestamp d frames d')
    (mediumOk : ACQUIRING = false →
      (IS_IP = true → s.stack.link.medium = .Ip) ∧ (IS_IP = false → s.stack.link.medium = .Ethernet))
    (related : Related s ss control joined)
    (inv : Inv s ss control joined) :
    ∃ s' ss' control' joined',
      iface.ingress.InterfaceOf.receive_frames_loop IS_IP ACQUIRING dev tcp udp timestamp
        s d ss received = ok (received || !frames.isEmpty, s', d', ss') ∧
      JoinArriveRun tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now joined frames joined' ∧
      Related s' ss' control' joined' ∧
      control'.networkPending = control.networkPending ∧
      control'.transportPending = control.transportPending ∧
      s'.now = s.now ∧ s'.cx = s.cx ∧ s'.changed = s.changed ∧
      s'.stack.last_now = s.stack.last_now ∧
      s'.stack.turn = s.stack.turn ∧
      s'.stack.link.medium = s.stack.link.medium ∧
      Inv s' ss' control' joined' := by
  induction trace generalizing s ss control joined received with
  | none recvNone =>
    refine ⟨s, ss, control, joined, ?_, .nil, Related.frame related id rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv⟩
    simp only [List.isEmpty_nil, Bool.not_true, Bool.or_false]
    exact (receive_frames_loop_iff IS_IP ACQUIRING dev tcp udp timestamp s _ ss received _).mpr
      (.stop recvNone)
  | @frame d₀ d₁ d₂ d₃ frame rest recvSome rel _ ih =>
    obtain ⟨hyp, answer, joined₁, harr⟩ := stepReady s ss control joined frame related inv
    obtain ⟨st₁, ss₁, hbranch, _, hrel₁, hnow₁, hturn₁, hmed₁⟩ :=
      deliver_branch_related IS_IP ACQUIRING tcp udp mediumOk related hyp harr
    have hdeliv₁ : Stack.deliver_frame (socketUpper tcp udp) s.stack ss frame = ok (st₁, ss₁) := by
      rwa [deliver_branch_eq IS_IP ACQUIRING tcp udp s.stack ss frame mediumOk] at hbranch
    have hinv₁ := stepInv s ss control joined frame st₁ ss₁ answer joined₁ related inv hdeliv₁ harr hrel₁
    have mediumOk₁ : ACQUIRING = false →
        (IS_IP = true → ({ s with stack := st₁ } : iface.InterfaceOf R MB).stack.link.medium = .Ip) ∧
        (IS_IP = false → ({ s with stack := st₁ } : iface.InterfaceOf R MB).stack.link.medium = .Ethernet) := by
      intro hna
      obtain ⟨hIp, hEth⟩ := mediumOk hna
      exact ⟨fun h => hmed₁.trans (hIp h), fun h => hmed₁.trans (hEth h)⟩
    obtain ⟨s', ss', control', joined', hloop, hrun, hrel', hnp', htp', hnow', hcx', hch',
      hlast', hturn', hmed', hinv'⟩ :=
      ih (s := { s with stack := st₁ }) (ss := ss₁)
        (control := { control with holder := joined₁.upper.holder })
        (joined := joined₁) (received := true) mediumOk₁ hrel₁ hinv₁
    have hflag : (true || !rest.isEmpty) = (received || !(frame :: rest).isEmpty) := by simp
    have hloop' : iface.ingress.InterfaceOf.receive_frames_loop IS_IP ACQUIRING dev tcp udp timestamp
        s d₀ ss received = ok (received || !(frame :: rest).isEmpty, s', d₃, ss') := by
      rw [← hflag]
      refine (receive_frames_loop_iff IS_IP ACQUIRING dev tcp udp timestamp s d₀ ss received _).mpr ?_
      exact .step recvSome hbranch rel
        ((receive_frames_loop_iff IS_IP ACQUIRING dev tcp udp timestamp _ d₂ ss₁ true _).mp hloop)
    refine ⟨s', ss', control', joined', hloop', .cons harr (hnow₁ ▸ hrun), hrel',
      hnp', htp', hnow', hcx', hch', hlast'.trans hnow₁, hturn'.trans hturn₁, hmed'.trans hmed₁, hinv'⟩

/-- Public `receive_frames` simulation corollary (`received = false`, returned
flag is `!frames.isEmpty`). -/
theorem receive_frames_sim {D : Type} (IS_IP ACQUIRING : Bool)
    (dev : device.Device D)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (timestamp : time.Instant)
    (Inv : iface.InterfaceOf R MB →
      sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses →
      Control → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Prop)
    (stepReady : ∀ s ss control joined frame,
      Related s ss control joined → Inv s ss control joined →
      FrameStepHyp tcp udp s ss control frame ∧
        ∃ answer joined',
          StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
            udp.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now { bytes := frame } =
            ok (answer, joined'))
    (stepInv : ∀ s ss control joined frame st' ss' answer joined',
      Related s ss control joined → Inv s ss control joined →
      Stack.deliver_frame (socketUpper tcp udp) s.stack ss frame = ok (st', ss') →
      StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now { bytes := frame } =
        ok (answer, joined') →
      Related { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined' →
      Inv { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined')
    {s : iface.InterfaceOf R MB} {d d' : D}
    {ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control}
    {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {frames : List (Slice U8)}
    (trace : RxDeviceTrace dev timestamp d frames d')
    (mediumOk : ACQUIRING = false →
      (IS_IP = true → s.stack.link.medium = .Ip) ∧ (IS_IP = false → s.stack.link.medium = .Ethernet))
    (related : Related s ss control joined)
    (inv : Inv s ss control joined) :
    ∃ s' ss' control' joined',
      iface.ingress.InterfaceOf.receive_frames IS_IP ACQUIRING dev tcp udp s timestamp
        d ss = ok (!frames.isEmpty, s', d', ss') ∧
      JoinArriveRun tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now joined frames joined' ∧
      Related s' ss' control' joined' ∧
      control'.networkPending = control.networkPending ∧
      control'.transportPending = control.transportPending ∧
      s'.now = s.now ∧ s'.cx = s.cx ∧ s'.changed = s.changed ∧
      s'.stack.last_now = s.stack.last_now ∧
      s'.stack.turn = s.stack.turn ∧
      s'.stack.link.medium = s.stack.link.medium ∧
      Inv s' ss' control' joined' := by
  simpa only [iface.ingress.InterfaceOf.receive_frames, Bool.false_or] using
    receive_frames_loop_sim IS_IP ACQUIRING dev tcp udp timestamp Inv stepReady stepInv
      (received := false) trace mediumOk related inv

/-- Immediate RX `none`: returns `ok (false, s, d₁, ss)` without calling
`Device.release`, with 0 join steps and identical `Poll.Related` via `Related.frame`. -/
theorem receive_frames_none {D : Type} (IS_IP ACQUIRING : Bool)
    (dev : device.Device D)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (timestamp : time.Instant)
    {s : iface.InterfaceOf R MB} {d d₁ : D}
    {ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control}
    {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    (recvNone : dev.receive d timestamp = ok (none, d₁))
    (related : Related s ss control joined) :
    iface.ingress.InterfaceOf.receive_frames IS_IP ACQUIRING dev tcp udp s timestamp d ss =
      ok (false, s, d₁, ss) ∧
    JoinArriveRun tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now joined [] joined ∧
    Related s ss control joined := by
  refine ⟨?_, .nil, Related.frame related id rfl⟩
  exact (receive_frames_loop_iff IS_IP ACQUIRING dev tcp udp timestamp s d ss false _).mpr
    (.stop recvNone)

/-- Refinement of `receive_frames_loop` from a successful run: requires only
`SocketDispatchHyp` (no `linkReady`/`ipReady`/`heldRecord`/`transportReady`),
and proves `too_big = none` inductively across every frame in the loop. -/
theorem receive_frames_loop_of_ok_sim {D : Type} (IS_IP ACQUIRING : Bool)
    (dev : device.Device D)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (timestamp : time.Instant)
    (Inv : iface.InterfaceOf R MB →
      sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses →
      Control → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Prop)
    (dispatchOf : ∀ s ss control joined,
      Related s ss control joined → Inv s ss control joined →
      SocketDispatchHyp tcp udp s ss control)
    (stepInv : ∀ s ss control joined frame st' ss' answer joined',
      Related s ss control joined → Inv s ss control joined →
      Stack.deliver_frame (socketUpper tcp udp) s.stack ss frame = ok (st', ss') →
      StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now { bytes := frame } =
        ok (answer, joined') →
      Related { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined' →
      Inv { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined')
    {s s' : iface.InterfaceOf R MB} {d d' : D}
    {ss ss' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {received received' : Bool} {control : Control}
    {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    (run : iface.ingress.InterfaceOf.receive_frames_loop IS_IP ACQUIRING dev tcp udp timestamp
      s d ss received = ok (received', s', d', ss'))
    (mediumOk : ACQUIRING = false →
      (IS_IP = true → s.stack.link.medium = .Ip) ∧ (IS_IP = false → s.stack.link.medium = .Ethernet))
    (related : Related s ss control joined)
    (quiet : ss.tcp.host.too_big = none ∧ ss.udp.udp.too_big = none)
    (inv : Inv s ss control joined) :
    ∃ frames control' joined',
      RxDeviceTrace dev timestamp d frames d' ∧
      received' = (received || !frames.isEmpty) ∧
      JoinArriveRun tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now joined frames joined' ∧
      Related s' ss' control' joined' ∧
      ss'.tcp.host.too_big = none ∧ ss'.udp.udp.too_big = none ∧
      control'.networkPending = control.networkPending ∧
      control'.transportPending = control.transportPending ∧
      s'.now = s.now ∧ s'.cx = s.cx ∧ s'.changed = s.changed ∧
      s'.stack.last_now = s.stack.last_now ∧
      s'.stack.turn = s.stack.turn ∧
      s'.stack.link.medium = s.stack.link.medium ∧
      Inv s' ss' control' joined' := by
  have hrun := (receive_frames_loop_iff IS_IP ACQUIRING dev tcp udp timestamp s d ss received _).mp run
  have aux : ∀ {s d ss received res},
      ReceiveLoopRun IS_IP ACQUIRING dev tcp udp timestamp s d ss received res →
      ∀ {control joined},
      (ACQUIRING = false →
        (IS_IP = true → s.stack.link.medium = .Ip) ∧ (IS_IP = false → s.stack.link.medium = .Ethernet)) →
      Related s ss control joined →
      (ss.tcp.host.too_big = none ∧ ss.udp.udp.too_big = none) →
      Inv s ss control joined →
      ∃ frames control' joined',
        RxDeviceTrace dev timestamp d frames res.2.2.1 ∧
        res.1 = (received || !frames.isEmpty) ∧
        JoinArriveRun tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now joined frames joined' ∧
        Related res.2.1 res.2.2.2 control' joined' ∧
        res.2.2.2.tcp.host.too_big = none ∧ res.2.2.2.udp.udp.too_big = none ∧
        control'.networkPending = control.networkPending ∧
        control'.transportPending = control.transportPending ∧
        res.2.1.now = s.now ∧ res.2.1.cx = s.cx ∧ res.2.1.changed = s.changed ∧
        res.2.1.stack.last_now = s.stack.last_now ∧
        res.2.1.stack.turn = s.stack.turn ∧
        res.2.1.stack.link.medium = s.stack.link.medium ∧
        Inv res.2.1 res.2.2.2 control' joined' := by
    intro s d ss received res hloop
    induction hloop with
    | stop recvNone =>
      intro control joined _ rel hq hinv
      exact ⟨[], control, joined, .none recvNone, by simp, .nil, Related.frame rel id rfl,
        hq.1, hq.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hinv⟩
    | @step s st₁ d d₁ d₂ ss ss₁ received frame res recvSome delivered relDev tail ih =>
      intro control joined medOk rel hq hinv
      rw [deliver_branch_eq IS_IP ACQUIRING tcp udp s.stack ss frame medOk] at delivered
      obtain ⟨answer, joined₁, hStep, -, rel₁, hnow₁, hturn₁, hmed₁, hqt₁, hqu₁⟩ :=
        deliver_frame_of_ok_sim tcp udp rel (dispatchOf s ss control joined rel hinv) hq delivered
      have hinv₁ := stepInv s ss control joined frame st₁ ss₁ answer joined₁ rel hinv delivered hStep rel₁
      have medOk₁ : ACQUIRING = false →
          (IS_IP = true → ({ s with stack := st₁ } : iface.InterfaceOf R MB).stack.link.medium = .Ip) ∧
          (IS_IP = false → ({ s with stack := st₁ } : iface.InterfaceOf R MB).stack.link.medium = .Ethernet) := by
        intro hAcq
        obtain ⟨hIp, hEth⟩ := medOk hAcq
        exact ⟨fun h => hmed₁.trans (hIp h), fun h => hmed₁.trans (hEth h)⟩
      obtain ⟨rest, control', joined', hRxTail, hFlagTail, hJoinTail, rel', hqt', hqu',
          hnp', htp', hNow', hCx', hChg', hLastNow', hTurn', hMed', hInv'⟩ :=
        ih medOk₁ rel₁ ⟨hqt₁, hqu₁⟩ hinv₁
      rw [hnow₁] at hJoinTail
      refine ⟨frame :: rest, control', joined', .frame recvSome relDev hRxTail, ?_,
        .cons hStep hJoinTail, rel', hqt', hqu', hnp', htp', hNow', hCx', hChg',
        hLastNow'.trans hnow₁, hTurn'.trans hturn₁, hMed'.trans hmed₁, hInv'⟩
      rw [hFlagTail]
      simp
  exact aux hrun mediumOk related quiet inv

/-- Refinement of `iface.ingress.InterfaceOf.receive_frames` from a successful
run, with zero readiness caller assumptions and inductive `too_big = none`. -/
theorem receive_frames_of_ok_sim {D : Type} (IS_IP ACQUIRING : Bool)
    (dev : device.Device D)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (timestamp : time.Instant)
    (Inv : iface.InterfaceOf R MB →
      sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses →
      Control → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Prop)
    (dispatchOf : ∀ s ss control joined,
      Related s ss control joined → Inv s ss control joined →
      SocketDispatchHyp tcp udp s ss control)
    (stepInv : ∀ s ss control joined frame st' ss' answer joined',
      Related s ss control joined → Inv s ss control joined →
      Stack.deliver_frame (socketUpper tcp udp) s.stack ss frame = ok (st', ss') →
      StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now { bytes := frame } =
        ok (answer, joined') →
      Related { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined' →
      Inv { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined')
    {s s' : iface.InterfaceOf R MB} {d d' : D}
    {ss ss' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {received' : Bool} {control : Control}
    {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    (run : iface.ingress.InterfaceOf.receive_frames IS_IP ACQUIRING dev tcp udp s timestamp
      d ss = ok (received', s', d', ss'))
    (mediumOk : ACQUIRING = false →
      (IS_IP = true → s.stack.link.medium = .Ip) ∧ (IS_IP = false → s.stack.link.medium = .Ethernet))
    (related : Related s ss control joined)
    (quiet : ss.tcp.host.too_big = none ∧ ss.udp.udp.too_big = none)
    (inv : Inv s ss control joined) :
    ∃ frames control' joined',
      RxDeviceTrace dev timestamp d frames d' ∧
      received' = !frames.isEmpty ∧
      JoinArriveRun tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now joined frames joined' ∧
      Related s' ss' control' joined' ∧
      ss'.tcp.host.too_big = none ∧ ss'.udp.udp.too_big = none ∧
      control'.networkPending = control.networkPending ∧
      control'.transportPending = control.transportPending ∧
      s'.now = s.now ∧ s'.cx = s.cx ∧ s'.changed = s.changed ∧
      s'.stack.last_now = s.stack.last_now ∧
      s'.stack.turn = s.stack.turn ∧
      s'.stack.link.medium = s.stack.link.medium ∧
      Inv s' ss' control' joined' := by
  simpa only [iface.ingress.InterfaceOf.receive_frames, Bool.false_or] using
    receive_frames_loop_of_ok_sim IS_IP ACQUIRING dev tcp udp timestamp Inv dispatchOf stepInv
      run mediumOk related quiet inv

#print axioms receive_frames_loop_iff
#print axioms receive_loop_run_rx_trace
#print axioms receive_frames_loop_sim
#print axioms receive_frames_sim
#print axioms receive_frames_none
#print axioms receive_frames_loop_of_ok_sim
#print axioms receive_frames_of_ok_sim

end StackGlue.Poll
