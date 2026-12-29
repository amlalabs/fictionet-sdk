import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollRefusedRound
import StackProofs.Top.Glue.PollRefusedTurn
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderLoop

/-! # The device calls of one round, with what its steps answered

Every native round has its `EgressRoundAnswered`, and none of its device calls is `.noRoom`
exactly when that says no step answered Full. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

local notation "State" => EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr

/-- What a round leaves, with this list beside the device. -/
abbrev EgressAdvance.recorded (entries : List (PublicDeviceEntry D)) : EgressAdvance State →
    EgressAdvance (EgressState lm R MB (D × List (PublicDeviceEntry D)) TM UM TE UE B G C O U P Rows Addr)
  | .next state changed => .next (state.recorded entries) changed
  | .stop state changed ended => .stop (state.recorded entries) changed ended

/-- The device a round leaves. -/
abbrev EgressAdvance.dev : EgressAdvance State → D
  | .next state _ | .stop state _ _ => state.dev

/-- One native round of the scheduler. -/
theorem egress_round_answered {start : State} {prior : Bool} {result : EgressAdvance State}
    (returned : egressRound isIp udpEmpty tcpIdle driver now tcp udp start prior = ok result) :
    ∃ noFull, EgressRoundAnswered isIp udpEmpty tcpIdle driver now tcp udp start prior result noFull ∧
      PublicAnsweredRun driver now start.dev result.dev (noFull = true) fun a b =>
        egressRound isIp udpEmpty tcpIdle (recordingDevice driver) now tcp udp (start.recorded a) prior =
          ok (result.recorded b) := by
  unfold egressRound egressRoundBody at returned ⊢
  obtain ⟨tick, clock, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨due, isDue, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨udpState, waits⟩, waiting, returned⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at returned
  have reads : egressRoundReads udpEmpty tcpIdle tcp udp start = ok (due, waits,
      { start.sockets with tcp := { start.sockets.tcp with now := tick }, udp := udpState }) := by
    simp only [egressRoundReads, clock, isDue, waiting, Std.bind_ok, uncurry_apply_pair]
  simp only [clock, isDue, waiting, Std.bind_ok, uncurry_apply_pair]
  by_cases enabled : (due || waits) = true
  · simp only [enabled, ↓reduceIte] at returned ⊢
    obtain ⟨⟨went, turned_, _, _, _⟩, turn, returned⟩ := Library.bind_ok_inv returned
    have turned := turn_answered turn
    simp only [uncurry_apply_pair] at returned
    cases went with
    | Nothing =>
      cases Library.ok_inj returned
      exact ⟨true, .nothing reads enabled turn, turned.imp ⟨fun _ => rfl, fun _ h => (nomatch h)⟩
        fun _ _ again => by simp only [again, Std.bind_ok, uncurry_apply_pair]⟩
    | Sent =>
      cases Library.ok_inj returned
      exact ⟨true, .sent reads enabled turn, turned.imp ⟨fun _ => rfl, fun _ h => (nomatch h)⟩
        fun _ _ again => by simp only [again, Std.bind_ok, uncurry_apply_pair]⟩
    | Full =>
      cases Library.ok_inj returned
      exact ⟨false, .full reads enabled turn, turned.imp ⟨fun no => (no rfl).elim, fun h => (nomatch h)⟩
        fun _ _ again => by simp only [again, Std.bind_ok, uncurry_apply_pair]⟩
    | Retry =>
      obtain ⟨⟨lower, _, _⟩, step, returned⟩ := Library.bind_ok_inv returned
      have lowered := turned.then (whole := fun x z => ∃ y, _ ∧ _) (lower_step_answered step) Iff.rfl
        fun _ y _ first second => ⟨y, first, second⟩
      simp only [uncurry_apply_pair] at returned
      cases lower with
      | Nothing =>
        cases Library.ok_inj returned
        exact ⟨true, .retryIdle reads enabled turn step (.inl rfl),
          lowered.imp ⟨fun _ => rfl, fun _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩⟩
            fun _ _ ⟨_, first, second⟩ => by simp only [first, second, Std.bind_ok, uncurry_apply_pair]⟩
      | Retry =>
        cases Library.ok_inj returned
        exact ⟨true, .retryIdle reads enabled turn step (.inr rfl),
          lowered.imp ⟨fun _ => rfl, fun _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩⟩
            fun _ _ ⟨_, first, second⟩ => by simp only [first, second, Std.bind_ok, uncurry_apply_pair]⟩
      | Full =>
        obtain ⟨_, pulled, returned⟩ := Library.bind_ok_inv returned
        cases Library.ok_inj returned
        exact ⟨false, .retryFull reads enabled turn step pulled,
          lowered.imp ⟨fun no => (no.2 rfl).elim, fun h => (nomatch h)⟩
            fun _ _ ⟨_, first, second⟩ => by
              simp only [first, second, Std.bind_ok, uncurry_apply_pair]
              exact pullAfterRetry_then pulled rfl⟩
      | Sent =>
        obtain ⟨⟨continues, drainedState, _, _⟩, drain, returned⟩ := Library.bind_ok_inv returned
        obtain ⟨run, frame, drained⟩ := lower_drain_call_answered drain
        simp only [uncurry_apply_pair] at returned
        obtain ⟨_, pulled, returned⟩ := Library.bind_ok_inv returned
        have pulledFrame := pulled
        rw [frame] at pulledFrame
        cases continues with
        | false =>
          cases Library.ok_inj returned
          refine ⟨false, ?_, lowered.then drained ⟨fun h => h.2, fun h => (nomatch h)⟩
            fun _ _ _ ⟨_, first, second⟩ third => by
              simp only [first, second, third, Std.bind_ok, uncurry_apply_pair]
              exact pullAfterRetry_then pulled rfl⟩
          rw [frame]
          exact .retryBlocked (st := turned_) reads enabled turn step run pulledFrame
        | true =>
          cases Library.ok_inj returned
          refine ⟨true, ?_, lowered.then drained
            ⟨fun _ => rfl, fun _ => ⟨⟨fun h => (nomatch h), fun h => (nomatch h)⟩, rfl⟩⟩
            fun _ _ _ ⟨_, first, second⟩ third => by
              simp only [first, second, third, Std.bind_ok, uncurry_apply_pair]
              exact pullAfterRetry_then pulled rfl⟩
          rw [frame]
          exact .retryDrained (st := turned_) reads enabled turn step run pulledFrame
  · simp only [enabled] at returned ⊢
    cases Library.ok_inj returned
    exact ⟨true, .quiet reads enabled, .stillOf (fun _ => rfl) rfl⟩

#print axioms egress_round_answered

end StackGlue.Poll
