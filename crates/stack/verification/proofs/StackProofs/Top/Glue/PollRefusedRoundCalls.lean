import StackProofs.Top.Glue.PollEgressRecorded
import StackProofs.Top.Glue.PollRefusedRound
import StackProofs.Top.Glue.PollRefusedTurn

/-! # The device calls of one round, with what its steps answered

Every native round has its `EgressRoundAnswered`, and none of its device calls is `.noRoom`
exactly when that says so. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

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
    obtain ⟨⟨went, _, _, _, _⟩, turn, returned⟩ := Library.bind_ok_inv returned
    have turned := turn_answered turn
    simp only [uncurry_apply_pair] at returned
    cases went with
    | Nothing =>
      cases Library.ok_inj returned
      exact ⟨true, .nothing reads enabled turn, (turned.unrefused nofun).imp ⟨fun _ => rfl, fun _ => trivial⟩
        fun _ _ again => by simp only [again, Std.bind_ok, uncurry_apply_pair]⟩
    | Sent =>
      cases Library.ok_inj returned
      exact ⟨true, .sent reads enabled turn, (turned.unrefused nofun).imp ⟨fun _ => rfl, fun _ => trivial⟩
        fun _ _ again => by simp only [again, Std.bind_ok, uncurry_apply_pair]⟩
    | Full =>
      cases Library.ok_inj returned
      obtain ⟨noFull, -, place, turned⟩ := turned
      exact ⟨noFull, .full reads enabled turn (place · rfl), turned.imp Iff.rfl
        fun _ _ again => by simp only [again, Std.bind_ok, uncurry_apply_pair]⟩
    | Retry =>
      cases Library.ok_inj returned
      exact ⟨true, .retry reads enabled turn, (turned.unrefused nofun).imp ⟨fun _ => rfl, fun _ => trivial⟩
        fun _ _ again => by simp only [again, Std.bind_ok, uncurry_apply_pair]⟩
  · simp only [enabled] at returned ⊢
    cases Library.ok_inj returned
    exact ⟨true, .quiet reads enabled, .stillOf (fun _ => rfl) rfl⟩

#print axioms egress_round_answered

end StackGlue.Poll
