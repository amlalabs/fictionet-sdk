import StackProofs.Top.Glue.PollBetween
import StackProofs.Top.Glue.PollEgressRecorded
import StackProofs.Top.Glue.PollOnePacket
import StackProofs.Top.Glue.PollRefusedTurn

/-! # Why the drain of the layers below answered Full

The device had no room for a frame, or a transport's packet to the host itself found no place inside. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {isIp : Bool}
  {s out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr} {went : iface.Went}

private theorem lower_frame_answered {held : Prop} (returned : lowerFrame driver now s = ok (went, out)) :
    PublicTurnAnswered driver now s.dev out.dev went held fun a b =>
      lowerFrame (recordingDevice driver) now (s.recorded a) = ok (went, out.recorded b) := by
  obtain ⟨⟨_, _, _⟩, ran, same⟩ := Library.bind_ok_inv returned
  cases Library.ok_inj same
  exact (lower_step_answered ran).step.imp fun _ _ again => by rw [lowerFrame, again, Std.bind_ok]; rfl

theorem BetweenClocked.recorded {start : EgressState lm im D TM UM TE UE B G C O U P Rows Addr} (clocked : BetweenClocked s start)
    (entries : List (PublicDeviceEntry D)) : BetweenClocked (s.recorded entries) (start.recorded entries) := by
  obtain ⟨linked, ticks, drops⟩ := clocked
  exact .mk linked ticks drops

private theorem between_answered (returned : betweenFrames isIp driver now tcp udp s = ok (went, out)) :
    PublicTurnAnswered driver now s.dev out.dev went (HeldInside out.ifaceState) fun a b =>
      betweenFrames isIp (recordingDevice driver) now tcp udp (s.recorded a) = ok (went, out.recorded b) := by
  cases between_ran.mp returned with
  | still asks none_ => exact PublicAnsweredRun.turn (.stillOf (fun _ => between_ran.mpr (.still asks none_)) trivial) nofun
  | @turn due start mid gave sent asks some_ left clocked turned =>
    have again {a b : List (PublicDeviceEntry D)} (ran : iface.egress.InterfaceOf.turn isIp true lm.mem im.mem
        (recordingDevice driver) tcp udp start.ifaceState now (start.dev, a) start.sockets due false =
          ok (gave, mid.ifaceState, (mid.dev, b), mid.sockets, sent)) :
        BetweenRan isIp (recordingDevice driver) now tcp udp (s.recorded a) (if sent then .Sent else gave)
          (if sent then (mid.recorded b).gaveBetween else mid.recorded b) :=
      .turn (mid := mid.recorded b) asks some_ left (clocked.recorded a) ran
    obtain ⟨same, turns⟩ : start.dev = s.dev ∧ start.ifaceState.local_turns = s.ifaceState.local_turns := by
      cases clocked; exact ⟨rfl, rfl⟩
    have one := turn_one turned
    have answered := turn_answered turned
    rw [same] at answered again
    cases sent with
    | true => exact ((answered.unrefused one).imp Iff.rfl fun _ _ ran => between_ran.mpr (again ran)).turn nofun
    | false =>
      exact (answered.within fun place => ⟨fun full => left (turns ▸ (show mid.ifaceState.local_turns = _ from one) ▸ full), place⟩).imp fun _ _ ran => between_ran.mpr (again ran)

theorem transports_first_answered (returned : transportsFirst isIp driver now tcp udp s = ok (went, out)) :
    PublicTurnAnswered driver now s.dev out.dev went (HeldInside out.ifaceState) fun a b =>
      transportsFirst isIp (recordingDevice driver) now tcp udp (s.recorded a) = ok (went, out.recorded b) := by
  unfold transportsFirst at returned ⊢
  split at returned
  · simp only [‹_ = true›, ↓reduceIte]; exact between_answered returned
  · cases Library.ok_inj returned
    simp only [‹¬ _›]; exact PublicAnsweredRun.turn (.stillOf (fun _ => rfl) trivial) nofun

theorem drain_step_answered (returned : drainStep isIp driver now tcp udp s = ok (went, out)) :
    PublicTurnAnswered driver now s.dev out.dev went (HeldInside out.ifaceState) fun a b =>
      drainStep isIp (recordingDevice driver) now tcp udp (s.recorded a) = ok (went, out.recorded b) := by
  obtain ⟨⟨gave, _⟩, first, returned⟩ := Library.bind_ok_inv returned
  have first := transports_first_answered first
  cases gave with
  | Nothing =>
    exact first.then nofun (lower_frame_answered returned) fun _ _ _ again more => by rw [drainStep, again, Std.bind_ok]; exact more
  | _ => cases Library.ok_inj returned; exact first.imp fun _ _ again => by rw [drainStep, again, Std.bind_ok]; rfl

theorem lower_drain_answered {before changed : Bool} (run : LowerDrain isIp driver now tcp udp s before went out changed) :
    PublicTurnAnswered driver now s.dev out.dev went (HeldInside out.ifaceState) fun a b =>
      LowerDrain isIp (recordingDevice driver) now tcp udp (s.recorded a) before went (out.recorded b) changed := by
  induction run with
  | idle step eased => exact (drain_step_answered step).imp fun _ _ again => .idle again eased
  | stop step none_ some_ => exact (drain_step_answered step).imp fun _ _ again => .stop again none_ some_
  | dropped step pressed _ ih => exact (drain_step_answered step).then nofun ih fun _ _ _ again => .dropped again pressed
  | sent step _ ih => exact (drain_step_answered step).then nofun ih fun _ _ _ => .sent

#print axioms lower_drain_answered

end StackGlue.Poll
