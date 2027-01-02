import StackProofs.Top.Glue.LoopQuietRow
import StackProofs.Top.Glue.PollUdpRefusalTold

/-! # UDP owes no refusal where the egress loop first has nothing more to send

The rounds before it pull each refusal for its socket before they stop with nothing more to send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

theorem LoopQuiet.told {p : PublicProfile} {isIp udpEmpty tcpIdle : Bool} {now : fictionet_core.Time} {last : EgressEnd}
    {start mid : p.State} (run : LoopQuiet p isIp now last udpEmpty tcpIdle start mid)
        (told : start.sockets.udp.udp.send_error = none) :
    mid.sockets.udp.udp.send_error = none := by
  have settled {start settled : p.State} (inside : PhaseSettles p.tcp p.udp start settled)
      (told : start.sockets.udp.udp.send_error = none) : settled.sockets.udp.udp.send_error = none := by
    obtain ⟨call⟩ := inside
    exact (heard_told (StackEffect.Tx.SettlesInside.of_due call).heard).trans told
  induction run with
  | here inside lower turns stops _ =>
    have told := (lower_drain_told lower (settled inside told)).told nofun
    exact (rounds_told turns.ran told).resolve_right (by rcases stops with rfl | rfl <;> nofun)
  | asked _ _ pulled _ ih | later _ _ _ _ pulled _ ih => exact ih (pull_phase_told pulled)

#print axioms LoopQuiet.told

end StackGlue.Poll
