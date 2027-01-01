import StackProofs.Top.Glue.PollEndRest

/-! # What the egress loop leaves, the device full or not

`EgressLoopAnswered.leaves`: a loop ends by a turn of the transports after a drain that went on, or by a step below the
transports. The first leaves what `RestKept` says. So a fact holds of the stack where any loop ends when it follows
from that and a step below the transports that the device refused leaves it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : fictionet_core.Time} {isIp : Bool} {Rest Leaves : stackOn! p.link p.ip → Prop}
  (laws : PublicPollStepLaws p) (kept : RestKept p isIp now Rest) (rests : ∀ {stack}, Rest stack → Leaves stack)
  (refused : ∀ {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : stackOn! p.link p.ip},
    PublicLowerState p isIp ⟨s, dev, set⟩ →
    iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.stack now dev = ok (.Full, stack, dev') → Leaves stack)

include laws refused in
/-- A drain that the device stopped. -/
private theorem blocked_leaves {s : p.Iface} {stack stack' : stackOn! p.link p.ip} {dev dev' : p.D} {set : p.Sockets}
    {marked continues changed : Bool} (run : LowerDrain p.driver now stack dev marked stack' dev' continues changed)
    (blocked : continues = false) (here : PublicLowerState p isIp ⟨{ s with stack }, dev, set⟩) : Leaves stack' := by
  induction run with
  | idle | retry => cases blocked
  | blocked step => exact refused (s := { s with stack := _ }) here step
  | sent step _ ih | dropped step _ _ ih => exact ih blocked (here.lower_step laws (s := { s with stack := _ }) step)

include laws kept rests refused

private theorem rounds_leave {s out : p.State} {udpEmpty tcpIdle before changed noFull : Bool} {ended : EgressEnd}
    (run : EgressRoundsAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before out changed ended noFull)
    (here : PublicTurnState p isIp s) (carried : Rest s.ifaceState.stack) : Leaves out.ifaceState.stack := by
  induction run with
  | next advanced _ ih =>
    refine ih (here.next laws advanced) ?_
    cases advanced with
    | sent _ _ turn => exact turn_rests kept carried turn nofun
    | @retryDrained _ set' _ _ _ _ _ _ st dev _ _ _ _ reads _ turn step drain _ =>
      exact drained_rests kept laws (s := st) drain rfl
        (((here.reads reads).turn laws (after := ⟨st, dev, set'⟩) turn).below.lower_step laws step)
  | stop done =>
    cases done with
    | quiet => exact rests carried
    | nothing _ _ turn | full _ _ turn _ => exact rests (turn_rests kept carried turn nofun)
    | @retryIdle _ set' _ _ _ _ st dev _ _ _ reads _ turn step idle =>
      obtain rfl | rfl := idle
      · exact rests (kept.lower ((here.reads reads).turn laws (after := ⟨st, dev, set'⟩) turn).below step)
      · exact (lower_step_not_retry _ _ _ _ _ _ step).elim
    | @retryFull _ set' _ _ _ _ _ st dev _ _ reads _ turn step _ =>
      exact refused ((here.reads reads).turn laws (after := ⟨st, dev, set'⟩) turn).below step
    | @retryBlocked _ set' _ _ _ _ _ _ st dev _ _ _ _ reads _ turn step drain _ =>
      exact blocked_leaves laws refused (s := st) drain rfl
        (((here.reads reads).turn laws (after := ⟨st, dev, set'⟩) turn).below.lower_step laws step)

theorem EgressLoopAnswered.leaves {start out : p.State} {udpEmpty before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (here : PublicLoopState p isIp start)
    (above : ∀ {stack : stackOn! p.link p.ip} {ip lookups}, Leaves stack → Leaves { stack with ip, lookups }) :
    PublicLoopState p isIp out ∧ Leaves out.ifaceState.stack :=
  run.of_phases (Ends := fun out => Leaves out.ifaceState.stack) laws here fun {start} _ _ _ _ _ _ _ here phase => by
    cases phase with
    | @full begins _ _ _ _ _ _ inside lower settled =>
      obtain ⟨_, _, told, -⟩ := EgressEnd.settle_iface settled
      rw [told]
      exact above (above (blocked_leaves laws refused (s := begins.ifaceState) lower rfl (here.inside laws inside)))
    | @ready begins _ _ _ _ _ _ _ _ _ _ _ inside lower turns settled =>
      obtain ⟨_, _, told, -⟩ := EgressEnd.settle_iface settled
      rw [told]
      have here := here.inside laws inside
      exact above (rounds_leave laws kept rests refused turns (here.drained laws lower)
        (drained_rests kept laws (s := begins.ifaceState) lower rfl here))

end StackGlue.Poll
